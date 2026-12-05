//! Newline-delimited JSON-RPC loop for the resident forkline MCP server.
//!
//! Stdout receives only compact JSON-RPC lines. Diagnostics go to stderr.

use std::io::{BufRead, Read, Write};
use std::path::Path;

use forkline_base::Json;

use crate::path_jail::PathJail;
use crate::rpc::{
    cap_tool_payload_jailed, encode_error, encode_result, initialize_result, parse_rpc_line,
    INVALID_PARAMS, INVALID_REQUEST, METHOD_NOT_FOUND, PARSE_ERROR,
};
use crate::session::SessionManager;
use crate::tools::{self, tool_specs};

/// Maximum accepted NDJSON request line length on `serve_stdio` (`4 MiB`).
pub const MAX_REQUEST_LINE_BYTES: usize = 4 * 1024 * 1024;

pub struct McpServer {
    pub jail: PathJail,
    pub sessions: SessionManager,
    pub output_cap_bytes: usize,
}

impl McpServer {
    pub fn new(root: impl AsRef<Path>, max_sessions: usize) -> Result<Self, String> {
        let jail = PathJail::new(root).map_err(|e| e.to_string())?;
        let sessions = SessionManager::with_jail(jail.clone(), max_sessions);
        Ok(Self {
            jail,
            sessions,
            output_cap_bytes: crate::rpc::OUTPUT_CAP_BYTES,
        })
    }

    /// Handle one NDJSON line. `None` for notifications and blank lines.
    pub fn handle_line(&mut self, line: &str) -> Option<String> {
        if line.trim().is_empty() {
            return None;
        }
        let req = match parse_rpc_line(line) {
            Ok(req) => req,
            Err((id, code, message)) => {
                eprintln!("forkline-mcp: parse/request error: {message}");
                return Some(encode_error(&id, code, &message));
            }
        };
        if req.id.is_none() {
            eprintln!("forkline-mcp: notification {}", req.method);
            return None;
        }
        eprintln!("forkline-mcp: {}", req.method);
        let id = req.id.clone();
        let response = match req.method.as_str() {
            "initialize" => {
                let requested = req
                    .params
                    .get("protocolVersion")
                    .and_then(Json::as_str);
                encode_result(&id, &initialize_result(requested))
            }
            "server/discover" => encode_result(&id, &discover_result()),
            "ping" => encode_result(&id, &Json::obj(vec![])),
            "tools/list" => encode_result(&id, &tools_list_result()),
            "tools/call" => self.tools_call(&id, &req.params),
            _ => encode_error(&id, METHOD_NOT_FOUND, &format!("method not found: {}", req.method)),
        };
        Some(response)
    }

    pub fn serve_stdio(&mut self) {
        let stdin = std::io::stdin();
        let mut stdout = std::io::stdout().lock();
        let mut input = stdin.lock();
        self.serve_io(&mut input, &mut stdout);
    }

    pub fn serve_io<R: BufRead, W: Write>(&mut self, input: &mut R, stdout: &mut W) {
        let mut buf: Vec<u8> = Vec::new();
        let take_limit = (MAX_REQUEST_LINE_BYTES + 1) as u64;
        loop {
            buf.clear();
            match (&mut *input).take(take_limit).read_until(b'\n', &mut buf) {
                Ok(0) => break,
                Ok(_) => {
                    let has_newline = buf.last() == Some(&b'\n');
                    let payload_len = if has_newline {
                        buf.len() - 1
                    } else {
                        buf.len()
                    };
                    if payload_len > MAX_REQUEST_LINE_BYTES {
                        if !has_newline {
                            drain_until_newline(input);
                        }
                        let msg = format!(
                            "invalid request: line exceeds {MAX_REQUEST_LINE_BYTES} byte limit"
                        );
                        eprintln!("forkline-mcp: {msg}");
                        let resp = encode_error(&None, INVALID_REQUEST, &msg);
                        if writeln!(stdout, "{resp}").is_err() || stdout.flush().is_err() {
                            eprintln!("forkline-mcp: stdout write/flush failed");
                            break;
                        }
                        continue;
                    }
                    let line = match std::str::from_utf8(&buf) {
                        Ok(s) => s,
                        Err(_) => {
                            let resp = encode_error(
                                &None,
                                PARSE_ERROR,
                                "parse error: request is not valid UTF-8",
                            );
                            if writeln!(stdout, "{resp}").is_err() || stdout.flush().is_err() {
                                break;
                            }
                            continue;
                        }
                    };
                    if line.trim().is_empty() {
                        continue;
                    }
                    if let Some(resp) = self.handle_line(line) {
                        if writeln!(stdout, "{resp}").is_err() {
                            eprintln!("forkline-mcp: stdout write failed");
                            break;
                        }
                        if stdout.flush().is_err() {
                            eprintln!("forkline-mcp: stdout flush failed");
                            break;
                        }
                    }
                }
                Err(err) => {
                    eprintln!("forkline-mcp: stdin read error: {err}");
                    break;
                }
            }
        }
    }

    fn tools_call(&mut self, id: &Option<Json>, params: &Json) -> String {
        let name = match params.get("name").and_then(Json::as_str) {
            Some(n) if !n.is_empty() => n.to_owned(),
            _ => {
                return encode_error(id, INVALID_PARAMS, "tools/call requires a string name");
            }
        };
        let args = match params.get("arguments") {
            None => Json::obj(vec![]),
            Some(obj) if obj.as_object().is_some() => obj.clone(),
            Some(_) => {
                return encode_error(id, INVALID_PARAMS, "tools/call arguments must be an object");
            }
        };
        if tools::find_spec(&name).is_none() {
            return encode_error(id, INVALID_PARAMS, &format!("unknown tool: {name}"));
        }
        let jail = self.jail.clone();
        let jail_for_sim = jail.clone();
        let confine: forkline_sim::PathConfineFn = std::sync::Arc::new(move |raw_path, must_exist| {
            jail_for_sim
                .confine(raw_path, must_exist)
                .map_err(|e| e.to_string())
        });
        let cap = self.output_cap_bytes;
        let dispatch_res = forkline_sim::with_default_path_confine(Some(confine), || {
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                tools::dispatch(self, &name, &args)
            }))
        });
        let dispatch_res = match dispatch_res {
            Ok(r) => r,
            Err(payload) => {
                let msg = payload
                    .downcast_ref::<&str>()
                    .copied()
                    .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                    .unwrap_or("unknown panic");
                eprintln!("forkline-mcp: tool `{name}` panicked: {msg}");
                return encode_error(
                    id,
                    crate::rpc::INTERNAL_ERROR,
                    &format!("internal tool panic in `{name}`: {msg}"),
                );
            }
        };
        match dispatch_res {
            Err(err) => match cap_tool_payload_jailed(
                &jail,
                Json::obj(vec![
                    ("ok", Json::Bool(false)),
                    ("err", Json::from(err)),
                ]),
                true,
                cap,
            ) {
                Ok(payload) => encode_result(id, &payload),
                Err(e) => encode_error(id, crate::rpc::INTERNAL_ERROR, &e),
            },
            Ok(obj) => {
                let is_error = obj.get("ok").and_then(Json::as_bool) != Some(true);
                match cap_tool_payload_jailed(&jail, obj, is_error, cap) {
                    Ok(payload) => encode_result(id, &payload),
                    Err(e) => encode_error(id, crate::rpc::INTERNAL_ERROR, &e),
                }
            }
        }
    }
}

fn drain_until_newline<R: BufRead>(input: &mut R) {
    loop {
        let available = match input.fill_buf() {
            Ok([]) => break,
            Ok(b) => b,
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(_) => break,
        };
        if let Some(pos) = available.iter().position(|&b| b == b'\n') {
            input.consume(pos + 1);
            break;
        }
        let n = available.len();
        input.consume(n);
    }
}

fn discover_result() -> Json {
    let mut base = initialize_result(None);
    if let Json::Object(entries) = &mut base {
        entries.push(("tools".to_owned(), Json::Array(tool_specs().iter().map(|s| Json::from(s.name)).collect())));
    }
    base
}

fn tools_list_result() -> Json {
    let tools = tool_specs()
        .iter()
        .map(|spec| {
            Json::obj(vec![
                ("name", Json::from(spec.name)),
                ("description", Json::from(spec.description)),
                ("inputSchema", spec.input_schema.clone()),
                ("annotations", spec.annotations.clone()),
            ])
        })
        .collect();
    Json::obj(vec![
        ("tools", Json::Array(tools)),
        ("ttlMs", Json::from(3_600_000_i64)),
        ("cacheScope", Json::from("server")),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use forkline_base::Json;

    const TB: &str = r#"
library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity dut is
  port (
    i_clk : in std_logic;
    i_rst : in std_logic
  );
end entity dut;

architecture rtl of dut is
  signal r_cnt : unsigned(7 downto 0) := (others => '0');
begin
  process(i_clk)
  begin
    if rising_edge(i_clk) then
      if i_rst = '1' then
        r_cnt <= (others => '0');
      else
        r_cnt <= r_cnt + 1;
      end if;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;
use ieee.numeric_std.all;
use std.env.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk  : std_logic := '0';
  signal rst  : std_logic := '1';
  signal done : boolean := false;
begin
  clk <= not clk after 5 ns when not done else '0';
  u_dut : entity work.dut port map (i_clk => clk, i_rst => rst);

  process
  begin
    wait until rising_edge(clk);
    rst <= '0';
    for i in 1 to 5 loop
      wait until rising_edge(clk);
    end loop;
    done <= true;
    stop(0);
    wait;
  end process;
end architecture sim;
"#;

    fn temp_root(label: &str) -> std::path::PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "forkline-mcp-{label}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn rpc(id: i64, method: &str, params: Json) -> String {
        Json::obj(vec![
            ("jsonrpc", Json::from("2.0")),
            ("id", Json::from(id)),
            ("method", Json::from(method)),
            ("params", params),
        ])
        .to_string_compact()
    }

    fn call(server: &mut McpServer, id: i64, name: &str, args: Json) -> Json {
        let line = rpc(
            id,
            "tools/call",
            Json::obj(vec![
                ("name", Json::from(name)),
                ("arguments", args),
            ]),
        );
        let resp = server
            .handle_line(&line)
            .unwrap_or_else(|| panic!("expected response for {name}"));
        Json::parse(&resp).unwrap_or_else(|e| panic!("parse response {resp}: {e}"))
    }

    fn structured(resp: &Json) -> &Json {
        resp.get("result")
            .and_then(|r| r.get("structuredContent"))
            .expect("structuredContent")
    }

    fn tool_names(list_resp: &Json) -> Vec<String> {
        list_resp
            .get("result")
            .and_then(|r| r.get("tools"))
            .and_then(Json::as_array)
            .expect("tools")
            .iter()
            .filter_map(|t| t.get("name").and_then(Json::as_str).map(|s| s.to_owned()))
            .collect()
    }

    #[test]
    fn mcp_initialize_and_tools_list_includes_aliases() {
        let root = temp_root("list");
        let mut server = McpServer::new(&root, 4).unwrap();
        let init = server
            .handle_line(&rpc(
                1,
                "initialize",
                Json::obj(vec![("protocolVersion", Json::from("2025-03-26"))]),
            ))
            .unwrap();
        let init_json = Json::parse(&init).unwrap();
        assert_eq!(
            init_json
                .get("result")
                .and_then(|r| r.get("protocolVersion"))
                .and_then(Json::as_str),
            Some("2025-03-26")
        );
        let list = server
            .handle_line(&rpc(2, "tools/list", Json::obj(vec![])))
            .unwrap();
        let list_json = Json::parse(&list).unwrap();
        let names = tool_names(&list_json);
        for required in [
            "forkline_load",
            "forkline_get",
            "forkline_step",
            "forkline_rewind",
            "forkline_branch",
            "probe_run",
            "probe_get",
            "probe_diff",
        ] {
            assert!(names.iter().any(|n| n == required), "missing {required}");
        }
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn mcp_load_step_get_rewind_branch_on_counter() {
        let root = temp_root("counter");
        std::fs::write(root.join("tb.vhd"), TB).unwrap();
        let mut server = McpServer::new(&root, 4).unwrap();
        assert!(server
            .handle_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#)
            .is_none());

        let loaded = call(
            &mut server,
            1,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("tb.vhd")])),
            ]),
        );
        let body = structured(&loaded);
        assert_eq!(body.get("ok").and_then(Json::as_bool), Some(true), "{body:?}");
        let sid = body
            .get("session_id")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();

        let ran = call(
            &mut server,
            2,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("20ns")),
            ]),
        );
        assert_eq!(
            structured(&ran).get("ok").and_then(Json::as_bool),
            Some(true),
            "{ran:?}"
        );

        let cp = call(
            &mut server,
            3,
            "forkline_checkpoint",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from("c20")),
            ]),
        );
        assert_eq!(structured(&cp).get("ok").and_then(Json::as_bool), Some(true));

        let ran2 = call(
            &mut server,
            4,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("80ns")),
            ]),
        );
        assert_eq!(structured(&ran2).get("ok").and_then(Json::as_bool), Some(true));

        let later = call(
            &mut server,
            5,
            "forkline_get",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("path", Json::from(".tb.u_dut.r_cnt")),
            ]),
        );
        assert_eq!(structured(&later).get("ok").and_then(Json::as_bool), Some(true));
        let later_val = structured(&later)
            .get("value")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();

        let rew = call(
            &mut server,
            6,
            "forkline_rewind",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from("c20")),
            ]),
        );
        assert_eq!(structured(&rew).get("ok").and_then(Json::as_bool), Some(true));

        let early = call(
            &mut server,
            7,
            "forkline_get",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("path", Json::from(".tb.u_dut.r_cnt")),
            ]),
        );
        assert_eq!(structured(&early).get("ok").and_then(Json::as_bool), Some(true));
        let early_val = structured(&early).get("value").and_then(Json::as_str).unwrap();
        assert_ne!(early_val, later_val, "rewind should restore the counter");

        let branched = call(
            &mut server,
            8,
            "forkline_branch",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from("fix")),
                ("from", Json::from("c20")),
            ]),
        );
        assert_eq!(
            structured(&branched).get("ok").and_then(Json::as_bool),
            Some(true),
            "{branched:?}"
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn mcp_path_jail_rejects_escape_in_load_src() {
        let parent = temp_root("jail");
        let root = parent.join("proj");
        std::fs::create_dir_all(&root).unwrap();
        let outside = parent.join("outside.vhd");
        std::fs::write(&outside, "entity outside is end entity outside;\n").unwrap();
        let mut server = McpServer::new(&root, 2).unwrap();
        let resp = call(
            &mut server,
            1,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("../outside.vhd")])),
            ]),
        );
        let is_error = resp
            .get("result")
            .and_then(|r| r.get("isError"))
            .and_then(Json::as_bool)
            == Some(true);
        let ok_false = resp
            .get("result")
            .and_then(|r| r.get("structuredContent"))
            .and_then(|s| s.get("ok"))
            .and_then(Json::as_bool)
            == Some(false);
        assert!(is_error || ok_false, "{resp:?}");
        let secret = std::fs::read_to_string(&outside).unwrap();
        assert!(secret.contains("outside"));
        assert!(
            server.sessions.sessions.is_empty(),
            "escape must not open a session"
        );
        let _ = std::fs::remove_dir_all(&parent);
    }

    #[test]
    fn mcp_serve_io_caps_oversized_request_line_and_recovers() {
        let root = temp_root("line_cap");
        let mut server = McpServer::new(&root, 2).unwrap();
        let mut raw_in = Vec::with_capacity(MAX_REQUEST_LINE_BYTES + 256);
        raw_in.extend(std::iter::repeat_n(b'a', MAX_REQUEST_LINE_BYTES + 128));
        raw_in.push(b'\n');
        let ping = rpc(99, "ping", Json::obj(vec![]));
        raw_in.extend_from_slice(ping.as_bytes());
        raw_in.push(b'\n');

        let mut reader = std::io::BufReader::new(std::io::Cursor::new(raw_in));
        let mut out = Vec::new();
        server.serve_io(&mut reader, &mut out);
        let text = String::from_utf8(out).unwrap();
        let lines: Vec<&str> = text.lines().collect();
        assert_eq!(lines.len(), 2, "expected error line + ping response: {text}");
        let err_json = Json::parse(lines[0]).unwrap();
        assert_eq!(
            err_json
                .get("error")
                .and_then(|e| e.get("code"))
                .and_then(Json::as_i64),
            Some(INVALID_REQUEST)
        );
        let ok_json = Json::parse(lines[1]).unwrap();
        assert_eq!(ok_json.get("id").and_then(Json::as_i64), Some(99));
        assert!(ok_json.get("result").is_some());
        let _ = std::fs::remove_dir_all(&root);
    }
}
