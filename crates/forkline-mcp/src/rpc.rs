//! Newline-delimited JSON-RPC 2.0 framing for the forkline MCP probe.
//!
//! Stdout from these helpers is only the compact JSON-RPC line returned by
//! [`encode_result`] and [`encode_error`]. Nothing here prints.

use std::fs;
use std::path::Path;
use std::time::{SystemTime, UNIX_EPOCH};

use forkline_base::Json;

use crate::path_jail::PathJail;

pub const PROTOCOLS: &[&str] = &["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];
pub const LATEST_PROTOCOL: &str = "2025-11-25";
pub const OUTPUT_CAP_BYTES: usize = 60_000;
pub const SERVER_NAME: &str = "forkline";
pub const SERVER_VERSION: &str = env!("CARGO_PKG_VERSION");

pub const PARSE_ERROR: i64 = -32700;
pub const INVALID_REQUEST: i64 = -32600;
pub const METHOD_NOT_FOUND: i64 = -32601;
pub const INVALID_PARAMS: i64 = -32602;
pub const INTERNAL_ERROR: i64 = -32603;

/// One JSON-RPC request or notification from a single NDJSON line.
#[derive(Debug)]
pub struct RpcRequest {
    pub method: String,
    /// `None` when the message is a notification (no `id` member).
    pub id: Option<Json>,
    /// Object, or an empty object when `params` was omitted.
    pub params: Json,
}

/// Parse one NDJSON line into a request.
///
/// Errors are `(id, code, message)`. `id` is `None` when it was absent or the
/// line was not a JSON object. Parse failures use [`PARSE_ERROR`].
pub fn parse_rpc_line(line: &str) -> Result<RpcRequest, (Option<Json>, i64, String)> {
    let value = match Json::parse(line.trim()) {
        Ok(v) => v,
        Err(err) => return Err((None, PARSE_ERROR, err.to_string())),
    };
    let obj = match value.as_object() {
        Some(entries) => entries,
        None => {
            return Err((
                None,
                INVALID_REQUEST,
                "invalid request: expected a JSON object".to_owned(),
            ))
        }
    };

    let id = match lookup(obj, "id") {
        None => None,
        Some(v) if is_rpc_id(v) => Some(v.clone()),
        Some(_) => {
            return Err((
                None,
                INVALID_REQUEST,
                "invalid request: id must be a string, number, or null".to_owned(),
            ))
        }
    };

    match lookup(obj, "jsonrpc").and_then(Json::as_str) {
        Some("2.0") => {}
        _ => {
            return Err((
                id,
                INVALID_REQUEST,
                "invalid request: jsonrpc must be \"2.0\"".to_owned(),
            ))
        }
    }

    let method = match lookup(obj, "method").and_then(Json::as_str) {
        Some(m) if !m.is_empty() => m.to_owned(),
        _ => {
            return Err((
                id,
                INVALID_REQUEST,
                "invalid request: method must be a string".to_owned(),
            ))
        }
    };

    let params = match lookup(obj, "params") {
        None => Json::obj(vec![]),
        Some(Json::Object(entries)) => Json::Object(entries.clone()),
        Some(Json::Array(_)) => {
            return Err((
                id,
                INVALID_PARAMS,
                "invalid params: params must be an object".to_owned(),
            ))
        }
        Some(_) => {
            return Err((
                id,
                INVALID_PARAMS,
                "invalid params: params must be an object".to_owned(),
            ))
        }
    };

    Ok(RpcRequest {
        method,
        id,
        params,
    })
}

/// Compact JSON-RPC result line. `id` is JSON null when the request id is `None`.
pub fn encode_result(id: &Option<Json>, result: &Json) -> String {
    let body = Json::obj(vec![
        ("jsonrpc", Json::from("2.0")),
        ("id", id.clone().unwrap_or(Json::Null)),
        ("result", result.clone()),
    ]);
    body.to_string_compact()
}

/// Compact JSON-RPC error line. `id` is JSON null when the request id is `None`.
pub fn encode_error(id: &Option<Json>, code: i64, message: &str) -> String {
    let err = Json::obj(vec![
        ("code", Json::Int(code)),
        ("message", Json::from(message)),
    ]);
    let body = Json::obj(vec![
        ("jsonrpc", Json::from("2.0")),
        ("id", id.clone().unwrap_or(Json::Null)),
        ("error", err),
    ]);
    body.to_string_compact()
}

/// `initialize` result. Unknown or missing protocol versions fall back to [`LATEST_PROTOCOL`].
pub fn initialize_result(requested: Option<&str>) -> Json {
    let protocol = requested
        .filter(|v| PROTOCOLS.contains(v))
        .unwrap_or(LATEST_PROTOCOL);
    Json::obj(vec![
        ("protocolVersion", Json::from(protocol)),
        (
            "capabilities",
            Json::obj(vec![(
                "tools",
                Json::obj(vec![("listChanged", Json::Bool(false))]),
            )]),
        ),
        (
            "serverInfo",
            Json::obj(vec![
                ("name", Json::from(SERVER_NAME)),
                ("version", Json::from(SERVER_VERSION)),
            ]),
        ),
        (
            "instructions",
            Json::from(
                "Forkline MCP tools only read and write paths confined to the project root.",
            ),
        ),
    ])
}

/// MCP `tools/call` result. Oversized payloads spill to `root/build/mcp/results`.
pub fn cap_tool_payload(root: &Path, obj: Json, is_error: bool) -> Result<Json, String> {
    cap_tool_payload_with_cap(root, obj, is_error, OUTPUT_CAP_BYTES)
}

pub fn cap_tool_payload_with_cap(
    root: &Path,
    obj: Json,
    is_error: bool,
    cap_bytes: usize,
) -> Result<Json, String> {
    let jail = PathJail::new(root).map_err(|e| e.to_string())?;
    cap_tool_payload_jailed(&jail, obj, is_error, cap_bytes)
}

pub fn cap_tool_payload_jailed(
    jail: &PathJail,
    obj: Json,
    is_error: bool,
    cap_bytes: usize,
) -> Result<Json, String> {
    let compact = obj.to_string_compact();
    let payload = if compact.len() <= cap_bytes {
        obj
    } else {
        spill(jail, &obj, &compact)?
    };
    let text = payload.to_string_compact();
    Ok(Json::obj(vec![
        (
            "content",
            Json::Array(vec![Json::obj(vec![
                ("type", Json::from("text")),
                ("text", Json::from(text)),
            ])]),
        ),
        ("structuredContent", payload),
        ("isError", Json::Bool(is_error)),
    ]))
}

fn spill(jail: &PathJail, obj: &Json, compact: &str) -> Result<Json, String> {
    use std::sync::atomic::{AtomicU64, Ordering};
    static SPILL_SEQ: AtomicU64 = AtomicU64::new(0);
    let dir = jail
        .confine("build/mcp/results", false)
        .map_err(|e| format!("confine results dir: {e}"))?;
    fs::create_dir_all(&dir).map_err(|e| format!("create results dir: {e}"))?;
    let ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_err(|e| format!("clock: {e}"))?
        .as_millis();
    let seq = SPILL_SEQ.fetch_add(1, Ordering::Relaxed);
    let rel_target = format!("build/mcp/results/result_{ms}_{seq}.json");
    let path = jail
        .confine(&rel_target, false)
        .map_err(|e| format!("confine result file: {e}"))?;
    fs::write(&path, compact).map_err(|e| format!("write result file: {e}"))?;

    let rel = relative_slash(jail.root(), &path);
    let mut owned: Vec<(String, Json)> = Vec::new();
    owned.push(("trunc".to_owned(), Json::Bool(true)));
    owned.push(("result_file".to_owned(), Json::from(rel)));
    owned.push(("bytes".to_owned(), Json::UInt(compact.len() as u64)));

    let mut keys: Vec<Json> = Vec::new();
    if let Some(fields) = obj.as_object() {
        for (k, _) in fields.iter().take(60) {
            keys.push(Json::from(k.clone()));
        }
        for (k, v) in fields {
            if is_small_scalar(v) {
                owned.push((k.clone(), v.clone()));
            }
        }
    }
    owned.push(("keys".to_owned(), Json::Array(keys)));
    Ok(Json::Object(owned))
}

fn is_small_scalar(v: &Json) -> bool {
    match v {
        Json::Array(_) | Json::Object(_) => false,
        other => other.to_string_compact().len() < 300,
    }
}

fn relative_slash(root: &Path, path: &Path) -> String {
    let rel = path.strip_prefix(root).unwrap_or(path);
    let mut out = String::new();
    for (i, c) in rel.components().enumerate() {
        if i > 0 {
            out.push('/');
        }
        out.push_str(&c.as_os_str().to_string_lossy());
    }
    out
}

fn lookup<'a>(entries: &'a [(String, Json)], key: &str) -> Option<&'a Json> {
    entries
        .iter()
        .rev()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
}

fn is_rpc_id(v: &Json) -> bool {
    matches!(
        v,
        Json::Null | Json::Str(_) | Json::Int(_) | Json::UInt(_) | Json::Float(_)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rpc_parse_request_and_encode_result() {
        let req = parse_rpc_line(r#"{"jsonrpc":"2.0","id":1,"method":"ping","params":{}}"#)
            .expect("parse");
        assert_eq!(req.method, "ping");
        let line = encode_result(&req.id, &Json::obj(vec![("ok", Json::Bool(true))]));
        assert!(!line.ends_with('\n'));
        let parsed = Json::parse(&line).expect("encode parses");
        assert_eq!(parsed.get("id").and_then(Json::as_i64), Some(1));
        assert!(parsed.get("result").is_some());
        assert_eq!(parsed.get("jsonrpc").and_then(Json::as_str), Some("2.0"));
    }

    #[test]
    fn rpc_parse_notification_has_no_id() {
        let req = parse_rpc_line(r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#)
            .expect("parse");
        assert!(req.id.is_none());
        assert_eq!(req.method, "notifications/initialized");
        assert!(req.params.as_object().unwrap().is_empty());
    }

    #[test]
    fn rpc_cap_spills_over_60000_to_results_file() {
        let big = "x".repeat(60_050);
        let original = Json::obj(vec![
            ("note", Json::from("ok")),
            ("blob", Json::from(big)),
        ]);
        let root = std::env::temp_dir().join(format!(
            "forkline-mcp-rpc-{}",
            SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();

        let wrapped = cap_tool_payload(&root, original.clone(), false).expect("cap");
        let structured = wrapped.get("structuredContent").expect("structured");
        assert_eq!(
            structured.get("trunc").and_then(Json::as_bool),
            Some(true)
        );
        let rel = structured
            .get("result_file")
            .and_then(Json::as_str)
            .expect("result_file");
        assert!(!rel.starts_with('/'));
        let file = root.join(rel);
        assert!(
            file.starts_with(root.join("build").join("mcp").join("results")),
            "{file:?}"
        );
        let on_disk = fs::read_to_string(&file).expect("read spill");
        assert_eq!(on_disk, original.to_string_compact());
        let text = wrapped
            .get("content")
            .and_then(Json::as_array)
            .and_then(|a| a.first())
            .and_then(|c| c.get("text"))
            .and_then(Json::as_str)
            .expect("text");
        assert!(text.len() <= OUTPUT_CAP_BYTES);
        assert_eq!(wrapped.get("isError").and_then(Json::as_bool), Some(false));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn initialize_uses_requested_protocol_or_latest() {
        let known = initialize_result(Some("2024-11-05"));
        assert_eq!(
            known.get("protocolVersion").and_then(Json::as_str),
            Some("2024-11-05")
        );
        let latest = initialize_result(Some("1999-01-01"));
        assert_eq!(
            latest.get("protocolVersion").and_then(Json::as_str),
            Some(LATEST_PROTOCOL)
        );
        assert_eq!(
            latest
                .get("capabilities")
                .and_then(|c| c.get("tools"))
                .and_then(|t| t.get("listChanged"))
                .and_then(Json::as_bool),
            Some(false)
        );
    }

    #[test]
    fn parse_errors_use_spec_codes() {
        let (id, code, _) = parse_rpc_line("not json").unwrap_err();
        assert!(id.is_none());
        assert_eq!(code, PARSE_ERROR);
        let (id, code, _) =
            parse_rpc_line(r#"{"jsonrpc":"2.0","id":1,"method":"ping","params":[]}"#).unwrap_err();
        assert_eq!(id.as_ref().and_then(Json::as_i64), Some(1));
        assert_eq!(code, INVALID_PARAMS);
        let line = encode_error(&Some(Json::Int(7)), METHOD_NOT_FOUND, "nope");
        let parsed = Json::parse(&line).unwrap();
        assert_eq!(
            parsed
                .get("error")
                .and_then(|e| e.get("code"))
                .and_then(Json::as_i64),
            Some(METHOD_NOT_FOUND)
        );
    }
}
