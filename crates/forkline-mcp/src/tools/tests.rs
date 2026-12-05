use super::*;
use forkline_base::Json;


    const PIPE: &str = r#"
library ieee;
use ieee.std_logic_1164.all;

entity dut is
  port (
    clk : in std_logic;
    i_d : in std_logic_vector(7 downto 0)
  );
end entity dut;

architecture rtl of dut is
  signal r_q   : std_logic_vector(7 downto 0) := (others => '0');
  signal r_out : std_logic_vector(7 downto 0) := (others => '0');
begin
  process(clk)
  begin
    if rising_edge(clk) then
      r_q <= i_d;
      r_out <= r_q;
    end if;
  end process;
end architecture rtl;

library ieee;
use ieee.std_logic_1164.all;

entity tb is
end entity tb;

architecture sim of tb is
  signal clk : std_logic := '0';
  signal i_d : std_logic_vector(7 downto 0) := (others => '0');
begin
  clk <= not clk after 5 ns;
  u_dut : entity work.dut port map (clk => clk, i_d => i_d);

  process
  begin
    i_d <= "10101010";
    wait;
  end process;
end architecture sim;
"#;

    fn temp_root() -> PathBuf {
        let dir = std::env::temp_dir().join(format!(
            "forkline-mcp-diff-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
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
            Json::obj(vec![("name", Json::from(name)), ("arguments", args)]),
        );
        let resp = server.handle_line(&line).expect("response");
        Json::parse(&resp).unwrap_or_else(|e| panic!("parse {resp}: {e}"))
    }

    fn structured(resp: &Json) -> &Json {
        resp.get("result")
            .and_then(|r| r.get("structuredContent"))
            .expect("structuredContent")
    }

    #[test]
    fn mcp_diff_and_slice_pinpoint_inject() {
        let root = temp_root();
        fs::write(root.join("tb.vhd"), PIPE).unwrap();
        let mut server = McpServer::new(&root, 4).unwrap();
        let loaded = call(
            &mut server,
            1,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("tb.vhd")])),
                ("provenance", Json::Bool(true)),
            ]),
        );
        let body = structured(&loaded);
        assert_eq!(body.get("ok").and_then(Json::as_bool), Some(true), "{body:?}");
        assert_eq!(body.get("provenance").and_then(Json::as_bool), Some(true));
        let sid = body.get("session_id").and_then(Json::as_str).unwrap().to_owned();

        let diff_args = Json::obj(vec![
            ("session_id", Json::from(sid.as_str())),
            ("inject", Json::from(".tb.u_dut.r_q")),
            ("bit", Json::from(0_i64)),
            ("at", Json::from("15ns")),
            ("until", Json::from("40ns")),
            ("sig", Json::from(".tb.u_dut.r_out")),
        ]);
        let diff = call(&mut server, 2, "forkline_diff", diff_args.clone());
        let body = structured(&diff);
        assert_eq!(body.get("ok").and_then(Json::as_bool), Some(true), "{body:?}");
        let root_obj = body.get("root").expect("root");
        let root_path = root_obj.get("path").and_then(Json::as_str).unwrap_or("");
        assert!(root_path.ends_with("r_q"), "{root_path}");
        let kind = root_obj.get("kind").and_then(Json::as_str).unwrap_or("");
        let line = root_obj.get("line").and_then(Json::as_u64);
        assert!(
            line.is_some() || kind == "deposit" || kind == "force",
            "root {root_obj:?}"
        );

        let ran = call(
            &mut server,
            3,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("40ns")),
            ]),
        );
        assert_eq!(structured(&ran).get("ok").and_then(Json::as_bool), Some(true), "{ran:?}");

        let sliced = call(
            &mut server,
            4,
            "forkline_slice",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("path", Json::from(".tb.u_dut.r_out")),
            ]),
        );
        let body = structured(&sliced);
        assert_eq!(body.get("ok").and_then(Json::as_bool), Some(true), "{body:?}");
        let hops = body.get("hops").and_then(Json::as_array).expect("hops");
        assert!(
            hops.iter().any(|h| {
                h.get("path")
                    .and_then(Json::as_str)
                    .map(|p| p.ends_with("r_q") || p.ends_with("r_out"))
                    .unwrap_or(false)
            }),
            "{hops:?}"
        );
        assert!(
            hops.iter().any(|h| h.get("line").and_then(Json::as_u64).unwrap_or(0) > 0),
            "{hops:?}"
        );

        let probe = call(&mut server, 5, "probe_diff", diff_args);
        assert_eq!(
            structured(&probe).get("ok").and_then(Json::as_bool),
            Some(true),
            "{probe:?}"
        );

        // Regression test: checkpoint -> branch -> deposit -> step -> forkline_diff_branches
        let _ = call(
            &mut server,
            6,
            "forkline_checkpoint",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from("at40")),
            ]),
        );
        let _ = call(
            &mut server,
            7,
            "forkline_branch",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from("mutated")),
                ("from", Json::from("at40")),
            ]),
        );
        let _ = call(
            &mut server,
            8,
            "forkline_deposit",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("path", Json::from(".tb.u_dut.r_q")),
                ("value", Json::from("1")),
                ("bit", Json::from(0_i64)),
            ]),
        );
        let _ = call(
            &mut server,
            9,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("60ns")),
            ]),
        );
        let db_resp = call(
            &mut server,
            10,
            "forkline_diff_branches",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("left", Json::from("main")),
                ("right", Json::from("mutated")),
                ("until", Json::from("60ns")),
            ]),
        );
        let db_body = structured(&db_resp);
        assert_eq!(
            db_body.get("ok").and_then(Json::as_bool),
            Some(true),
            "forkline_diff_branches failed: {db_body:?}"
        );
        let db_root = db_body.get("root").expect("root");
        assert!(
            db_root
                .get("path")
                .and_then(Json::as_str)
                .unwrap_or("")
                .ends_with("r_q"),
            "root={db_root:?}"
        );
        assert_eq!(
            db_root.get("kind").and_then(Json::as_str),
            Some("deposit"),
            "deposit must be labeled deposit, not force: {db_root:?}"
        );

        // Regression test: forkline_get with `at` must be read-only (not rewind active head!)
        let before_t = server.sessions.session(&sid).unwrap().now_fs();
        let ro = call(
            &mut server,
            11,
            "forkline_get",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("path", Json::from(".tb.u_dut.r_q")),
                ("at", Json::from("40ns")),
            ]),
        );
        assert_eq!(structured(&ro).get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(
            server.sessions.session(&sid).unwrap().now_fs(),
            before_t,
            "forkline_get(at=...) must not mutate active branch time"
        );

        // Regression test: forkline_close frees the session slot
        let closed = call(
            &mut server,
            12,
            "forkline_close",
            Json::obj(vec![("session_id", Json::from(sid.as_str()))]),
        );
        assert_eq!(
            structured(&closed).get("ok").and_then(Json::as_bool),
            Some(true)
        );
        assert!(server.sessions.sessions.is_empty());

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn mcp_v2_cov_psl_formal_and_xguard_tools() {
        let root = temp_root();
        fs::write(root.join("pipe.vhd"), PIPE).unwrap();
        let mut server = McpServer::new(root.clone(), 4).unwrap();

        let loaded = call(
            &mut server,
            1,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("pipe.vhd")])),
            ]),
        );
        let sid = structured(&loaded)
            .get("session_id")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();

        // 1. forkline_cov_report
        let cov = call(
            &mut server,
            2,
            "forkline_cov_report",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("50ns")),
            ]),
        );
        let cov_b = structured(&cov);
        assert_eq!(cov_b.get("ok").and_then(Json::as_bool), Some(true));
        assert!(cov_b.get("coverage").is_some());

        // 2. forkline_psl_status
        let psl = call(
            &mut server,
            3,
            "forkline_psl_status",
            Json::obj(vec![("session_id", Json::from(sid.as_str()))]),
        );
        assert_eq!(structured(&psl).get("ok").and_then(Json::as_bool), Some(true));

        // 3. forkline_formal_smt2 (strict default rejects unmodeled TB wait process; allow_partial emits partial SMT2)
        let fmt_strict = call(
            &mut server,
            4,
            "forkline_formal_smt2",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("cycles", Json::UInt(4)),
                ("target", Json::from(".tb.u_dut.r_out=0xAA")),
            ]),
        );
        assert_eq!(structured(&fmt_strict).get("ok").and_then(Json::as_bool), Some(false));

        let fmt = call(
            &mut server,
            40,
            "forkline_formal_smt2",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("cycles", Json::UInt(4)),
                ("target", Json::from(".tb.u_dut.r_out=0xAA")),
                ("allow_partial", Json::Bool(true)),
            ]),
        );
        let fmt_b = structured(&fmt);
        assert_eq!(fmt_b.get("ok").and_then(Json::as_bool), Some(true), "{fmt_b:?}");
        assert_eq!(fmt_b.get("partial_model").and_then(Json::as_bool), Some(true));
        assert!(fmt_b
            .get("smt2")
            .and_then(Json::as_str)
            .unwrap_or("")
            .contains("(set-logic QF_BV)"));

        // 4. forkline_tbf_xguard (mixed-case scope is normalized to lowercase!)
        let xg = call(
            &mut server,
            5,
            "forkline_tbf_xguard",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("arm", Json::Bool(true)),
                ("scope", Json::from("*.U_Dut.*")),
            ]),
        );
        let xg_b = structured(&xg);
        assert_eq!(xg_b.get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(xg_b.get("armed").and_then(Json::as_bool), Some(true));
        assert_eq!(xg_b.get("scope").and_then(Json::as_str), Some("*.u_dut.*"));
        assert!(server
            .sessions
            .session(&sid)
            .unwrap()
            .active_state()
            .tbf
            .xguard_matches(".tb.u_dut.r_out"));

        // 5. Security regression: forkline_formal_smt2 rejects non-allowlisted solver binaries
        let bad_solver = call(
            &mut server,
            6,
            "forkline_formal_smt2",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("cycles", Json::UInt(2)),
                ("solver", Json::from("powershell")),
            ]),
        );
        let bad_b = structured(&bad_solver);
        assert_eq!(bad_b.get("ok").and_then(Json::as_bool), Some(false));
        assert!(bad_b
            .get("err")
            .and_then(Json::as_str)
            .unwrap_or("")
            .contains("unsupported solver"));

        // 6. Live session coverage: forkline_load(coverage=true) tracks active branch without re-sim
        let loaded_cov = call(
            &mut server,
            7,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("pipe.vhd")])),
                ("coverage", Json::Bool(true)),
            ]),
        );
        let sid_cov = structured(&loaded_cov)
            .get("session_id")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();
        let _ = call(
            &mut server,
            8,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("until", Json::from("50ns")),
            ]),
        );
        let live_cov = call(
            &mut server,
            9,
            "forkline_cov_report",
            Json::obj(vec![("session_id", Json::from(sid_cov.as_str()))]),
        );
        let live_b = structured(&live_cov);
        assert_eq!(live_b.get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(live_b.get("live_branch").and_then(Json::as_bool), Some(true));
        assert!(live_b.get("coverage").is_some());

        // 7. MCP v3: wave sparkline, fault campaign, close holes & BTOR2 export
        let spark = call(
            &mut server,
            10,
            "forkline_wave_sparkline",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                (
                    "signals",
                    Json::Array(vec![Json::from("clk"), Json::from(".tb.u_dut.r_out")]),
                ),
                ("from", Json::from("0ns")),
                ("to", Json::from("50ns")),
                ("samples", Json::UInt(10)),
            ]),
        );
        let spark_b = structured(&spark);
        assert_eq!(spark_b.get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(
            spark_b
                .get("waves")
                .and_then(Json::as_array)
                .map(|a| a.len()),
            Some(2)
        );

        let btor = call(
            &mut server,
            11,
            "forkline_formal_btor2",
            Json::obj(vec![("session_id", Json::from(sid_cov.as_str()))]),
        );
        let btor_b = structured(&btor);
        assert_eq!(btor_b.get("ok").and_then(Json::as_bool), Some(true));
        assert!(btor_b
            .get("btor2")
            .and_then(Json::as_str)
            .unwrap_or("")
            .contains("sort bitvec"));

        let fc = call(
            &mut server,
            12,
            "forkline_fault_campaign",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("scope", Json::from(".tb.u_dut")),
                ("at", Json::Array(vec![Json::from("15ns")])),
                ("stop", Json::from("40ns")),
                ("model", Json::from("seu")),
                ("coi_prune", Json::Bool(true)),
            ]),
        );
        let fc_b = structured(&fc);
        assert_eq!(fc_b.get("ok").and_then(Json::as_bool), Some(true));
        assert!(fc_b.get("total_faults").and_then(Json::as_u64).unwrap_or(0) > 0);

        let holes = call(
            &mut server,
            13,
            "forkline_close_holes",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("cycles", Json::UInt(4)),
            ]),
        );
        let holes_b = structured(&holes);
        assert_eq!(holes_b.get("ok").and_then(Json::as_bool), Some(true));

        let cdc = call(
            &mut server,
            14,
            "forkline_cdc",
            Json::obj(vec![("session_id", Json::from(sid_cov.as_str()))]),
        );
        let cdc_b = structured(&cdc);
        assert_eq!(cdc_b.get("ok").and_then(Json::as_bool), Some(true));
        assert!(cdc_b.get("domains").and_then(Json::as_array).is_some());

        let chaos = call(
            &mut server,
            15,
            "forkline_chaos",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("at", Json::from("0ns")),
                ("stop", Json::from("40ns")),
                ("rdw", Json::Bool(true)),
            ]),
        );
        let chaos_b = structured(&chaos);
        assert_eq!(chaos_b.get("ok").and_then(Json::as_bool), Some(true));

        let mine = call(
            &mut server,
            16,
            "forkline_mine",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("stop", Json::from("60ns")),
                ("emit_hw_monitor", Json::Bool(true)),
            ]),
        );
        let mine_b = structured(&mine);
        assert_eq!(mine_b.get("ok").and_then(Json::as_bool), Some(true));
        assert!(mine_b
            .get("hw_monitor_vhdl")
            .and_then(Json::as_str)
            .unwrap_or("")
            .contains("o_syndrome"));

        // Write a small CSV capture inside the jailed root and replay via forkline_hw_replay.
        let cap_file = root.join("capture.csv");
        fs::write(&cap_file, "time_ns,i_clk\n0,0\n5,1\n10,0\n").unwrap();
        let hwr = call(
            &mut server,
            17,
            "forkline_hw_replay",
            Json::obj(vec![
                ("session_id", Json::from(sid_cov.as_str())),
                ("capture", Json::from("capture.csv")),
            ]),
        );
        let hwr_b = structured(&hwr);
        assert_eq!(hwr_b.get("ok").and_then(Json::as_bool), Some(true));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn mcp_session_id_jail_vcd_readonly_queries_and_linear_glob() {
        let root = temp_root();
        fs::write(root.join("pipe.vhd"), PIPE).unwrap();
        let mut server = McpServer::new(root.clone(), 4).unwrap();

        // 1. Invalid session_id characters & unknown session in tool_vcd must NOT create wave dir
        for bad_sid in ["../escape", "s1/foo", "s1\\foo", "s1.bad", "s1:ads", ""] {
            let r = call(
                &mut server,
                1,
                "forkline_vcd",
                Json::obj(vec![
                    ("session_id", Json::from(bad_sid)),
                    ("from", Json::from("0ns")),
                    ("to", Json::from("10ns")),
                ]),
            );
            assert_eq!(
                r.get("result")
                    .and_then(|res| res.get("isError"))
                    .and_then(Json::as_bool),
                Some(true),
                "bad sid {bad_sid} must fail"
            );
        }
        let missing_vcd = call(
            &mut server,
            2,
            "forkline_vcd",
            Json::obj(vec![
                ("session_id", Json::from("s999")),
                ("from", Json::from("0ns")),
                ("to", Json::from("10ns")),
            ]),
        );
        assert_eq!(structured(&missing_vcd).get("ok").and_then(Json::as_bool), Some(false));
        assert!(
            !root.join("build").join("mcp").join("waves").exists(),
            "unknown session must not create build/mcp/waves"
        );

        // 2. tool_when, tool_changes, and tool_vcd must preserve active head and user checkpoints
        let loaded = call(
            &mut server,
            3,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb")),
                ("src", Json::Array(vec![Json::from("pipe.vhd")])),
                ("auto_checkpoint_ns", Json::UInt(5)),
            ]),
        );
        let sid = structured(&loaded)
            .get("session_id")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();
        let _ = call(
            &mut server,
            4,
            "forkline_checkpoint",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("name", Json::from(".__vcd_save")),
            ]),
        );
        let _ = call(
            &mut server,
            5,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("35ns")),
            ]),
        );
        let head_before = server.sessions.session(&sid).unwrap().now_fs();
        assert_eq!(head_before, 35_000_000);

        let when_r = call(
            &mut server,
            6,
            "probe_when",
            Json::obj(vec![
                ("session", Json::from(sid.as_str())),
                ("expression", Json::from("clk == '1'")),
                ("from", Json::from("0ns")),
                ("to", Json::from("20ns")),
            ]),
        );
        assert_eq!(structured(&when_r).get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(server.sessions.session(&sid).unwrap().now_fs(), head_before);

        let ch_r = call(
            &mut server,
            7,
            "probe_changes",
            Json::obj(vec![
                ("session", Json::from(sid.as_str())),
                ("signal", Json::from("clk")),
                ("from", Json::from("0ns")),
                ("to", Json::from("20ns")),
            ]),
        );
        assert_eq!(structured(&ch_r).get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(server.sessions.session(&sid).unwrap().now_fs(), head_before);

        let vcd_r = call(
            &mut server,
            8,
            "forkline_vcd",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("from", Json::from("5ns")),
                ("to", Json::from("25ns")),
            ]),
        );
        assert_eq!(structured(&vcd_r).get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(server.sessions.session(&sid).unwrap().now_fs(), head_before);
        assert!(
            server
                .sessions
                .session(&sid)
                .unwrap()
                .checkpoints
                .contains_key(".__vcd_save"),
            "user checkpoint must not be deleted by tool_vcd"
        );

        // 3. Adversarial glob patterns must finish in linear time
        let adv_pat = "*a*a*a*a*a*a*a*a*a*a*a*a*a*a*a*b";
        let adv_txt = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaac";
        assert!(!comp_match(adv_pat, adv_txt));
        assert!(!star_match(adv_pat, adv_txt));
        assert!(glob_match("**/*pipe*.vhd", "a/b/c/pipe_test.vhd"));

        let _ = fs::remove_dir_all(&root);
    }

    #[test]
    fn mcp_blocks_vhdl_runtime_textio_escape_outside_jail() {
        let outer = temp_root();
        let jail_root = outer.join("proj");
        fs::create_dir_all(&jail_root).unwrap();
        let outside_secret = outer.join("secret.txt");
        let outside_write = outer.join("pwned.txt");
        fs::write(&outside_secret, "TOP_SECRET_HOST_DATA\n").unwrap();

        let escape_vhdl = r#"
use std.textio.all;
entity tb_escape is end entity;
architecture sim of tb_escape is
begin
  process
    file f_in  : text;
    file f_out : text;
    variable st_r, st_w, st_ok : file_open_status;
    variable l : line;
  begin
    file_open(st_r, f_in, "../secret.txt", read_mode);
    assert st_r = name_error report "read escape was NOT blocked!" severity error;

    file_open(st_w, f_out, "../pwned.txt", write_mode);
    assert st_w = name_error report "write escape was NOT blocked!" severity error;

    file_open(st_ok, f_out, "allowed_inside.txt", write_mode);
    assert st_ok = open_ok report "in-jail write should succeed" severity error;
    write(l, string'("SAFE"));
    writeline(f_out, l);
    file_close(f_out);
    wait;
  end process;
end architecture;
"#;
        fs::write(jail_root.join("tb_escape.vhd"), escape_vhdl).unwrap();

        let mut server = McpServer::new(jail_root.clone(), 4).unwrap();
        let loaded = call(
            &mut server,
            1,
            "forkline_load",
            Json::obj(vec![
                ("top", Json::from("tb_escape")),
                ("src", Json::Array(vec![Json::from("tb_escape.vhd")])),
            ]),
        );
        let sid = structured(&loaded)
            .get("session_id")
            .and_then(Json::as_str)
            .unwrap()
            .to_owned();

        let run_r = call(
            &mut server,
            2,
            "forkline_run",
            Json::obj(vec![
                ("session_id", Json::from(sid.as_str())),
                ("until", Json::from("10ns")),
            ]),
        );
        assert_eq!(structured(&run_r).get("ok").and_then(Json::as_bool), Some(true));
        assert_eq!(
            server.sessions.session(&sid).unwrap().active_state().errors,
            0,
            "escape assertions must pass with 0 errors: {:?}",
            server.sessions.session(&sid).unwrap().active_state().output_lines
        );
        assert!(
            !outside_write.exists(),
            "outside file must never be created by jailed VHDL simulation"
        );
        assert!(
            jail_root.join("allowed_inside.txt").exists(),
            "jailed file inside project root should be created"
        );

        let _ = fs::remove_dir_all(&outer);
    }
