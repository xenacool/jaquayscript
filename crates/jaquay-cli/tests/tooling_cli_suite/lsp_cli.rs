// End-to-end stdio JSON-RPC 2.0 integration tests for `jaquay lsp`.

use serde_json::{Value as JsonValue, json};
use std::io::{BufRead, BufReader, Read, Write};
use std::path::PathBuf;
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";
const DUNGEON_BUG: &str = "examples/mini_jaquays/dungeon_softlock_bug.jaq";

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

struct LspClient {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
    next_id: i64,
}

impl LspClient {
    fn spawn(extra_args: &[&str]) -> Self {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_jaquay"));
        cmd.arg("lsp")
            .args(extra_args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = cmd.spawn().expect("spawn jaquay lsp");
        let stdin = child.stdin.take().expect("stdin");
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        Self {
            child,
            stdin,
            stdout,
            next_id: 1,
        }
    }

    fn send_raw(&mut self, msg: &JsonValue) {
        let body = serde_json::to_vec(msg).expect("serialize lsp msg");
        write!(self.stdin, "Content-Length: {}\r\n\r\n", body.len()).expect("write header");
        self.stdin.write_all(&body).expect("write body");
        self.stdin.flush().expect("flush");
    }

    fn request(&mut self, method: &str, params: JsonValue) -> JsonValue {
        let id = self.next_id;
        self.next_id += 1;
        self.send_raw(&json!({
            "jsonrpc": "2.0",
            "id": id,
            "method": method,
            "params": params,
        }));
        loop {
            let msg = self.recv();
            if msg.get("id").and_then(|v| v.as_i64()) == Some(id) {
                return msg;
            }
        }
    }

    fn notify(&mut self, method: &str, params: JsonValue) {
        self.send_raw(&json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params,
        }));
    }

    fn recv(&mut self) -> JsonValue {
        let mut content_length: Option<usize> = None;
        loop {
            let mut line = String::new();
            let n = self.stdout.read_line(&mut line).expect("read header line");
            assert!(n > 0, "unexpected EOF from jaquay lsp");
            let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
            if trimmed.is_empty() {
                break;
            }
            if let Some((k, v)) = trimmed.split_once(':')
                && k.trim().eq_ignore_ascii_case("Content-Length")
            {
                content_length = v.trim().parse().ok();
            }
        }
        let len = content_length.expect("missing Content-Length in server message");
        let mut buf = vec![0u8; len];
        self.stdout.read_exact(&mut buf).expect("read json body");
        serde_json::from_slice(&buf).expect("parse server json")
    }

    fn initialize(&mut self) -> JsonValue {
        let resp = self.request(
            "initialize",
            json!({
                "processId": null,
                "rootUri": null,
                "capabilities": {}
            }),
        );
        self.notify("initialized", json!({}));
        resp
    }

    fn shutdown_and_exit(mut self) -> i32 {
        let resp = self.request("shutdown", JsonValue::Null);
        assert!(resp.get("error").is_none(), "shutdown failed: {resp}");
        self.notify("exit", JsonValue::Null);
        drop(self.stdin);
        let status = self.child.wait().expect("wait for jaquay lsp");
        status.code().unwrap_or(-1)
    }
}

fn find_line_and_col(src: &str, needle: &str) -> (u32, u32) {
    for (line_idx, line) in src.lines().enumerate() {
        if line.trim_start().starts_with("//") {
            continue;
        }
        if let Some(col) = line.find(needle) {
            return (line_idx as u32, col as u32);
        }
    }
    panic!("needle '{needle}' not found in source");
}

#[test]
fn lsp_lifecycle_diagnostics_and_edit_recovery() {
    let dungeon_src = std::fs::read_to_string(repo_path(DUNGEON)).unwrap();
    let bug_src = std::fs::read_to_string(repo_path(DUNGEON_BUG)).unwrap();

    let mut client = LspClient::spawn(&[]);
    let init = client.initialize();
    let caps = &init["result"]["capabilities"];
    assert_eq!(caps["hoverProvider"], json!(true));
    assert_eq!(caps["definitionProvider"], json!(true));
    assert_eq!(caps["documentSymbolProvider"], json!(true));

    // 1. Open valid dungeon.jaq -> 0 errors, 0 warnings
    let uri = "file:///workspace/dungeon.jaq";
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri,
                "languageId": "jaquay",
                "version": 1,
                "text": dungeon_src,
            }
        }),
    );
    let diag_msg = client.recv();
    assert_eq!(diag_msg["method"], "textDocument/publishDiagnostics");
    assert_eq!(diag_msg["params"]["uri"], uri);
    let diags = diag_msg["params"]["diagnostics"].as_array().unwrap();
    assert!(
        diags.is_empty(),
        "clean dungeon.jaq should have zero diagnostics, got: {diags:?}"
    );

    // 2. Open dungeon_softlock_bug.jaq -> Error diagnostic on AlwaysWinnable with counterexample
    let bug_uri = "file:///workspace/dungeon_softlock_bug.jaq";
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": bug_uri,
                "languageId": "jaquay",
                "version": 1,
                "text": bug_src,
            }
        }),
    );
    let bug_diag_msg = client.recv();
    let bug_diags = bug_diag_msg["params"]["diagnostics"].as_array().unwrap();
    let aw_diag = bug_diags
        .iter()
        .find(|d| d["message"].as_str().unwrap_or("").contains("AlwaysWinnable"))
        .expect("expected AlwaysWinnable failure diagnostic");
    assert_eq!(aw_diag["severity"], json!(1), "failure must be Error (1)");
    assert_eq!(aw_diag["code"], json!("verification-fail"));
    assert!(
        aw_diag["message"]
            .as_str()
            .unwrap()
            .contains("Counterexample:"),
        "diagnostic should include counterexample summary: {aw_diag}"
    );
    let (expected_line, _) = find_line_and_col(&bug_src, "no_softlock AlwaysWinnable");
    assert_eq!(
        aw_diag["range"]["start"]["line"].as_u64(),
        Some(expected_line as u64),
        "diagnostic should anchor to AlwaysWinnable declaration line"
    );

    // 3. Introduce syntax error via didChange -> parse-error diagnostic emitted
    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 2 },
            "contentChanges": [{ "text": "region Entry;\nstate {\n  broken syntax !!!\n}\n" }]
        }),
    );
    let parse_msg = client.recv();
    let parse_diags = parse_msg["params"]["diagnostics"].as_array().unwrap();
    assert_eq!(parse_diags.len(), 1);
    assert_eq!(parse_diags[0]["severity"], json!(1));
    assert_eq!(parse_diags[0]["code"], json!("parse-error"));

    // 4. Restore valid dungeon.jaq -> diagnostics clear to empty
    client.notify(
        "textDocument/didChange",
        json!({
            "textDocument": { "uri": uri, "version": 3 },
            "contentChanges": [{ "text": dungeon_src }]
        }),
    );
    let recovered_msg = client.recv();
    assert!(
        recovered_msg["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty(),
        "restoring valid file must clear diagnostics"
    );

    // 5. didClose clears diagnostics for bug_uri
    client.notify(
        "textDocument/didClose",
        json!({ "textDocument": { "uri": bug_uri } }),
    );
    let closed_msg = client.recv();
    assert_eq!(closed_msg["params"]["uri"], bug_uri);
    assert!(closed_msg["params"]["diagnostics"].as_array().unwrap().is_empty());

    assert_eq!(client.shutdown_and_exit(), 0);
}

#[test]
fn lsp_definition_hover_and_document_symbols() {
    let dungeon_src = std::fs::read_to_string(repo_path(DUNGEON)).unwrap();
    let uri = "file:///workspace/dungeon.jaq";

    let mut client = LspClient::spawn(&[]);
    client.initialize();
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": uri,
                "languageId": "jaquay",
                "version": 1,
                "text": dungeon_src,
            }
        }),
    );
    let _ = client.recv(); // consume publishDiagnostics

    // Definition of `Vault` from a usage site (`at(Vault)`)
    let (use_line, use_col) = find_line_and_col(&dungeon_src, "at(Vault)");
    let (decl_line, _) = find_line_and_col(&dungeon_src, "region Entry");
    let def_resp = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": use_line, "character": use_col + 3 }
        }),
    );
    assert_eq!(def_resp["result"]["uri"], uri);
    assert_eq!(
        def_resp["result"]["range"]["start"]["line"].as_u64(),
        Some(decl_line as u64),
        "definition of Vault should jump to region declaration: {def_resp}"
    );

    // Hover on state variable `gold`
    let (gold_line, gold_col) = find_line_and_col(&dungeon_src, "gold: int");
    let hover_gold = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": gold_line, "character": gold_col + 1 }
        }),
    );
    let gold_md = hover_gold["result"]["contents"]["value"].as_str().unwrap();
    assert!(gold_md.contains("int[0..100]"), "hover on gold: {gold_md}");

    // Hover on host action `FightGuard`
    let (fg_line, fg_col) = find_line_and_col(&dungeon_src, "FightGuard");
    let hover_fg = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": fg_line, "character": fg_col + 2 }
        }),
    );
    let fg_md = hover_fg["result"]["contents"]["value"].as_str().unwrap();
    assert!(fg_md.contains("host action FightGuard"), "hover on FightGuard: {fg_md}");

    // Hover on property `AlwaysWinnable` shows live verification verdict
    let (aw_line, aw_col) = find_line_and_col(&dungeon_src, "AlwaysWinnable");
    let hover_aw = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": uri },
            "position": { "line": aw_line, "character": aw_col + 2 }
        }),
    );
    let aw_md = hover_aw["result"]["contents"]["value"].as_str().unwrap();
    assert!(aw_md.contains("PASS"), "hover on AlwaysWinnable: {aw_md}");

    // Document symbols include regions, state vars, actions, dialogue nodes, and properties
    let sym_resp = client.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": uri } }),
    );
    let syms = sym_resp["result"].as_array().unwrap();
    let names: Vec<&str> = syms
        .iter()
        .filter_map(|s| s["name"].as_str())
        .collect();
    for expected in [
        "Entry",
        "Vault",
        "gold",
        "PullLever",
        "FightGuard",
        "ShrineSage",
        "VaultKeeper",
        "AlwaysWinnable",
    ] {
        assert!(names.contains(&expected), "missing symbol '{expected}' in {names:?}");
    }

    assert_eq!(client.shutdown_and_exit(), 0);
}

#[test]
fn lsp_reports_unreachable_warnings_bounded_unknown_and_unknown_methods() {
    let dead_src = r#"
region Hub, Locked;
state {
    loc: region = Hub;
    done: bool = false;
}
navmap {
    edge Hub -> Locked when false;
}
action Finish() {
    requires !done;
    modifies done;
    done = true;
}
title: GhostNode
location: Locked
---
Ghost: Nobody ever visits me.
===
invariant Ok: true;
"#;

    // 1. Unreachable node warning + unknown notification/request handling
    let mut client = LspClient::spawn(&[]);
    client.initialize();
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": "file:///workspace/dead.jaq",
                "languageId": "jaquay",
                "version": 1,
                "text": dead_src,
            }
        }),
    );
    let diag_msg = client.recv();
    let diags = diag_msg["params"]["diagnostics"].as_array().unwrap();
    let ghost_warn = diags
        .iter()
        .find(|d| d["code"] == json!("unreachable-node"))
        .expect("expected unreachable-node warning");
    assert_eq!(ghost_warn["severity"], json!(2));
    let (ghost_line, _) = find_line_and_col(dead_src, "title: GhostNode");
    assert_eq!(ghost_warn["range"]["start"]["line"].as_u64(), Some(ghost_line as u64));

    // Unknown notification must be ignored cleanly; unknown request must return -32601
    client.notify("$/cancelRequest", json!({ "id": 999 }));
    let unknown_resp = client.request("workspace/nonExistentMethod", json!({}));
    assert_eq!(unknown_resp["error"]["code"], json!(-32601));
    assert_eq!(client.shutdown_and_exit(), 0);

    // 2. Bounded/Unknown warning when --max-states is too small
    let dungeon_src = std::fs::read_to_string(repo_path(DUNGEON)).unwrap();
    let mut bounded_client = LspClient::spawn(&["--max-states", "2"]);
    bounded_client.initialize();
    bounded_client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": "file:///workspace/bounded.jaq",
                "languageId": "jaquay",
                "version": 1,
                "text": dungeon_src,
            }
        }),
    );
    let bounded_msg = bounded_client.recv();
    let bounded_diags = bounded_msg["params"]["diagnostics"].as_array().unwrap();
    assert!(
        bounded_diags
            .iter()
            .any(|d| d["code"] == json!("bounded-unknown") && d["severity"] == json!(2)),
        "truncated LSP check must publish fail-closed bounded-unknown warnings: {bounded_diags:?}"
    );
    assert_eq!(bounded_client.shutdown_and_exit(), 0);
}

#[test]
fn lsp_supports_tag_definition_hover_and_cross_file_includes() {
    let dir = std::env::temp_dir().join(format!("jaquay_lsp_tags_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let inc_path = dir.join("shared_tags.jaq");
    std::fs::write(
        &inc_path,
        "// shared predicates\ntag ImportedTag = armed && gold >= 5;\n",
    )
    .unwrap();

    let main_path = dir.join("main.jaq");
    let main_src = r#"include "shared_tags.jaq";
region Plaza;
state {
    loc: region = Plaza;
    armed: bool = false;
    gold: int[0..10] = 5;
}
tag LocalTag = armed && ImportedTag;
action Arm() {
    requires !armed;
    modifies armed;
    armed = true;
}
invariant CheckTags: LocalTag => ImportedTag;
"#;
    std::fs::write(&main_path, main_src).unwrap();
    let main_uri = format!("file://{}", main_path.display());

    let mut client = LspClient::spawn(&[]);
    client.initialize();
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": main_uri,
                "languageId": "jaquay",
                "version": 1,
                "text": main_src,
            }
        }),
    );
    let diag_msg = client.recv();
    let diags = diag_msg["params"]["diagnostics"].as_array().unwrap();
    assert!(diags.is_empty(), "expected clean diagnostics, got: {diags:?}");

    // 1. Document symbols include LocalTag
    let syms = client.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": main_uri } }),
    );
    let sym_arr = syms["result"].as_array().unwrap();
    assert!(
        sym_arr.iter().any(|s| s["name"] == json!("LocalTag")),
        "expected LocalTag in documentSymbol: {sym_arr:?}"
    );

    // 2. Same-file go-to-definition on LocalTag inside `invariant CheckTags: LocalTag => ImportedTag;`
    let (use_line, local_col) = find_line_and_col(main_src, "LocalTag =>");
    let def_local = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": use_line, "character": local_col + 1 },
        }),
    );
    let (decl_line, _) = find_line_and_col(main_src, "tag LocalTag =");
    assert_eq!(def_local["result"]["uri"], json!(main_uri));
    assert_eq!(
        def_local["result"]["range"]["start"]["line"].as_u64(),
        Some(decl_line as u64)
    );

    // 3. Cross-file go-to-definition on ImportedTag jumps to shared_tags.jaq line 1 (0-based)
    let (imp_line, imp_col) = find_line_and_col(main_src, "=> ImportedTag;");
    let def_imp = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": imp_line, "character": imp_col + 4 },
        }),
    );
    let def_uri = def_imp["result"]["uri"].as_str().expect("imported tag uri");
    assert!(
        def_uri.ends_with("shared_tags.jaq"),
        "expected shared_tags.jaq target uri, got {def_uri}"
    );
    assert_eq!(def_imp["result"]["range"]["start"]["line"].as_u64(), Some(1));

    // 4. Hover on LocalTag expands the compiled boolean expression and codegen helper
    let hover = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": main_uri },
            "position": { "line": use_line, "character": local_col + 1 },
        }),
    );
    let md = hover["result"]["contents"]["value"].as_str().expect("hover markdown");
    assert!(md.contains("tag LocalTag ="), "hover missing tag signature: {md}");
    assert!(md.contains("armed"), "hover missing expanded expression: {md}");
    assert!(md.contains("StateSnapshot::is_local_tag()"), "hover missing codegen helper: {md}");

    assert_eq!(client.shutdown_and_exit(), 0);
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn lsp_supports_phase_missable_build_chain_passive_and_completions_on_showcases() {
    let blood_src = std::fs::read_to_string(repo_path("examples/showcase/blood_moon_chapel.jaq"))
        .expect("read blood_moon_chapel.jaq");
    let det_src =
        std::fs::read_to_string(repo_path("examples/showcase/detective_checks_and_builds.jaq"))
            .expect("read detective_checks_and_builds.jaq");

    let mut client = LspClient::spawn(&[]);
    let init = client.initialize();
    assert!(
        init["result"]["capabilities"]["completionProvider"].is_object(),
        "LSP must advertise completionProvider: {init}"
    );

    // --- 1. blood_moon_chapel.jaq (`phase`, bands, `ambient title:`, `missable_after`) ---
    let blood_uri = "file:///workspace/blood_moon_chapel.jaq";
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": blood_uri,
                "languageId": "jaquay",
                "version": 1,
                "text": blood_src,
            }
        }),
    );
    let blood_diag = client.recv();
    assert!(
        blood_diag["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty(),
        "blood_moon_chapel.jaq should have 0 diagnostics: {blood_diag}"
    );

    let blood_syms = client.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": blood_uri } }),
    );
    let bnames: Vec<&str> = blood_syms["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|s| s["name"].as_str())
        .collect();
    for expected in [
        "world_phase",
        "InsightWhispers",
        "HighInsightSight",
        "TalkChapelKeeper",
        "ChapelBlessing",
    ] {
        assert!(
            bnames.contains(&expected),
            "missing blood_moon_chapel symbol '{expected}' in {bnames:?}"
        );
    }

    // Definition on `BloodMoon` band usage jumps to `phase world_phase { Dusk, Night, BloodMoon };`
    let (bm_use_line, bm_use_col) = find_line_and_col(&blood_src, "world_phase < BloodMoon");
    let (phase_decl_line, _) = find_line_and_col(&blood_src, "phase world_phase {");
    let bm_def = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": blood_uri },
            "position": { "line": bm_use_line, "character": bm_use_col + 15 }
        }),
    );
    assert_eq!(
        bm_def["result"]["range"]["start"]["line"].as_u64(),
        Some(phase_decl_line as u64),
        "definition of BloodMoon should jump to phase declaration: {bm_def}"
    );

    // Hover on `world_phase` shows phase monotonicity + band labels; `insight` shows threshold bands
    let hover_wp = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": blood_uri },
            "position": { "line": bm_use_line, "character": bm_use_col + 2 }
        }),
    );
    let wp_md = hover_wp["result"]["contents"]["value"].as_str().unwrap();
    assert!(wp_md.contains("monotonic"), "world_phase hover missing monotonicity: {wp_md}");
    assert!(wp_md.contains("BloodMoon"), "world_phase hover missing BloodMoon band: {wp_md}");

    let (ins_line, ins_col) = find_line_and_col(&blood_src, "phase insight thresholds");
    let hover_ins = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": blood_uri },
            "position": { "line": ins_line, "character": ins_col + 7 }
        }),
    );
    let ins_md = hover_ins["result"]["contents"]["value"].as_str().unwrap();
    assert!(ins_md.contains("bands:") && ins_md.contains("15..="), "insight phase hover: {ins_md}");

    // Hover on `ChapelBlessing` (`missable_after`) and `TalkChapelKeeper` shows live PASS verdict
    let (cb_line, cb_col) = find_line_and_col(&blood_src, "ChapelBlessing:");
    let hover_cb = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": blood_uri },
            "position": { "line": cb_line, "character": cb_col + 2 }
        }),
    );
    let cb_md = hover_cb["result"]["contents"]["value"].as_str().unwrap();
    assert!(cb_md.contains("missable_after") && cb_md.contains("PASS"), "ChapelBlessing hover: {cb_md}");

    // --- 2. detective_checks_and_builds.jaq (`build`, `chain`, `<<passive>>`/`<<antipassive>>`, `<<mod>>`/`<<reopen_on>>`) ---
    let det_uri = "file:///workspace/detective_checks_and_builds.jaq";
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": det_uri,
                "languageId": "jaquay",
                "version": 1,
                "text": det_src,
            }
        }),
    );
    let det_diag = client.recv();
    assert!(
        det_diag["params"]["diagnostics"]
            .as_array()
            .unwrap()
            .is_empty(),
        "detective_checks_and_builds.jaq should have 0 diagnostics: {det_diag}"
    );

    let det_syms = client.request(
        "textDocument/documentSymbol",
        json!({ "textDocument": { "uri": det_uri } }),
    );
    let dnames: Vec<&str> = det_syms["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|s| s["name"].as_str())
        .collect();
    for expected in [
        "Thinker",
        "Physical",
        "Sensitive",
        "TorqueDorkArc",
        "CourtyardMutter",
        "FrailKnees",
        "Autopsy",
    ] {
        assert!(
            dnames.contains(&expected),
            "missing detective showcase symbol '{expected}' in {dnames:?}"
        );
    }

    // Disambiguated go-to-definition from `chain TorqueDorkArc: antipassive(Encyclopedia) -> passive(Encyclopedia);`
    let (chain_line, chain_col) = find_line_and_col(&det_src, "antipassive(Encyclopedia)");
    let (anti_decl_line, _) = find_line_and_col(&det_src, "<<antipassive Encyclopedia");
    let (pass_decl_line, _) = find_line_and_col(&det_src, "<<passive Encyclopedia");
    let def_anti = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": chain_line, "character": chain_col + 13 }
        }),
    );
    assert_eq!(
        def_anti["result"]["range"]["start"]["line"].as_u64(),
        Some(anti_decl_line as u64),
        "antipassive(Encyclopedia) should jump to <<antipassive Encyclopedia>>: {def_anti}"
    );
    let (pass_use_line, pass_use_col) = find_line_and_col(&det_src, "-> passive(Encyclopedia)");
    let def_pass = client.request(
        "textDocument/definition",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": pass_use_line, "character": pass_use_col + 12 }
        }),
    );
    assert_eq!(
        def_pass["result"]["range"]["start"]["line"].as_u64(),
        Some(pass_decl_line as u64),
        "passive(Encyclopedia) should jump to <<passive Encyclopedia>>: {def_pass}"
    );

    // Multi-facet hover on shared name `Physical` shows build overrides AND passive hook
    let (phys_line, phys_col) = find_line_and_col(&det_src, "build Physical");
    let hover_phys = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": phys_line, "character": phys_col + 7 }
        }),
    );
    let phys_md = hover_phys["result"]["contents"]["value"].as_str().unwrap();
    assert!(
        phys_md.contains("Build profile") && phys_md.contains("Passive voice"),
        "shared symbol Physical hover should surface both build and passive facets: {phys_md}"
    );

    // Hover on `TorqueDorkArc` shows stages; hover on `Autopsy` shows `mod` & `reopen_on`
    let (td_line, td_col) = find_line_and_col(&det_src, "chain TorqueDorkArc:");
    let hover_td = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": td_line, "character": td_col + 8 }
        }),
    );
    let td_md = hover_td["result"]["contents"]["value"].as_str().unwrap();
    assert!(
        td_md.contains("antipassive(Encyclopedia) -> passive(Encyclopedia)"),
        "chain hover: {td_md}"
    );

    let (aut_line, aut_col) = find_line_and_col(&det_src, "white_check Autopsy");
    let hover_aut = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": aut_line, "character": aut_col + 13 }
        }),
    );
    let aut_md = hover_aut["result"]["contents"]["value"].as_str().unwrap();
    assert!(
        aut_md.contains("white_check Autopsy")
            && aut_md.contains("Magnifying glass")
            && aut_md.contains("rest_count"),
        "inline check hover should show mod and reopen_on details: {aut_md}"
    );

    // Hover on `<<mod` directive keyword returns directive docs
    let (mod_line, mod_col) = find_line_and_col(&det_src, "<<mod +1/3");
    let hover_mod = client.request(
        "textDocument/hover",
        json!({
            "textDocument": { "uri": det_uri },
            "position": { "line": mod_line, "character": mod_col + 3 }
        }),
    );
    let mod_md = hover_mod["result"]["contents"]["value"].as_str().unwrap();
    assert!(mod_md.contains("<<mod"), "directive hover for mod: {mod_md}");

    // --- 3. Context-aware completions (top-level + in-dialogue partial edit with parse error) ---
    let comp_top = client.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": blood_uri },
            "position": { "line": phase_decl_line, "character": 2 }
        }),
    );
    let top_labels: Vec<&str> = comp_top["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|i| i["label"].as_str())
        .collect();
    assert!(
        top_labels.contains(&"phase"),
        "top-level completion for 'ph' must suggest 'phase': {top_labels:?}"
    );

    // Partial incomplete directive inside a dialogue body (syntax error!) still completes `antipassive`
    let partial_uri = "file:///workspace/partial.jaq";
    let partial_src = "region Hub;\nstate { loc: region = Hub; }\ntitle: Talk\nlocation: Hub\n---\n<<ant\n===\n";
    client.notify(
        "textDocument/didOpen",
        json!({
            "textDocument": {
                "uri": partial_uri,
                "languageId": "jaquay",
                "version": 1,
                "text": partial_src,
            }
        }),
    );
    let _ = client.recv(); // consume parse-error diagnostic
    let comp_dlg = client.request(
        "textDocument/completion",
        json!({
            "textDocument": { "uri": partial_uri },
            "position": { "line": 5, "character": 5 }
        }),
    );
    let dlg_labels: Vec<&str> = comp_dlg["result"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|i| i["label"].as_str())
        .collect();
    assert!(
        dlg_labels.contains(&"antipassive"),
        "in-dialogue `<<ant` completion must suggest `antipassive`: {dlg_labels:?}"
    );

    assert_eq!(client.shutdown_and_exit(), 0);
}
