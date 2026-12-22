// End-to-end integration tests for `jaquay graph <file.jaq>`.

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

const DUNGEON: &str = "examples/mini_jaquays/dungeon.jaq";
const DUNGEON_BUG: &str = "examples/mini_jaquays/dungeon_softlock_bug.jaq";
const TOWER_BUG: &str = "examples/clockwork_tower/tower_softlock_bug.jaq";

static TMP_COUNTER: AtomicUsize = AtomicUsize::new(0);

fn repo_path(rel: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..").join(rel)
}

fn temp_file(name: &str) -> PathBuf {
    let n = TMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("jaquay-graph-{}-{n}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    dir.join(name)
}

fn run_jaquay(args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_jaquay"))
        .args(args)
        .output()
        .expect("run jaquay")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).into_owned()
}

#[test]
fn graph_mermaid_is_deterministic_and_complete_for_dungeon() {
    let dungeon = repo_path(DUNGEON);
    let out1 = run_jaquay(&["graph", dungeon.to_str().unwrap(), "--format", "mermaid"]);
    let out2 = run_jaquay(&["graph", dungeon.to_str().unwrap(), "--format", "mermaid"]);

    assert!(out1.status.success(), "stderr: {}", stderr(&out1));
    assert!(out2.status.success(), "stderr: {}", stderr(&out2));
    assert_eq!(out1.stdout, out2.stdout, "Mermaid export must be byte-deterministic");

    let m = stdout(&out1);
    assert!(m.starts_with("flowchart TD\n"), "{m}");
    assert!(m.contains("subgraph NavMap[\"NavMap Topology\"]"), "{m}");
    assert!(m.contains("subgraph Dialogue[\"Dialogue Nodes\"]"), "{m}");
    assert!(m.contains("subgraph Actions[\"World & Host Actions\"]"), "{m}");
    for expected in [
        "Entry (start)",
        "Shrine",
        "Courtyard",
        "Vault",
        "ShrineSage",
        "VaultKeeper",
        "PullLever",
        "host FightGuard",
        "host SolveRunePuzzle",
    ] {
        assert!(m.contains(expected), "missing '{expected}' in mermaid:\n{m}");
    }
    assert!(
        !m.contains("[UNREACHABLE]"),
        "clean dungeon should have zero unreachable content:\n{m}"
    );
}

#[test]
fn graph_dot_and_html_highlight_counterexample_deterministically() {
    let bug = repo_path(DUNGEON_BUG);

    let dot1 = run_jaquay(&[
        "graph",
        bug.to_str().unwrap(),
        "--format",
        "dot",
        "--highlight-failure",
        "AlwaysWinnable",
    ]);
    let dot2 = run_jaquay(&[
        "graph",
        bug.to_str().unwrap(),
        "--format",
        "dot",
        "--highlight-failure",
        "AlwaysWinnable",
    ]);
    assert!(dot1.status.success(), "stderr: {}", stderr(&dot1));
    assert_eq!(dot1.stdout, dot2.stdout, "DOT export must be byte-deterministic");
    let dot_s = stdout(&dot1);
    assert!(dot_s.starts_with("digraph jaquay {\n"), "{dot_s}");
    assert!(dot_s.contains("subgraph cluster_navmap"), "{dot_s}");
    assert!(dot_s.contains("subgraph cluster_dialogue"), "{dot_s}");
    assert!(dot_s.contains("subgraph cluster_counterexample"), "{dot_s}");
    assert!(dot_s.contains("AlwaysWinnable"), "{dot_s}");
    assert!(dot_s.contains("Move(Entry->Shrine)"), "{dot_s}");

    let html_path = temp_file("dungeon_bug.html");
    let html_out = run_jaquay(&[
        "graph",
        bug.to_str().unwrap(),
        "--format",
        "html",
        "--highlight-failure",
        "AlwaysWinnable",
        "--out",
        html_path.to_str().unwrap(),
    ]);
    assert!(
        html_out.status.success(),
        "html export failed:\n{}\n{}",
        stdout(&html_out),
        stderr(&html_out)
    );
    let html = std::fs::read_to_string(&html_path).expect("read written html");
    assert!(html.starts_with("<!doctype html>\n"), "missing doctype");
    assert!(
        html.contains("<meta name=\"color-scheme\" content=\"light dark\">"),
        "missing color-scheme meta"
    );
    assert!(html.contains("role=\"tablist\""), "missing accessible tablist");
    assert!(html.contains("Counterexample Scrubber"), "missing scrubber");
    assert!(html.contains("AlwaysWinnable"), "missing highlighted property");

    // Extract and parse embedded JSON payload to verify safe escaping and exact trace contents
    let start_tag = "<script id=\"jaquay-graph-data\" type=\"application/json\">";
    let start = html.find(start_tag).expect("embedded json script tag") + start_tag.len();
    let end = html[start..].find("</script>").expect("closing script tag") + start;
    let payload: serde_json::Value =
        serde_json::from_str(&html[start..end]).expect("embedded graph JSON parses cleanly");
    let cx = &payload["counterexamples"][0];
    assert_eq!(cx["name"], "AlwaysWinnable");
    assert_eq!(cx["trace_replayed"], true);
    let trace_actions: Vec<&str> = cx["trace"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|s| s["action"].as_str())
        .collect();
    assert!(
        trace_actions.contains(&"Move(Entry->Shrine)"),
        "expected Move(Entry->Shrine) in trace: {trace_actions:?}"
    );

    // Zero external resources / CDNs invariant
    assert!(!html.contains("http://"), "HTML must have zero external http URLs");
    assert!(!html.contains("https://"), "HTML must have zero external https URLs");
    assert!(!html.contains("<script src="), "HTML must not load external scripts");
    assert!(!html.contains("<link rel="), "HTML must not load external stylesheets");

    // Verify HTML byte-determinism against stdout output
    let html_stdout = run_jaquay(&[
        "graph",
        bug.to_str().unwrap(),
        "--format",
        "html",
        "--highlight-failure",
        "AlwaysWinnable",
    ]);
    assert!(html_stdout.status.success());
    assert_eq!(html, stdout(&html_stdout), "HTML export must be byte-deterministic");
}

#[test]
fn graph_fails_closed_on_unknown_passing_or_bounded_highlight() {
    let dungeon = repo_path(DUNGEON);

    // 1. Unknown property -> exit code 2
    let unknown = run_jaquay(&[
        "graph",
        dungeon.to_str().unwrap(),
        "--highlight-failure",
        "DoesNotExist",
    ]);
    assert_eq!(unknown.status.code(), Some(2));
    assert!(stderr(&unknown).contains("not found"), "{}", stderr(&unknown));

    // 2. Passing property -> exit code 1 (refuses to fabricate counterexample)
    let passing = run_jaquay(&[
        "graph",
        dungeon.to_str().unwrap(),
        "--highlight-failure",
        "AlwaysWinnable",
    ]);
    assert_eq!(passing.status.code(), Some(1));
    assert!(stderr(&passing).contains("PASSED"), "{}", stderr(&passing));

    // 3. Bounded/Unknown property -> exit code 1 (fail-closed)
    let bounded = run_jaquay(&[
        "graph",
        dungeon.to_str().unwrap(),
        "--max-states",
        "2",
        "--highlight-failure",
        "AlwaysWinnable",
    ]);
    assert_eq!(bounded.status.code(), Some(1));
    assert!(
        stderr(&bounded).contains("BOUNDED/UNKNOWN"),
        "{}",
        stderr(&bounded)
    );
}

#[test]
fn graph_escapes_hostile_html_and_flags_unreachable_and_bounded_states() {
    let jaq_path = temp_file("hostile.jaq");
    std::fs::write(
        &jaq_path,
        r#"
region Hub, Locked;
state {
    loc: region = Hub;
    x: int[0..5] = 0;
}
navmap {
    edge Hub -> Locked when false;
}
action Inc() {
    requires x < 5;
    modifies x;
    x += 1;
}
title: HubNpc
location: Hub
---
Npc: Hello <script>alert(1)</script>
-> Pick </script><img src=x onerror=alert(1)>
    Npc: Done.
===
title: DeadRoom
location: Locked
---
Ghost: Never reached.
===
invariant AlwaysValid: x >= 0;
"#,
    )
    .unwrap();

    // Full exploration: DeadRoom must be flagged unreachable, hostile HTML escaped.
    let html_full = run_jaquay(&["graph", jaq_path.to_str().unwrap(), "--format", "html"]);
    assert!(html_full.status.success(), "stderr: {}", stderr(&html_full));
    let s = stdout(&html_full);
    assert!(s.contains("UNREACHABLE"), "DeadRoom should be flagged unreachable");
    assert!(
        !s.contains("</script><img"),
        "hostile script breakout must be escaped in HTML output"
    );
    assert!(
        !s.contains("<img src=x"),
        "raw hostile HTML tag must never appear unescaped"
    );

    // Truncated exploration (--max-states 2): must clearly banner BOUNDED / UNKNOWN.
    let html_trunc = run_jaquay(&[
        "graph",
        jaq_path.to_str().unwrap(),
        "--format",
        "html",
        "--max-states",
        "2",
    ]);
    assert!(html_trunc.status.success(), "stderr: {}", stderr(&html_trunc));
    let st = stdout(&html_trunc);
    assert!(
        st.contains("BOUNDED / UNKNOWN"),
        "truncated HTML graph must visibly flag bounded/unknown status"
    );
}

#[test]
fn graph_mermaid_handles_tower_softlock_and_temporal_lasso_cycle() {
    let bug = repo_path(TOWER_BUG);
    let out = run_jaquay(&[
        "graph",
        bug.to_str().unwrap(),
        "--format",
        "mermaid",
        "--highlight-failure",
        "AlwaysReturnToAtrium",
    ]);
    assert!(
        out.status.success(),
        "tower bug mermaid failed:\n{}\n{}",
        stdout(&out),
        stderr(&out)
    );
    let m = stdout(&out);
    assert!(m.contains("Counterexample: AlwaysReturnToAtrium"), "{m}");
    assert!(m.contains("cx_0"), "{m}");

    // Temporal lasso-cycle counterexample renders cycle nodes and repeat back-edge
    let lasso_jaq = temp_file("lasso.jaq");
    std::fs::write(
        &lasso_jaq,
        r#"
region A, B;
state {
    loc: region = A;
    done: bool = false;
}
navmap {
    edge A <-> B when true;
}
temporal MustFinish: at(A) ~> done;
"#,
    )
    .unwrap();
    let lasso_mermaid = run_jaquay(&[
        "graph",
        lasso_jaq.to_str().unwrap(),
        "--format",
        "mermaid",
        "--highlight-failure",
        "MustFinish",
    ]);
    assert!(
        lasso_mermaid.status.success(),
        "lasso mermaid failed:\n{}\n{}",
        stdout(&lasso_mermaid),
        stderr(&lasso_mermaid)
    );
    let lm = stdout(&lasso_mermaid);
    assert!(lm.contains("cxc_0"), "expected lasso cycle node in mermaid:\n{lm}");
    assert!(lm.contains("repeats"), "expected lasso cycle back-edge in mermaid:\n{lm}");

    let lasso_dot = run_jaquay(&[
        "graph",
        lasso_jaq.to_str().unwrap(),
        "--format",
        "dot",
        "--highlight-failure",
        "MustFinish",
    ]);
    assert!(lasso_dot.status.success(), "stderr: {}", stderr(&lasso_dot));
    assert!(stdout(&lasso_dot).contains("cxc_0"), "expected lasso cycle node in DOT");
}

#[test]
fn graph_html_narrative_profiler_heatmap_sankey_matrix_snippets_and_js_syntax() {
    let parl = repo_path("examples/showcase/glass_parliament.jaq");
    let p = parl.to_str().unwrap();

    let out1 = run_jaquay(&[
        "graph",
        p,
        "--format",
        "html",
        "--vars",
        "faction,evidence,betrayed",
        "--policy",
        "uniform",
    ]);
    let out2 = run_jaquay(&[
        "graph",
        p,
        "--format",
        "html",
        "--vars",
        "faction,evidence,betrayed",
        "--policy",
        "uniform",
    ]);
    assert!(out1.status.success(), "stderr: {}", stderr(&out1));
    assert_eq!(out1.stdout, out2.stdout, "HTML profiler must be byte-deterministic");

    let html = stdout(&out1);
    // V1: zero external network / CDN dependencies
    assert!(!html.contains("http://"), "HTML must have zero http:// URLs");
    assert!(!html.contains("https://"), "HTML must have zero https:// URLs");
    assert!(!html.contains("<script src="), "HTML must not load external scripts");
    assert!(!html.contains("<link rel="), "HTML must not load external stylesheets");

    // V2 & V5: modern native <dialog>, command="--copy", zero innerHTML
    assert!(html.contains("<dialog id=\"matrix-cell-dialog\" closedby=\"any\""));
    assert!(html.contains("command=\"--copy\""));
    assert!(html.contains("role=\"status\""));
    assert!(html.contains("Flow (Sankey)"));
    assert!(html.contains("Matrix Grid"));
    assert!(html.contains("Tags &amp; Blindspots"));
    assert!(!html.contains("innerHTML"), "inline JS must never use innerHTML (XSS invariant V2)");

    // Extract & parse embedded JSON payload
    let data_tag = "<script id=\"jaquay-graph-data\" type=\"application/json\">";
    let d_start = html.find(data_tag).expect("embedded json tag") + data_tag.len();
    let d_end = html[d_start..].find("</script>").expect("closing json tag") + d_start;
    let payload: serde_json::Value =
        serde_json::from_str(&html[d_start..d_end]).expect("embedded JSON parses cleanly");

    assert_eq!(payload["truncated"], false);
    let profile = &payload["profile"];
    assert_eq!(profile["policy"], "uniform");

    // Heatmap regions fidelity
    let regions = profile["regions"].as_array().expect("regions array");
    assert_eq!(regions.len(), 4);
    let rotunda = regions
        .iter()
        .find(|r| r["region"] == "Rotunda")
        .expect("Rotunda region");
    assert!(
        (rotunda["visit_mass"].as_f64().unwrap() - 1.0).abs() < 1e-6,
        "starting region Rotunda must have exact visit_mass 1.0"
    );

    // Sankey flow fidelity
    let sankey = &profile["sankey"];
    assert_eq!(sankey["mode"], "choice_reaction");
    assert!(!sankey["nodes"].as_array().unwrap().is_empty());
    assert!(!sankey["links"].as_array().unwrap().is_empty());

    // 3D Matrix Grid fidelity + V4 parse-valid ambient snippet oracle
    let mx = &profile["matrix"];
    assert_eq!(mx["vars"], serde_json::json!(["faction", "evidence", "betrayed"]));
    assert_eq!(mx["cartesian_total"], 18);
    assert_eq!(mx["cartesian_capped"], false);
    assert!(mx["reachable_count"].as_u64().unwrap() > 0);
    assert!(mx["specialized_count"].as_u64().unwrap() > 0);

    let cells = mx["cells"].as_array().expect("matrix cells");
    assert_eq!(cells.len(), 18);
    let header_src = r#"
region Rotunda, ArchiveVault, EnvoySuite, ParliamentFloor;
enum Faction { Undecided, Artificers, Navigators }
enum Evidence { Missing, Ledger, Forged }
state {
    location: region = Rotunda;
    faction: Faction = Undecided;
    evidence: Evidence = Missing;
    betrayed: bool = false;
}
"#;
    let mut verified_reachable = 0usize;
    for cell in cells {
        if cell["reachable"] == true {
            verified_reachable += 1;
            assert_eq!(cell["trace_replayed"], true, "every reachable matrix cell trace must replay");
            assert!(!cell["witness_trace"].as_array().unwrap().is_empty());
            let match_snip = cell["match_snippet"].as_str().unwrap();
            assert!(match_snip.starts_with("<<case ("), "{match_snip}");

            // V4: Parse every generated ambient snippet directly via jaquay-lang!
            let amb_snip = cell["ambient_snippet"].as_str().unwrap();
            let full_src = format!("{header_src}\n{amb_snip}");
            let ast = jaquay_lang::parse_program(&full_src)
                .unwrap_or_else(|e| panic!("ambient snippet failed to parse: {e}\n{amb_snip}"));
            jaquay_ir::compile_program(&ast)
                .unwrap_or_else(|e| panic!("ambient snippet failed to compile: {e}\n{amb_snip}"));
        }
    }
    assert_eq!(verified_reachable as u64, mx["reachable_count"].as_u64().unwrap());

    // Extract inline JS and syntax-check with `node --check` if node is available
    let js_tag = "\n<script>\n";
    let j_start = html[d_end..].find(js_tag).expect("inline js tag") + d_end + js_tag.len();
    let j_end = html[j_start..].find("\n</script>").expect("closing js tag") + j_start;
    let js_src = &html[j_start..j_end];
    let js_file = temp_file("profiler_check.js");
    std::fs::write(&js_file, js_src).unwrap();
    if let Ok(node_out) = Command::new("node")
        .args(["--check", js_file.to_str().unwrap()])
        .output()
    {
        assert!(
            node_out.status.success(),
            "inline JS syntax check failed:\n{}",
            stderr(&node_out)
        );
    }
}

#[test]
fn graph_html_profiler_wildcard_unobserved_tags_and_bad_vars() {
    let jaq_path = temp_file("profiler_wildcards_tags.jaq");
    std::fs::write(
        &jaq_path,
        r#"
region Hall, Vault;
enum Patron { None, Guild, Crown }
enum Flavor { Sweet, Bitter }

state {
    loc: region = Hall;
    patron: Patron = None;
    flavor: Flavor = Sweet;
}

tag GuildChosen = patron == Guild;
tag ImpossibleCombo = patron == Guild && patron == Crown;

navmap {
    edge Hall -> Vault when true;
}

action PickGuild() {
    requires loc == Hall && patron == None;
    modifies patron;
    patron = Guild;
}
action PickCrown() {
    requires loc == Hall && patron == None;
    modifies patron;
    patron = Crown;
}
action ChangeFlavor() {
    requires flavor == Sweet;
    modifies flavor;
    flavor = Bitter;
}

title: VaultKeeper
location: Vault
---
<<match (patron)>>
    <<case (Guild)>>
        Keeper: Welcome, Guild emissary.
    <<default>>
        Keeper: Generic fallback.
<<endmatch>>
===
"#,
    )
    .unwrap();

    // 1. Slice (patron, flavor): Guild cells should be Specialized, None/Crown should be Wildcard
    let out = run_jaquay(&[
        "graph",
        jaq_path.to_str().unwrap(),
        "--format",
        "html",
        "--vars",
        "patron,flavor",
    ]);
    assert!(out.status.success(), "stderr: {}", stderr(&out));
    let html = stdout(&out);
    let data_tag = "<script id=\"jaquay-graph-data\" type=\"application/json\">";
    let d_start = html.find(data_tag).unwrap() + data_tag.len();
    let d_end = html[d_start..].find("</script>").unwrap() + d_start;
    let payload: serde_json::Value = serde_json::from_str(&html[d_start..d_end]).unwrap();
    let profile = &payload["profile"];

    assert!(profile["matrix"]["specialized_count"].as_u64().unwrap() >= 1);
    assert!(profile["matrix"]["wildcard_count"].as_u64().unwrap() >= 1);

    // Wildcard table pressure > 0
    let wts = profile["wildcard_tables"].as_array().unwrap();
    assert_eq!(wts.len(), 1);
    assert!(wts[0]["wildcard_pressure_ratio"].as_f64().unwrap() > 0.0);

    // Tags: GuildChosen reachable, ImpossibleCombo dead
    let tags = profile["tags"].as_array().unwrap();
    assert_eq!(tags.len(), 2);
    let guild_tag = tags.iter().find(|t| t["name"] == "GuildChosen").unwrap();
    let dead_tag = tags.iter().find(|t| t["name"] == "ImpossibleCombo").unwrap();
    assert_eq!(guild_tag["dead"], false);
    assert_eq!(dead_tag["dead"], true);

    // 2. Slice ONLY `flavor` (unobserved by any reaction table) -> Unobserved cells
    let out_u = run_jaquay(&[
        "graph",
        jaq_path.to_str().unwrap(),
        "--format",
        "html",
        "--vars",
        "flavor",
    ]);
    assert!(out_u.status.success(), "stderr: {}", stderr(&out_u));
    let hu = stdout(&out_u);
    let u_start = hu.find(data_tag).unwrap() + data_tag.len();
    let u_end = hu[u_start..].find("</script>").unwrap() + u_start;
    let pu: serde_json::Value = serde_json::from_str(&hu[u_start..u_end]).unwrap();
    assert_eq!(pu["profile"]["matrix"]["unobserved_count"], 2);

    // 3. Unknown --vars fails closed with exit code 2
    let bad = run_jaquay(&[
        "graph",
        jaq_path.to_str().unwrap(),
        "--format",
        "html",
        "--vars",
        "does_not_exist",
    ]);
    assert_eq!(bad.status.code(), Some(2));
}
