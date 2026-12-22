use jaquay_checker::{
    CheckOptions, TopologyLintSeverity, Verdict, lint_navmap_topology, lint_zone_diversity,
};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("program parses");
    compile_program(&ast).expect("program compiles")
}

#[test]
fn linear_corridor_low_value_shortcut_dead_spatial_flag_and_truncation_fail_closed() {
    // 1. Pure 5-room flat corridor with a dead spatial flag on a progression gate.
    let corridor_src = r#"
region Start, Hall1, Hall2, Hall3, Boss;
state {
    loc: region = Start;
    rusty_valve: bool = false;
    won: bool = false;
}
navmap {
    edge Start <-> Hall1 when true;
    edge Hall1 <-> Hall2 when true;
    edge Hall2 <-> Hall3 when rusty_valve;
    edge Hall3 <-> Boss when true;
}
action Win() {
    requires at(Boss) && !won;
    modifies won;
    won = true;
}
reachable ReachBoss: at(Boss);
"#;
    let prog_corr = compile(corridor_src);
    let rep = lint_navmap_topology(&prog_corr, CheckOptions::default(), None).expect("lint ok");
    assert_eq!(rep.cycle_rank, 0);
    assert_eq!(rep.cyclomatic_complexity, 1);
    assert!(!rep.overall_pass);
    assert!(rep.findings.iter().any(|f| f.code == "LinearCorridor"));
    assert!(rep.findings.iter().any(|f| f.code == "SingleEntryBottleneck"));
    assert!(
        rep.findings
            .iter()
            .any(|f| f.code == "DeadSpatialFlag" && f.subject == "rusty_valve" && f.verdict == Verdict::Fail)
    );
    // Progression gate `Hall2 <-> Hall3` has NO alternate path -> NOT flagged as LowValueShortcut!
    assert!(!rep.findings.iter().any(|f| f.code == "LowValueShortcut"));
    assert_eq!(rep.shortcuts.len(), 1);
    assert_eq!(rep.shortcuts[0].classification, "progression_gate");
    assert!(!rep.shortcuts[0].low_value);
    assert_eq!(rep.entry_vectors.len(), 1);
    assert_eq!(rep.entry_vectors[0].min_edge_cut, 1);
    assert_eq!(rep.entry_vectors[0].min_vertex_cut, 1);
    assert_eq!(rep.entry_vectors[0].simple_path_count, 1);

    // 2. Truncated exploration MUST degrade dead spatial flag to `BoundedUnknown` (fail-closed!).
    let trunc = lint_navmap_topology(
        &prog_corr,
        CheckOptions {
            max_states: 1,
            use_por: false,
            use_symmetry: false,
        },
        None,
    )
    .expect("trunc lint ok");
    assert!(trunc.truncated);
    assert!(!trunc.overall_pass);
    assert!(
        trunc
            .spatial_var_deltas
            .iter()
            .any(|sv| sv.var_name == "rusty_valve" && sv.verdict == Verdict::BoundedUnknown)
    );

    // 3. Low-value shortcut saving only 1 hop (`A <-> C` bypasses only `B`).
    let low_val_src = r#"
region A, B, C, D;
state {
    loc: region = A;
    latch: bool = false;
}
navmap {
    edge A <-> B when true;
    edge B <-> C when true;
    edge C <-> D when true;
    edge A <-> C when latch;
}
action FlipLatch() {
    requires at(C) && !latch;
    modifies latch;
    latch = true;
}
"#;
    let prog_low = compile(low_val_src);
    let rep_low = lint_navmap_topology(&prog_low, CheckOptions::default(), None).expect("lint ok");
    assert!(!rep_low.overall_pass);
    let sc = rep_low
        .shortcuts
        .iter()
        .find(|s| s.from == "A" && s.to == "C")
        .expect("shortcut present");
    assert_eq!(sc.hops_without_shortcut, Some(2));
    assert_eq!(sc.hops_saved, Some(1));
    assert!(sc.low_value);
    assert_eq!(sc.classification, "low_value_shortcut");
    assert!(rep_low.findings.iter().any(|f| f.code == "LowValueShortcut"));
}

#[test]
fn multi_loop_vertical_dungeon_passes_strict_with_menger_cut_and_macro_inversion() {
    // Multi-loop vertical stronghold dungeon:
    // - Two vertex-disjoint entry vectors from `Anchor` to `Sanctum`:
    //   Upper: Anchor -> Gatehouse -> Ramparts -> Belfry -> Sanctum
    //   Lower: Anchor -> Sewer -> Cistern -> Sanctum
    // - Deep loopback shortcut: `Belfry <-> Anchor when bell_rung` (detour = 3 hops, saves 2 hops!)
    // - Macro-state water-drain switch: `water_drained` simultaneously opens `Cistern <-> Crypt`
    //   and closes `Anchor <-> Ferry` (real spatial inversion!).
    let dungeon_src = r#"
region Anchor, Gatehouse, Ramparts, Belfry, Sewer, Cistern, Sanctum, Crypt, Ferry;
state {
    loc: region = Anchor;
    bell_rung: bool = false;
    water_drained: bool = false;
    won: bool = false;
}
navmap {
    edge Anchor <-> Gatehouse when true;
    edge Gatehouse <-> Ramparts when true;
    edge Ramparts <-> Belfry when true;
    edge Belfry <-> Sanctum when true;
    edge Anchor <-> Sewer when true;
    edge Sewer <-> Cistern when true;
    edge Cistern <-> Sanctum when true;
    edge Belfry <-> Anchor when bell_rung;
    edge Cistern <-> Crypt when water_drained;
    edge Anchor <-> Ferry when !water_drained;
}
action RingBell() {
    requires at(Belfry) && !bell_rung;
    modifies bell_rung;
    bell_rung = true;
}
action DrainWater() {
    requires at(Cistern) && !water_drained;
    modifies water_drained;
    water_drained = true;
}
action ClaimCrown() {
    requires at(Sanctum) && !won;
    modifies won;
    won = true;
}
no_softlock CanWin: AG(EF(won && at(Sanctum)));
"#;
    let prog = compile(dungeon_src);
    let rep = lint_navmap_topology(&prog, CheckOptions::default(), None).expect("lint ok");
    assert!(rep.overall_pass, "expected pass, findings: {:?}", rep.findings);
    assert!(rep.strict_pass, "expected strict pass, findings: {:?}", rep.findings);
    assert_eq!(rep.cycle_rank, 2);
    assert_eq!(rep.cyclomatic_complexity, 3);
    assert!(rep.anchor_loopbacks >= 2);

    // Shortcut Belfry <-> Anchor saves >= 2 hops!
    let sc = rep
        .shortcuts
        .iter()
        .find(|s| (s.from == "Anchor" && s.to == "Belfry") || (s.from == "Belfry" && s.to == "Anchor"))
        .expect("loopback shortcut");
    assert_eq!(sc.hops_without_shortcut, Some(3));
    assert_eq!(sc.hops_saved, Some(2));
    assert!(!sc.low_value);
    assert_eq!(sc.classification, "loopback_shortcut");

    // Exact Menger connectivity Anchor -> Sanctum: 2 vertex-disjoint paths (Upper & Lower)
    // and >= 2 edge-disjoint paths!
    let ev = rep
        .entry_vectors
        .iter()
        .find(|e| e.entrance == "Anchor" && e.goal == "Sanctum")
        .expect("Anchor -> Sanctum entry vector");
    assert_eq!(ev.min_vertex_cut, 2);
    assert_eq!(ev.min_edge_cut, 2); // Sanctum has in-degree 2 (Belfry->Sanctum, Cistern->Sanctum)
    assert!(ev.min_vertex_cut <= ev.min_edge_cut);
    assert!(ev.simple_path_count >= 3);

    // Macro-state water-drain switch opens Cistern<->Crypt AND closes Anchor<->Ferry!
    let wd = rep
        .spatial_var_deltas
        .iter()
        .find(|d| d.var_name == "water_drained")
        .expect("water_drained delta");
    assert_eq!(wd.verdict, Verdict::Pass);
    assert_eq!(wd.edges_opened, 2); // Cistern->Crypt & Crypt->Cistern
    assert_eq!(wd.edges_closed, 2); // Anchor->Ferry & Ferry->Anchor
    assert_eq!(wd.edges_inverted, 4);
}

#[test]
fn cross_zone_isomorphism_is_label_invariant_and_distinguishes_distinct_dungeons() {
    // Zone A and Zone B have completely different region/variable names,
    // but identical labeled navmap topology (including 1 gated shortcut and 1 one-way chute).
    let zone_a = compile(
        r#"
region Courtyard, Tower, Catacomb, Spire, Vault;
state {
    loc: region = Courtyard;
    gate_open: bool = false;
}
navmap {
    edge Courtyard <-> Tower when true;
    edge Tower <-> Spire when true;
    edge Spire -> Catacomb when true;
    edge Catacomb <-> Courtyard when true;
    edge Spire <-> Vault when gate_open;
}
"#,
    );
    let zone_b_renamed = compile(
        r#"
region Alpha, Beta, Gamma, Delta, Omega;
state {
    loc: region = Delta;
    lever: bool = false;
}
navmap {
    edge Delta <-> Alpha when true;
    edge Alpha <-> Gamma when true;
    edge Gamma -> Beta when true;
    edge Beta <-> Delta when true;
    edge Gamma <-> Omega when lever;
}
"#,
    );
    // Zone C flips the one-way chute into a bidirectional edge -> NOT labeled-isomorphic!
    let zone_c_bidir = compile(
        r#"
region Alpha, Beta, Gamma, Delta, Omega;
state {
    loc: region = Delta;
    lever: bool = false;
}
navmap {
    edge Delta <-> Alpha when true;
    edge Alpha <-> Gamma when true;
    edge Gamma <-> Beta when true;
    edge Beta <-> Delta when true;
    edge Gamma <-> Omega when lever;
}
"#,
    );
    // Zone D is a completely different 6-room twin-loop hub.
    let zone_d_distinct = compile(
        r#"
region Hub, North, East, South, West, Core;
state {
    loc: region = Hub;
}
navmap {
    edge Hub <-> North when true;
    edge North <-> East when true;
    edge East <-> Hub when true;
    edge Hub <-> South when true;
    edge South <-> West when true;
    edge West <-> Hub when true;
    edge East <-> Core when true;
    edge West <-> Core when true;
}
"#,
    );

    let rep = lint_zone_diversity(
        &[
            ("ZoneA", &zone_a),
            ("ZoneB_Clone", &zone_b_renamed),
            ("ZoneC_Bidir", &zone_c_bidir),
            ("ZoneD_TwinHub", &zone_d_distinct),
        ],
        0.90,
    );
    assert!(!rep.overall_pass, "isomorphic clone must fail diversity lint");

    let ab = rep
        .pairs
        .iter()
        .find(|p| p.zone_a == "ZoneA" && p.zone_b == "ZoneB_Clone")
        .unwrap();
    assert!(ab.isomorphic, "renamed clone must be exact isomorphism");
    assert!((ab.similarity - 1.0).abs() < 1e-12);
    assert_eq!(ab.severity, Some(TopologyLintSeverity::Error));

    let ac = rep
        .pairs
        .iter()
        .find(|p| p.zone_a == "ZoneA" && p.zone_b == "ZoneC_Bidir")
        .unwrap();
    assert!(!ac.isomorphic, "one-way vs bidir edge must break isomorphism");

    let ad = rep
        .pairs
        .iter()
        .find(|p| p.zone_a == "ZoneA" && p.zone_b == "ZoneD_TwinHub")
        .unwrap();
    assert!(!ad.isomorphic);
    assert!(ad.similarity < 0.85, "distinct topology similarity should be low, got {}", ad.similarity);
    assert_eq!(ad.severity, None);

    // Diversity passes cleanly when comparing only distinct dungeons!
    let rep_ok = lint_zone_diversity(&[("ZoneA", &zone_a), ("ZoneD_TwinHub", &zone_d_distinct)], 0.90);
    assert!(rep_ok.overall_pass);
    assert!(rep_ok.strict_pass);
}
