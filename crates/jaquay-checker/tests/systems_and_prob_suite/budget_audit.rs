use jaquay_checker::{BudgetConfig, ThresholdDirection, ThresholdStatus, audit_budget};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("program parses");
    compile_program(&ast).expect("program compiles")
}

/// Builds a counter model with `cap` total achievable points and a threshold `points >= 10`
/// (plus a missable early-chapter source).
fn build_accrual_model(cap: i64) -> String {
    format!(
        r#"
region Hub;
state {{
    loc: region = Hub;
    chapter: int[1..2] = 1;
    points: int[0..12] = 0;
    early_claimed: bool = false;
    late_steps: int[0..11] = 0;
    manifested: bool = false;
}}
action EarlyLie() {{
    requires chapter == 1 && !early_claimed;
    modifies early_claimed, points;
    early_claimed = true;
    points +|= 1;
}}
action AdvanceChapter() {{
    requires chapter == 1;
    modifies chapter;
    chapter = 2;
}}
action LaterLie() {{
    requires chapter == 2 && late_steps < {late_max};
    modifies late_steps, points;
    late_steps +|= 1;
    points +|= 1;
}}
action ManifestVaelor() {{
    requires points >= 10 && !manifested;
    modifies manifested;
    manifested = true;
}}
"#,
        late_max = (cap - 1).max(0)
    )
}

#[test]
fn unreachable_zero_slack_healthy_thresholds_and_missable_sources() {
    // 1. Only 9 achievable points for a 10-point threshold -> slack = -1, Unreachable!
    let rep9 = audit_budget(&compile(&build_accrual_model(9)), BudgetConfig::default(), None)
        .expect("audit 9 ok");
    assert!(!rep9.overall_pass);
    let c9 = rep9.counters.iter().find(|c| c.var_name == "points").unwrap();
    assert_eq!(c9.min_reachable, 0);
    assert_eq!(c9.max_reachable, 9);
    assert!(
        c9.missable_sources.iter().any(|s| s == "action:EarlyLie"),
        "EarlyLie should be missable once chapter advances: {:?}",
        c9.missable_sources
    );
    let t9 = c9
        .thresholds
        .iter()
        .find(|t| t.direction == ThresholdDirection::AtLeast && t.threshold == 10)
        .unwrap();
    assert_eq!(t9.slack, -1);
    assert!(!t9.reachable);
    assert_eq!(t9.status, ThresholdStatus::Unreachable);

    // 2. Exactly 10 achievable points -> slack = 0, ZeroSlack (overall_pass=true, strict_pass=false)!
    let rep10 = audit_budget(&compile(&build_accrual_model(10)), BudgetConfig::default(), None)
        .expect("audit 10 ok");
    assert!(rep10.overall_pass);
    assert!(!rep10.strict_pass);
    let c10 = rep10.counters.iter().find(|c| c.var_name == "points").unwrap();
    assert_eq!(c10.max_reachable, 10);
    let t10 = c10
        .thresholds
        .iter()
        .find(|t| t.direction == ThresholdDirection::AtLeast && t.threshold == 10)
        .unwrap();
    assert_eq!(t10.slack, 0);
    assert!(t10.reachable);
    assert_eq!(t10.status, ThresholdStatus::ZeroSlack);
    assert!(t10.trace_replayed);
    assert!(t10.policy_mass.unwrap().mid() > 0.0);

    // 3. 11 achievable points -> slack = +1, Healthy (strict_pass=true)!
    let rep11 = audit_budget(&compile(&build_accrual_model(11)), BudgetConfig::default(), None)
        .expect("audit 11 ok");
    assert!(rep11.overall_pass);
    assert!(rep11.strict_pass);
    let c11 = rep11.counters.iter().find(|c| c.var_name == "points").unwrap();
    let t11 = c11
        .thresholds
        .iter()
        .find(|t| t.direction == ThresholdDirection::AtLeast && t.threshold == 10)
        .unwrap();
    assert_eq!(t11.slack, 1);
    assert_eq!(t11.status, ThresholdStatus::Healthy);
    assert!(t11.trace_replayed);
}

#[test]
fn spread_starvation_trap_and_fatal_decay_reset_detection() {
    // 1. Civic Election Week spread-starvation:
    // 4 declaration turns total; either party needs >= 3. Spreading 2+2 starves BOTH!
    let spread_src = r#"
region Plaza;
state {
    loc: region = Plaza;
    turns_left: int[0..4] = 4;
    party_a: int[0..4] = 0;
    party_b: int[0..4] = 0;
    won_feat: bool = false;
}
action DeclareA() {
    requires turns_left > 0;
    modifies turns_left, party_a;
    turns_left -|= 1;
    party_a +|= 1;
}
action DeclareB() {
    requires turns_left > 0;
    modifies turns_left, party_b;
    turns_left -|= 1;
    party_b +|= 1;
}
action ClaimFeat() {
    requires !won_feat && (party_a >= 3 || party_b >= 3);
    modifies won_feat;
    won_feat = true;
}
"#;
    let rep_spread =
        audit_budget(&compile(spread_src), BudgetConfig::default(), None).expect("spread ok");
    assert!(rep_spread.overall_pass);
    assert!(!rep_spread.strict_pass);
    assert_eq!(rep_spread.spread_starvation.len(), 1);
    let trap = &rep_spread.spread_starvation[0];
    assert!(trap.trace_replayed);
    assert!(trap.trap_state_summary.contains("party_a=2"));
    assert!(trap.trap_state_summary.contains("party_b=2"));

    // 2. Companion morale reset bug:
    // Only 3 one-shot morale boosts exist, target needs morale >= 3; an 8-hour rest resets morale=0,
    // permanently locking out the Runeblade upgrade!
    let reset_src = r#"
region Camp;
state {
    loc: region = Camp;
    morale: int[0..3] = 0;
    boost1: bool = false;
    boost2: bool = false;
    boost3: bool = false;
    upgraded: bool = false;
}
action Boost1() { requires !boost1; modifies boost1, morale; boost1 = true; morale +|= 1; }
action Boost2() { requires !boost2; modifies boost2, morale; boost2 = true; morale +|= 1; }
action Boost3() { requires !boost3; modifies boost3, morale; boost3 = true; morale +|= 1; }
action Rest8Hours() {
    requires morale > 0;
    modifies morale;
    morale = 0;
}
action UpgradeRuneblade() {
    requires morale >= 3 && !upgraded;
    modifies upgraded;
    upgraded = true;
}
"#;
    let rep_reset =
        audit_budget(&compile(reset_src), BudgetConfig::default(), None).expect("reset ok");
    assert!(!rep_reset.overall_pass, "fatal morale reset must fail overall_pass");
    assert!(
        rep_reset
            .decay_resets
            .iter()
            .any(|d| d.var_name == "morale" && d.fatal && d.trace_replayed),
        "expected fatal decay/reset finding on morale, got: {:?}",
        rep_reset.decay_resets
    );
}

#[test]
fn two_dimensional_alignment_plane_quadrants_and_truncation_fail_closed() {
    // 2D alignment plane: `law_chaos` and `good_evil` in `-4..4` with thresholds <= -2 / >= 2
    // -> exact 3x3 = 9 quadrants.
    // Buggy version omits shifting Evil while Chaotic -> Chaotic Evil quadrant unreachable!
    let buggy_align = r#"
region Crossroads;
state {
    loc: region = Crossroads;
    law_chaos: int[-4..4] = 0;
    good_evil: int[-4..4] = 0;
}
action ActLawful()  { requires law_chaos < 3;  modifies law_chaos; law_chaos +|= 2; }
action ActChaotic() { requires law_chaos > -3 && good_evil >= 0; modifies law_chaos; law_chaos -|= 2; }
action ActGood()    { requires good_evil < 3;  modifies good_evil; good_evil +|= 2; }
action ActEvil()    { requires good_evil > -3 && law_chaos >= 0; modifies good_evil; good_evil -|= 2; }

tag Lawful  = law_chaos >= 2;
tag Chaotic = law_chaos <= -2;
tag Good    = good_evil >= 2;
tag Evil    = good_evil <= -2;
"#;
    let axes = vec!["law_chaos".to_string(), "good_evil".to_string()];
    let prog_unreach = compile(buggy_align);
    let rep_unreach =
        audit_budget(&prog_unreach, BudgetConfig::default(), Some(&axes)).expect("unreach ok");
    assert!(!rep_unreach.overall_pass, "unreachable explicit alignment quadrant must fail");
    let p_un = &rep_unreach.axis_planes[0];
    assert_eq!(p_un.total_cells, 9);
    assert_eq!(p_un.reachable_cells, 8);
    assert_eq!(p_un.unreachable_cells.len(), 1);
    assert!(p_un.unreachable_cells[0].contains("Low(-4..=-2)"));

    // Fixed model: remove the mutual exclusion -> all 9/9 quadrants reachable with replayed witnesses!
    let fixed_align = buggy_align
        .replace("&& law_chaos >= 0", "")
        .replace("&& good_evil >= 0", "");
    let rep_fix = audit_budget(&compile(&fixed_align), BudgetConfig::default(), Some(&axes))
        .expect("fix ok");
    assert!(rep_fix.overall_pass);
    let p_fix = &rep_fix.axis_planes[0];
    assert_eq!(p_fix.total_cells, 9);
    assert_eq!(p_fix.reachable_cells, 9);
    assert!(p_fix.cells.iter().all(|c| c.reachable && c.trace_replayed));
    assert!(p_fix.cells.iter().all(|c| c.policy_mass.unwrap().mid() > 0.0));

    // Truncated exploration fails closed as BoundedUnknown!
    let rep_trunc = audit_budget(
        &compile(&build_accrual_model(11)),
        BudgetConfig {
            max_states: 2,
            ..BudgetConfig::default()
        },
        None,
    )
    .expect("trunc ok");
    assert!(rep_trunc.truncated);
    assert!(!rep_trunc.overall_pass);
    let c_tr = rep_trunc.counters.iter().find(|c| c.var_name == "points").unwrap();
    assert_eq!(c_tr.thresholds[0].status, ThresholdStatus::BoundedUnknown);
}
