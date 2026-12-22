use jaquay_checker::{BlindspotConfig, ConsequenceKind, Verdict, audit_blindspots};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;

fn compile(src: &str) -> jaquay_ir::CompiledProgram {
    let ast = parse_program(src).expect("program parses");
    compile_program(&ast).expect("program compiles")
}

/// 7-arm convergence `<<match>>` producing 7 distinct enum outcomes, where every arm emits
/// the exact same hardcoded `<<emit PlayCutscene("generic")>>` and `outcome` is never read
/// mechanically anywhere downstream.
fn base_seven_arm_model(extra_nav: &str, extra_actions: &str, emit_line: &str, extra_node: &str) -> String {
    format!(
        r#"
enum AxisA {{ A0, A1, A2, A3 }}
enum AxisB {{ B0, B1 }}
enum Outcome {{ Undecided, O1, O2, O3, O4, O5, O6, O7 }}

region Hub, Vault;

state {{
    loc: region = Hub;
    a: AxisA = A0;
    b: AxisB = B0;
    resolved: bool = false;
    outcome: Outcome = Undecided;
    boon: bool = false;
}}

navmap {{
    edge Hub <-> Vault when {extra_nav};
}}

action PickA(v: AxisA) {{
    requires !resolved && a == A0 && v != A0;
    modifies a;
    a = v;
}}

action PickB() {{
    requires !resolved && b == B0;
    modifies b;
    b = B1;
}}

{extra_actions}

title: ResolveCouncil
location: Hub
requires: !resolved
modifies: resolved, outcome
---
<<set resolved = true>>
<<match (a, b)>>
<<case (A0, B0)>>
    <<set outcome = O1>>
    {emit_line}
    Herald: Outcome 1.
<<case (A1, B0)>>
    <<set outcome = O2>>
    {emit_line}
    Herald: Outcome 2.
<<case (A2, B0)>>
    <<set outcome = O3>>
    {emit_line}
    Herald: Outcome 3.
<<case (A3, B0)>>
    <<set outcome = O4>>
    {emit_line}
    Herald: Outcome 4.
<<case (A0, B1)>>
    <<set outcome = O5>>
    {emit_line}
    Herald: Outcome 5.
<<case (A1, B1)>>
    <<set outcome = O6>>
    {emit_line}
    Herald: Outcome 6.
<<default>>
    <<set outcome = O7>>
    {emit_line}
    Herald: Outcome 7.
<<endmatch>>
===

{extra_node}
"#
    )
}

#[test]
fn text_only_seven_arm_match_flags_write_only_prose_and_emit_collapse() {
    // Case 1: Pure text-only collapse + terminal prose interpolation (zero mechanical readers).
    let prose_node = r#"
title: EpilogueProse
location: Hub
ambient: true
requires: outcome != Undecided
---
Chronicler: History records outcome {outcome}.
===
"#;
    let src_prose = base_seven_arm_model(
        "true",
        "",
        r#"<<"emit PlayCutscene(\"generic\")">>"#.replace(r#"<<"emit PlayCutscene(\"generic\")">>"#, r#"<<emit PlayCutscene("generic")>>"#).as_str(),
        prose_node,
    );
    let prog = compile(&src_prose);
    let rep = audit_blindspots(&prog, BlindspotConfig::default(), None, None).expect("audit ok");
    assert!(!rep.truncated);

    let cd = rep
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "outcome")
        .expect("outcome audited");
    assert_eq!(cd.reachable_distinct_values, 8); // Undecided + O1..O7
    assert_eq!(cd.navmap_edges_reading, 0);
    assert_eq!(cd.action_guards_reading, 0);
    assert_eq!(cd.dialogue_gates_reading, 0);
    assert_eq!(cd.kind, ConsequenceKind::TerminalProseOnly);
    assert_eq!(cd.verdict, Verdict::Fail);

    assert_eq!(rep.emit_collapse.len(), 1);
    let ec = &rep.emit_collapse[0];
    assert_eq!(ec.declared_arm_count, 7);
    assert_eq!(ec.reachable_arm_count, 7);
    assert_eq!(ec.distinct_emit_signatures, 1);
    assert!((ec.emit_collapse_ratio - (6.0 / 7.0)).abs() < 1e-6);
    assert!(ec.pure_emit_collapse);
    assert!(!ec.has_mechanical_downstream);
    assert!(ec.flagged);
    assert_eq!(ec.verdict, Verdict::Fail);

    // Case 2: Zero prose reads and zero emits -> WriteOnly!
    let src_write_only = base_seven_arm_model("true", "", "", "");
    let prog_wo = compile(&src_write_only);
    let rep_wo = audit_blindspots(&prog_wo, BlindspotConfig::default(), None, None).expect("audit ok");
    let cd_wo = rep_wo
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "outcome")
        .expect("outcome audited");
    assert_eq!(cd_wo.kind, ConsequenceKind::WriteOnly);
    assert_eq!(cd_wo.verdict, Verdict::Fail);
    assert!(rep_wo.emit_collapse[0].flagged);
    assert_eq!(rep_wo.emit_collapse[0].distinct_emit_signatures, 0);
}

#[test]
fn wiring_navmap_action_or_distinct_emit_clears_consequence_warning() {
    // Variant A: Wire a downstream navmap edge guard reading `outcome`.
    let src_nav = base_seven_arm_model(
        "outcome == O1",
        "",
        r#"<<emit PlayCutscene("generic")>>"#,
        "",
    );
    let rep_nav = audit_blindspots(&compile(&src_nav), BlindspotConfig::default(), None, None)
        .expect("nav audit ok");
    let cd_nav = rep_nav
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "outcome")
        .unwrap();
    assert_eq!(cd_nav.kind, ConsequenceKind::Mechanical);
    assert_eq!(cd_nav.verdict, Verdict::Pass);
    assert!(cd_nav.navmap_edges_reading >= 1);
    assert!(!rep_nav.emit_collapse[0].flagged);
    assert!(rep_nav.emit_collapse[0].has_mechanical_downstream);

    // Variant B: Wire a downstream action precondition reading `outcome` to mutate `boon`.
    let src_act = base_seven_arm_model(
        "true",
        r#"
action ClaimBoon() {
    requires outcome == O3 && !boon;
    modifies boon;
    boon = true;
}
"#,
        r#"<<emit PlayCutscene("generic")>>"#,
        "",
    );
    let rep_act = audit_blindspots(&compile(&src_act), BlindspotConfig::default(), None, None)
        .expect("act audit ok");
    let cd_act = rep_act
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "outcome")
        .unwrap();
    assert_eq!(cd_act.kind, ConsequenceKind::Mechanical);
    assert_eq!(cd_act.verdict, Verdict::Pass);
    assert!(cd_act.action_guards_reading >= 1);
    assert!(!rep_act.emit_collapse[0].flagged);

    // Variant C: Parameterized distinct host-effect payload `<<emit PlayCutscene(outcome)>>`!
    // Because `outcome` is set BEFORE the emit inside each arm, we check parameterized emits
    // both via a post-match emit AND distinct per-arm payloads!
    let src_emit = base_seven_arm_model(
        "true",
        "",
        r#"<<emit PlayCutscene(a, b)>>"#,
        "",
    );
    let rep_emit = audit_blindspots(&compile(&src_emit), BlindspotConfig::default(), None, None)
        .expect("emit audit ok");
    let ec_emit = &rep_emit.emit_collapse[0];
    assert_eq!(ec_emit.reachable_arm_count, 7);
    assert!(
        ec_emit.distinct_emit_signatures >= 7,
        "expected >= 7 distinct evaluated emit signatures, got {}",
        ec_emit.distinct_emit_signatures
    );
    assert!((ec_emit.emit_collapse_ratio - 0.0).abs() < 1e-9);
    assert!(!ec_emit.flagged);
    assert_eq!(ec_emit.verdict, Verdict::Pass);
}

#[test]
fn self_once_guard_cannot_spoof_mechanical_and_truncation_fails_closed() {
    // Action writes `fate` inside `match`, and `requires fate == Undecided` is ONLY a self-once-guard!
    let src = r#"
enum Choice { C1, C2 }
enum Fate { Undecided, F1, F2 }
region Hub;
state {
    loc: region = Hub;
    c: Choice = C1;
    fate: Fate = Undecided;
}
action ToggleC() {
    requires fate == Undecided;
    modifies c;
    c = if c == C1 then C2 else C1;
}
action ResolveFate() {
    requires fate == Undecided;
    modifies fate;
    match (c) {
        (C1) => {
            fate = F1;
            emit End("same");
        }
        (C2) => {
            fate = F2;
            emit End("same");
        }
    }
}
"#;
    let prog = compile(src);
    let rep = audit_blindspots(&prog, BlindspotConfig::default(), None, None).expect("audit ok");
    let cd = rep
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "fate")
        .expect("fate audited");
    // NOTE: `ToggleC` mutates `c` and reads `fate == Undecided` — wait! `ToggleC` IS a downstream
    // action whose `requires` gates `c` on `fate`! Let's verify that removing `fate == Undecided`
    // from `ToggleC` leaves ONLY `ResolveFate`'s self-once-guard and MUST be flagged!
    assert_eq!(cd.kind, ConsequenceKind::Mechanical);

    let src_self_only = src.replace("requires fate == Undecided;\n    modifies c;", "requires true;\n    modifies c;");
    let prog_self = compile(&src_self_only);
    let rep_self =
        audit_blindspots(&prog_self, BlindspotConfig::default(), None, None).expect("self audit ok");
    let cd_self = rep_self
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "fate")
        .expect("fate audited");
    assert_eq!(cd_self.action_guards_reading, 0, "self-once-guard must NOT count as downstream reader");
    assert_eq!(cd_self.kind, ConsequenceKind::WriteOnly);
    assert_eq!(cd_self.verdict, Verdict::Fail);
    assert!(rep_self.emit_collapse[0].flagged);

    // Truncated exploration fails closed as BoundedUnknown!
    let rep_trunc = audit_blindspots(
        &prog_self,
        BlindspotConfig {
            max_states: 2,
            ..BlindspotConfig::default()
        },
        None,
        None,
    )
    .expect("trunc audit ok");
    assert!(rep_trunc.truncated);
    let cd_trunc = rep_trunc
        .consequence_depth
        .iter()
        .find(|c| c.var_name == "fate")
        .expect("fate present on truncation");
    assert_eq!(cd_trunc.verdict, Verdict::BoundedUnknown);
    assert!(rep_trunc.emit_collapse[0].flagged);
    assert_eq!(rep_trunc.emit_collapse[0].verdict, Verdict::BoundedUnknown);
}
