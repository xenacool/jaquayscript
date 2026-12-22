use std::collections::{BTreeSet, VecDeque};

use jaquay_ir::{
    BlockReason, CompiledProgram, FailedClause, TransitionLabel, Value, WorldState,
    compile_program, eval_bool, execute_specific_action_with_args, explain_blocked_action,
    explain_blocked_dialogue, step_all_enabled,
};
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse should succeed");
    compile_program(&ast).expect("compile should succeed")
}

#[test]
fn action_and_dialogue_diegetic_hints_and_non_short_circuiting() {
    let src = r#"
enum Archetype { Unformed, Skeptic, Mystic }
enum Lever { Portcullis, Bell }

region Saloon, MirrorRoom, Vault;
state {
    loc: region = Saloon;
    archetype: Archetype = Unformed;
    has_token: bool = false;
    pulled: map<Lever, bool> = { Portcullis: false, Bell: false };
}

navmap {
    edge Saloon <-> MirrorRoom;
    edge Saloon <-> Vault;
}

action OpenVault(l: Lever) {
    requires at(Vault) else "Walk to {Vault} first — // keep looking.";
    requires archetype != Unformed else "Check the \"Cracked Mirror\" in Saloon first.";
    requires has_token;
    requires l == Portcullis else "Only the Portcullis lever opens the seal.";
    modifies pulled;
    pulled[l] = true;
}

title: VaultKeeper
location: Vault
requires: archetype != Unformed else "You haven't found yourself yet."
requires: has_token else "Bring the brass token."
modifies: has_token
---
Keeper: Welcome, traveler.
===
"#;

    let prog = compile(src);
    let mut state = prog.initial_state();
    let act_id = 0;
    let node_id = 0;

    // All 4 clauses fail when passing Bell at Saloon with Unformed + !has_token.
    // Must report ALL 4 in ascending clause_index order (no short-circuiting).
    let reason = explain_blocked_action(&prog, &state, act_id, &[Value::Enum(1)])
        .expect("action should be blocked");
    let BlockReason::FailedRequires { clauses } = reason else {
        panic!("expected FailedRequires, got {reason:?}");
    };
    assert_eq!(clauses.len(), 4);
    assert_eq!(clauses[0].clause_index, 0);
    assert!(clauses[0].line > 0);
    assert_eq!(clauses[0].expr, "at(Vault)");
    assert_eq!(
        clauses[0].hint.as_deref(),
        Some("Walk to {Vault} first — // keep looking.")
    );
    assert_eq!(clauses[1].clause_index, 1);
    assert!(clauses[1].line > clauses[0].line);
    assert_eq!(clauses[1].expr, "archetype != Unformed");
    assert_eq!(
        clauses[1].hint.as_deref(),
        Some("Check the \"Cracked Mirror\" in Saloon first.")
    );
    assert_eq!(clauses[2].clause_index, 2);
    assert_eq!(clauses[2].expr, "has_token");
    assert_eq!(clauses[2].hint, None);
    assert_eq!(clauses[3].clause_index, 3);
    // Typed parameter rendering must resolve Enum variant name, not `enum#0`.
    assert_eq!(clauses[3].expr, "l == Portcullis");
    assert_eq!(
        clauses[3].hint.as_deref(),
        Some("Only the Portcullis lever opens the seal.")
    );

    // execute_specific_action_with_args must surface typed ActionBlocked with diegetic hints.
    let err = execute_specific_action_with_args(&prog, &state, act_id, &[Value::Enum(1)], None)
        .expect_err("blocked action must fail");
    assert!(matches!(err, jaquay_ir::RuntimeError::ActionBlocked { .. }), "{err:?}");
    let err_s = err.to_string();
    assert!(err_s.contains("Check the \"Cracked Mirror\" in Saloon first."), "{err_s}");
    assert!(err_s.contains("Only the Portcullis lever opens the seal."), "{err_s}");

    // Move to Vault: dialogue is now at right location, so both requires: clauses fail together.
    state.vars[0] = Value::Region(2);
    let d_reason =
        explain_blocked_dialogue(&prog, &state, node_id).expect("dialogue should be blocked");
    let BlockReason::FailedRequires { clauses: d_clauses } = d_reason else {
        panic!("expected FailedRequires, got {d_reason:?}");
    };
    assert_eq!(d_clauses.len(), 2);
    assert_eq!(d_clauses[0].clause_index, 0);
    assert_eq!(d_clauses[0].expr, "archetype != Unformed");
    assert_eq!(
        d_clauses[0].hint.as_deref(),
        Some("You haven't found yourself yet.")
    );
    assert_eq!(d_clauses[1].clause_index, 1);
    assert!(d_clauses[1].line > d_clauses[0].line);
    assert_eq!(d_clauses[1].expr, "has_token");
    assert_eq!(d_clauses[1].hint.as_deref(), Some("Bring the brass token."));

    // Satisfy clause 0 only -> only clause 1 remains failing.
    state.vars[1] = Value::Enum(1);
    let d_reason2 =
        explain_blocked_dialogue(&prog, &state, node_id).expect("dialogue should still be blocked");
    let BlockReason::FailedRequires { clauses: d_clauses2 } = d_reason2 else {
        panic!("expected FailedRequires, got {d_reason2:?}");
    };
    assert_eq!(d_clauses2.len(), 1);
    assert_eq!(d_clauses2[0].clause_index, 1);
    assert_eq!(d_clauses2[0].hint.as_deref(), Some("Bring the brass token."));

    // Satisfy clause 1 as well -> both dialogue and action(Portcullis) are enabled!
    state.vars[2] = Value::Bool(true);
    assert_eq!(explain_blocked_dialogue(&prog, &state, node_id), None);
    assert_eq!(
        explain_blocked_action(&prog, &state, act_id, &[Value::Enum(0)]),
        None
    );
}

#[test]
fn if_then_else_inside_requires_and_conjunction_atomicity() {
    let src = r#"
region A;
state {
    loc: region = A;
    flag: bool = false;
    a: bool = true;
    b: bool = false;
}

action TestClause() {
    requires if flag then a else b else "Conditional gate failed.";
    requires a && b else "Both a and b must hold together.";
    modifies flag;
    flag = true;
}
"#;
    let prog = compile(src);
    let state = prog.initial_state();
    assert_eq!(prog.actions[0].requires.len(), 2);

    let BlockReason::FailedRequires { clauses } =
        explain_blocked_action(&prog, &state, 0, &[]).expect("blocked")
    else {
        panic!("expected FailedRequires");
    };
    assert_eq!(clauses.len(), 2);
    assert_eq!(clauses[0].expr, "(if flag then a else b)");
    assert_eq!(clauses[0].hint.as_deref(), Some("Conditional gate failed."));
    assert_eq!(clauses[1].expr, "a && b");
    assert_eq!(
        clauses[1].hint.as_deref(),
        Some("Both a and b must hold together.")
    );
}

#[test]
fn structural_block_reasons_and_precedence() {
    let src = r#"
enum Color { Red, Blue }

region Start, Shrine;
state {
    loc: region = Start;
    bag: list<int[0..3], 2> = [];
}

navmap {
    edge Start <-> Shrine;
}

action Paint(c: Color) {
    requires at(Start);
    modifies loc;
    loc = Start;
}

action RiskyHead() {
    requires head(bag) == 1 else "Bag must start with 1.";
    modifies loc;
    loc = Start;
}

title: Greeter
location: Start
requires: true
modifies:
---
Greeter: Hello.
-> Stay
    Greeter: Still here.
===

title: ShrineOnly
location: Shrine
requires: true
modifies:
---
Voice: Quiet.
===

title: HelperSubnode
modifies:
---
Voice: Subnode.
===
"#;
    let prog = compile(src);
    let state = prog.initial_state();

    // Unknown targets
    assert_eq!(
        explain_blocked_action(&prog, &state, 99, &[]),
        Some(BlockReason::UnknownAction { action_id: 99 })
    );
    assert_eq!(
        explain_blocked_dialogue(&prog, &state, 99),
        Some(BlockReason::UnknownDialogue { node_id: 99 })
    );

    // Wrong arity & invalid parameter domain
    assert_eq!(
        explain_blocked_action(&prog, &state, 0, &[]),
        Some(BlockReason::WrongArity { expected: 1, got: 0 })
    );
    assert_eq!(
        explain_blocked_action(&prog, &state, 0, &[Value::Enum(9)]),
        Some(BlockReason::InvalidArg {
            param_index: 0,
            param_name: "c".into()
        })
    );

    // Dialogue location binding & wrong location
    assert_eq!(
        explain_blocked_dialogue(&prog, &state, 1),
        Some(BlockReason::WrongLocation {
            required_region: 1,
            required_region_name: "Shrine".into(),
            current_region: Some(0),
        })
    );
    assert_eq!(
        explain_blocked_dialogue(&prog, &state, 2),
        Some(BlockReason::NotLocationBound {
            node_title: "HelperSubnode".into()
        })
    );

    // EvalError from runtime violation inside requires (head of empty list)
    let eval_err = explain_blocked_action(&prog, &state, 1, &[]).expect("should error");
    assert!(matches!(
        eval_err,
        BlockReason::EvalError { clause_index: 0, line, .. } if line > 0
    ));

    // InDialogue blocks both actions and other dialogues (takes precedence over arity/location)
    let enter_step = step_all_enabled(&prog, &state)
        .into_iter()
        .find(|s| matches!(s.label, TransitionLabel::EnterDialogue { node_id: 0, .. }))
        .expect("Greeter should be enterable");
    let in_dlg = enter_step.next_state;
    assert_eq!(
        explain_blocked_action(&prog, &in_dlg, 0, &[]),
        Some(BlockReason::InDialogue {
            active_node_id: 0,
            active_node_title: "Greeter".into(),
        })
    );
    assert_eq!(
        explain_blocked_dialogue(&prog, &in_dlg, 1),
        Some(BlockReason::InDialogue {
            active_node_id: 0,
            active_node_title: "Greeter".into(),
        })
    );
}

#[test]
fn parse_and_compile_fail_closed_on_malformed_requires_else() {
    // 1. Unterminated string literal
    let bad_unterminated = r#"
region A; state { loc: region = A; ok: bool = false; }
action X() { requires ok else "unterminated; modifies ok; ok = true; }
"#;
    assert!(parse_program(bad_unterminated).is_err());

    // 2. Unknown escape sequence
    let bad_escape = r#"
region A; state { loc: region = A; ok: bool = false; }
action X() { requires ok else "bad \q escape"; modifies ok; ok = true; }
"#;
    assert!(parse_program(bad_escape).is_err());

    // 3. Non-string after else
    let bad_non_str = r#"
region A; state { loc: region = A; ok: bool = false; }
action X() { requires ok else 42; modifies ok; ok = true; }
"#;
    assert!(parse_program(bad_non_str).is_err());

    // 4. Trailing tokens in Yarn requires: header
    let bad_yarn_trailing = r#"
region A; state { loc: region = A; ok: bool = false; }
title: N
location: A
requires: ok else "hint" extra
modifies:
---
A: hi
===
"#;
    assert!(parse_program(bad_yarn_trailing).is_err());

    // 5. Non-bool requires clause rejected at compile time
    let bad_non_bool = r#"
region A; state { loc: region = A; x: int[0..3] = 0; }
action X() { requires x + 1 else "not a bool"; modifies x; x = 1; }
"#;
    let ast = parse_program(bad_non_bool).expect("syntax valid");
    assert!(compile_program(&ast).is_err());
}

#[test]
fn do_helper_inlining_enforces_all_callee_requires_clauses() {
    let src = r#"
region A;
state {
    loc: region = A;
    a: bool = true;
    b: bool = false;
    done: bool = false;
}

action Helper() {
    requires a else "Need a.";
    requires b else "Need b.";
    modifies done;
    done = true;
}

action Caller() {
    requires true;
    modifies done;
    do Helper();
}
"#;
    let prog = compile(src);
    let state = prog.initial_state();
    // Clause 0 (`a`) holds, clause 1 (`b`) fails -> Caller must surface an AssertFailed violation!
    let step = execute_specific_action_with_args(&prog, &state, 1, &[], None).unwrap();
    assert!(
        step.violation.is_some(),
        "inlined callee second requires clause must be asserted"
    );
}

fn oracle_spec() -> CompiledProgram {
    compile(
        r#"
enum Key { Brass, Silver }

region Hall, Vault, Loft;
state {
    loc: region = Hall;
    keys: set<Key> = {};
    torch: bool = false;
    hp: int[0..3] = 2;
    unlocked: bool = false;
}

navmap {
    edge Hall <-> Vault when unlocked;
    edge Hall <-> Loft;
}

action TakeKey(k: Key) {
    requires at(Hall) else "Return to Hall.";
    requires k !in keys else "Already holding that key.";
    requires hp >= 1 else "Too weak to search.";
    modifies keys;
    keys = keys union { k };
}

action UnlockVault() {
    requires at(Hall) else "Stand at the Vault door in Hall.";
    requires Brass in keys else "Need the Brass key.";
    requires torch else "Too dark to find the keyhole.";
    modifies unlocked;
    unlocked = true;
}

action LightTorch() {
    requires at(Loft) else "Visit the Loft brazier.";
    requires !torch else "Torch is already lit.";
    modifies torch;
    torch = true;
}

action Rest() {
    requires can_reach(Loft) else "Cannot reach Loft.";
    modifies hp;
    hp +|= 1;
}

title: VaultGhost
location: Vault
requires: torch else "Ghost hides in darkness."
requires: Silver in keys else "Ghost wants the Silver key."
modifies: hp
---
Ghost: Well met.
-> Nod
    <<set hp = 3>>
===

title: LoftScholar
location: Loft
requires: visited(VaultGhost) else "Visit the VaultGhost first."
modifies:
---
Scholar: Impressive.
===
"#,
    )
}

fn assert_diagnostics_match_step_oracle(prog: &CompiledProgram, state: &WorldState) {
    let steps = step_all_enabled(prog, state);

    // Check every action + every argument tuple
    for act in &prog.actions {
        let arg_tuples: Vec<Vec<Value>> = if act.params.is_empty() {
            vec![vec![]]
        } else {
            // In oracle_spec, the only parameterized action has 1 param of enum Key (0..2)
            (0..2).map(|v| vec![Value::Enum(v)]).collect()
        };
        for args in arg_tuples {
            let enabled_in_stepper = steps.iter().any(|s| {
                matches!(
                    &s.label,
                    TransitionLabel::Action {
                        action_id,
                        args: step_args,
                        ..
                    } if *action_id == act.id && step_args == &args
                )
            });
            let diag = explain_blocked_action(prog, state, act.id, &args);
            assert_eq!(
                diag.is_none(),
                enabled_in_stepper,
                "action '{}' args={args:?} diagnostic={diag:?} vs stepper enabled={enabled_in_stepper}",
                act.name
            );
            assert_eq!(
                execute_specific_action_with_args(prog, state, act.id, &args, None).is_ok(),
                enabled_in_stepper
            );
            if let Some(BlockReason::FailedRequires { clauses }) = diag {
                assert!(!clauses.is_empty());
                assert!(clauses.windows(2).all(|w| w[0].clause_index < w[1].clause_index));
                let expected_failed: Vec<usize> = act
                    .requires
                    .iter()
                    .enumerate()
                    .filter(|(_, c)| {
                        let ctx = jaquay_ir::EvalCtx {
                            prog,
                            state,
                            post_state: None,
                            old_vars: None,
                            quant_bindings: &[],
                            locals: &args,
                        };
                        !eval_bool(&c.expr, ctx).expect("eval")
                    })
                    .map(|(i, _)| i)
                    .collect();
                let got_failed: Vec<usize> = clauses.iter().map(|c| c.clause_index).collect();
                assert_eq!(got_failed, expected_failed);
            }
        }
    }

    // Check every dialogue node
    for node in &prog.nodes {
        let enabled_in_stepper = steps.iter().any(|s| {
            matches!(s.label, TransitionLabel::EnterDialogue { node_id, .. } if node_id == node.id)
        });
        let diag = explain_blocked_dialogue(prog, state, node.id);
        assert_eq!(
            diag.is_none(),
            enabled_in_stepper,
            "dialogue '{}' diagnostic={diag:?} vs stepper enabled={enabled_in_stepper}",
            node.title
        );
        if let Some(BlockReason::FailedRequires { clauses }) = diag {
            let expected: Vec<FailedClause> = node
                .requires
                .iter()
                .enumerate()
                .filter(|(_, c)| !eval_bool(&c.expr, jaquay_ir::EvalCtx::new(prog, state)).unwrap())
                .map(|(idx, c)| FailedClause {
                    clause_index: idx,
                    line: c.line,
                    expr: jaquay_ir::render_expr(prog, &c.expr),
                    hint: c.hint.clone(),
                })
                .collect();
            assert_eq!(clauses, expected);
        }
    }
}

#[test]
fn exhaustive_reachable_differential_oracle_matches_step_all_enabled() {
    let prog = oracle_spec();
    let init = prog.initial_state();
    let mut visited: BTreeSet<WorldState> = BTreeSet::new();
    let mut queue = VecDeque::new();
    visited.insert(init.clone());
    queue.push_back(init);

    while let Some(st) = queue.pop_front() {
        assert_diagnostics_match_step_oracle(&prog, &st);
        for step in step_all_enabled(&prog, &st) {
            if visited.insert(step.next_state.clone()) {
                queue.push_back(step.next_state);
            }
        }
    }
    assert!(visited.len() > 20, "oracle should explore non-trivial state graph");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn proptest_random_world_states_match_step_oracle(
        loc in 0u16..3,
        keys_mask in 0u64..4,
        torch in any::<bool>(),
        hp in 0i64..=3,
        unlocked in any::<bool>(),
        visited_ghost in any::<bool>(),
    ) {
        let prog = oracle_spec();
        let mut st = prog.initial_state();
        st.vars[0] = Value::Region(loc);
        st.vars[1] = Value::Set(jaquay_ir::BitSet256::from_u64(keys_mask));
        st.vars[2] = Value::Bool(torch);
        st.vars[3] = Value::Int(hp);
        st.vars[4] = Value::Bool(unlocked);
        if visited_ghost {
            st.visited_nodes = jaquay_ir::BitSet256::singleton(0);
        }
        assert_diagnostics_match_step_oracle(&prog, &st);
    }
}
