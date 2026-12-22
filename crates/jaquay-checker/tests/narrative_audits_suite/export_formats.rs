//! Phase-2 severe differential & adversarial verification tests for `#17`:
//! - `export_cubes_explicit` / `export_cubes_symbolic`
//! - `export_quotient_explicit` / `export_quotient_symbolic`

use jaquay_checker::{
    CheckOptions, CubeConstraint, CubeExportConfig, DisjointCube, QuotientExportConfig, StateGraph,
    SymbolicConfig, export_cubes_explicit, export_cubes_symbolic, export_quotient_explicit,
    export_quotient_symbolic, format_quotient_ndjson,
};
use jaquay_ir::{CompiledProgram, IrType, Value, compile_program};
use jaquay_lang::parse_program;
use std::collections::BTreeSet;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse program");
    compile_program(&ast).expect("compile program")
}

/// Independent non-circular oracle: expands a `DisjointCube` back into all concrete string
/// tuples over the program's static finite variable domains.
fn expand_cube_oracle(
    prog: &CompiledProgram,
    var_names: &[String],
    cube: &DisjointCube,
) -> Vec<Vec<String>> {
    let mut expanded: Vec<Vec<String>> = vec![Vec::new()];
    for (vname, constraint) in var_names.iter().zip(cube.constraints.iter()) {
        let var = prog
            .vars
            .iter()
            .find(|v| v.name == *vname)
            .expect("known var");
        let vals: Vec<String> = match constraint {
            CubeConstraint::Wildcard => match &var.ty {
                IrType::Bool => vec!["false".into(), "true".into()],
                IrType::Enum(eid) => prog.enums[*eid as usize].variants.clone(),
                IrType::Region => prog.regions.clone(),
                IrType::IntRange { lo, hi } => (*lo..=*hi).map(|n| n.to_string()).collect(),
                other => panic!("wildcard must never be emitted for non-enumerable type {other:?}"),
            },
            CubeConstraint::Exact { value } => vec![value.clone()],
            CubeConstraint::IntRange { lo, hi } => (*lo..=*hi).map(|n| n.to_string()).collect(),
            CubeConstraint::OneOf { values } => values.clone(),
        };
        let mut next = Vec::with_capacity(expanded.len() * vals.len());
        for prefix in &expanded {
            for v in &vals {
                let mut row = prefix.clone();
                row.push(v.clone());
                next.push(row);
            }
        }
        expanded = next;
    }
    expanded
}

/// Brute-force reference set of reachable projected tuples directly from `StateGraph`.
fn brute_force_reachable_tuples(
    prog: &CompiledProgram,
    var_names: &[String],
) -> (BTreeSet<Vec<String>>, usize) {
    let opts = CheckOptions {
        max_states: 100_000,
        use_symmetry: false,
        use_por: false,
    };
    let graph = StateGraph::explore_with_options(prog, opts);
    assert!(!graph.truncated);
    let vids: Vec<u16> = var_names
        .iter()
        .map(|n| prog.vars.iter().find(|v| v.name == *n).unwrap().id)
        .collect();
    let mut set = BTreeSet::new();
    for st in &graph.states {
        let tuple: Vec<String> = vids
            .iter()
            .map(|&vid| prog.format_value(&prog.vars[vid as usize].ty, st.vars[vid as usize]))
            .collect();
        set.insert(tuple);
    }
    (set, graph.states.len())
}

#[test]
fn cubes_exact_set_equivalence_disjointness_compression_and_non_pow2_enum_soundness() {
    // `patron` has 3 variants (non-power-of-2!): Guild, Crown, Shadow.
    // All 3 values of `patron` are reachable when `oath = true`,
    // while `witness` has 3 variants (Alive, Dead, Fled) where ONLY Alive & Dead are reachable
    // (Fled is NEVER reachable!).
    // E1 falsification probe: `witness` MUST NEVER collapse to `*` (would fabricate Fled!).
    // `oath` (bool) and `tier` (int[0..3]) independently range across all values -> MUST compress!
    let src = r#"
enum Patron { Guild, Crown, Shadow }
enum Witness { Alive, Dead, Fled }

state {
    patron: Patron = Guild;
    witness: Witness = Alive;
    oath: bool = false;
    tier: int[0..3] = 0;
}

action PickCrown() {
    requires patron == Guild;
    modifies patron;
    patron = Crown;
}
action PickShadow() {
    requires patron == Guild;
    modifies patron;
    patron = Shadow;
}
action KillWitness() {
    requires witness == Alive;
    modifies witness;
    witness = Dead;
}
action SwearOath() {
    requires !oath;
    modifies oath;
    oath = true;
}
action AdvanceTier() {
    requires tier < 3;
    modifies tier;
    tier += 1;
}
"#;
    let prog = compile_src(src);
    let vars = vec![
        "patron".to_string(),
        "witness".to_string(),
        "oath".to_string(),
        "tier".to_string(),
    ];
    let (expected_tuples, total_states) = brute_force_reachable_tuples(&prog, &vars);
    // 3 patrons * 2 reachable witnesses * 2 oaths * 4 tiers = 48 tuples
    assert_eq!(expected_tuples.len(), 48);
    assert_eq!(total_states, 48);

    let exp_rep = export_cubes_explicit(
        &prog,
        Some(&vars),
        None,
        None,
        None,
        CubeExportConfig::default(),
    )
    .expect("explicit cube export");
    let sym_rep = export_cubes_symbolic(
        &prog,
        Some(&vars),
        None,
        None,
        None,
        SymbolicConfig::default(),
        4096,
        true,
    )
    .expect("symbolic cube export");

    for rep in [&exp_rep, &sym_rep] {
        assert!(!rep.truncated);
        assert_eq!(rep.total_scoped_states, 48);
        assert_eq!(rep.total_projected_tuples, 48);
        assert_eq!(rep.cartesian_total, Some(3 * 3 * 2 * 4));
        // Product space should collapse into a SINGLE cube:
        // (patron=*, witness={Alive, Dead}, oath=*, tier=*)!
        assert_eq!(
            rep.cube_count, 1,
            "expected 48 tuples to collapse to 1 cube, got {:?}",
            rep.cubes
        );
        let c = &rep.cubes[0];
        assert_eq!(c.constraints[0], CubeConstraint::Wildcard, "patron covers all 3 variants");
        assert_eq!(
            c.constraints[1],
            CubeConstraint::OneOf {
                values: vec!["Alive".into(), "Dead".into()]
            },
            "witness MUST NOT be Wildcard because Fled is unreachable!"
        );
        assert_eq!(c.constraints[2], CubeConstraint::Wildcard, "oath covers false & true");
        assert_eq!(c.constraints[3], CubeConstraint::Wildcard, "tier covers 0..=3");
        assert_eq!(c.tuple_count, 48);
        assert_eq!(c.state_count, 48);
        assert!(c.trace_replayed);

        // Expand via independent oracle and verify exact set equality + zero duplicates.
        let mut seen = BTreeSet::new();
        for cube in &rep.cubes {
            let rows = expand_cube_oracle(&prog, &rep.vars, cube);
            assert_eq!(rows.len() as u128, cube.tuple_count);
            for r in rows {
                assert!(seen.insert(r), "duplicate tuple across cubes violates E2 disjointness");
            }
        }
        assert_eq!(seen, expected_tuples, "cube expansion must equal exact reachable set (E1)");
    }

    // Explicit and symbolic cubes must match structurally (E4).
    assert_eq!(exp_rep.cubes.len(), sym_rep.cubes.len());
    assert_eq!(exp_rep.cubes[0].label, sym_rep.cubes[0].label);
    assert_eq!(exp_rep.cubes[0].constraints, sym_rep.cubes[0].constraints);
    assert_eq!(exp_rep.cubes[0].state_count, sym_rep.cubes[0].state_count);
}

#[test]
fn cubes_partial_int_range_and_coupled_variables_parity() {
    // Coupled variables: when `mode == Fast`, `speed in 0..=2`; when `mode == Slow`, `speed in 0..=1`.
    // Full static domain of `speed` is `0..=4`.
    // Neither branch covers 0..=4, so `speed` must emit IntRange { lo: 0, hi: 2 } and { lo: 0, hi: 1 }.
    let src = r#"
enum Mode { Slow, Fast }

state {
    mode: Mode = Slow;
    speed: int[0..4] = 0;
    flag: bool = false;
}

action ToggleMode() {
    requires speed <= 1;
    modifies mode;
    if mode == Slow { mode = Fast; } else { mode = Slow; }
}
action IncSlow() {
    requires mode == Slow && speed < 1;
    modifies speed;
    speed += 1;
}
action IncFast() {
    requires mode == Fast && speed < 2;
    modifies speed;
    speed += 1;
}
action ToggleFlag() {
    requires !flag;
    modifies flag;
    flag = true;
}
"#;
    let prog = compile_src(src);
    let vars = vec!["mode".to_string(), "speed".to_string(), "flag".to_string()];
    let (expected_tuples, total_states) = brute_force_reachable_tuples(&prog, &vars);

    let exp_rep = export_cubes_explicit(
        &prog,
        Some(&vars),
        None,
        None,
        None,
        CubeExportConfig::default(),
    )
    .expect("explicit cubes");
    let sym_rep = export_cubes_symbolic(
        &prog,
        Some(&vars),
        None,
        None,
        None,
        SymbolicConfig::default(),
        4096,
        true,
    )
    .expect("symbolic cubes");

    assert_eq!(exp_rep.cube_count, 2);
    assert_eq!(sym_rep.cube_count, 2);
    assert_eq!(exp_rep.total_scoped_states, total_states as u128);
    assert_eq!(sym_rep.total_scoped_states, total_states as u128);

    for rep in [&exp_rep, &sym_rep] {
        let mut expanded = BTreeSet::new();
        let mut sum_tuples = 0u128;
        let mut sum_states = 0u128;
        for c in &rep.cubes {
            sum_tuples += c.tuple_count;
            sum_states += c.state_count;
            assert!(c.trace_replayed);
            for row in expand_cube_oracle(&prog, &rep.vars, c) {
                assert!(expanded.insert(row), "cubes must be pairwise disjoint");
            }
        }
        assert_eq!(sum_tuples, expected_tuples.len() as u128);
        assert_eq!(sum_states, total_states as u128);
        assert_eq!(expanded, expected_tuples);
    }

    let exp_labels: Vec<&str> = exp_rep.cubes.iter().map(|c| c.label.as_str()).collect();
    let sym_labels: Vec<&str> = sym_rep.cubes.iter().map(|c| c.label.as_str()).collect();
    assert_eq!(exp_labels, sym_labels);
    assert!(exp_labels.contains(&"(mode=Slow, speed=0..=1, flag=*)"));
    assert!(exp_labels.contains(&"(mode=Fast, speed=0..=2, flag=*)"));
}

#[test]
fn quotient_ndjson_bisimulation_soundness_and_explicit_symbolic_parity() {
    // Two regions (Hall, Vault), one regular dialogue with <<match>> (specialized + wildcard default),
    // one ambient node at Hall reading `oath`, and one completely unread varying variable `flavor`.
    let src = r#"
region Hall, Vault;
enum Patron { None, Guild, Crown }
enum Flavor { Sweet, Bitter }

state {
    loc: region = Hall;
    patron: Patron = None;
    oath: bool = false;
    flavor: Flavor = Sweet;
}

navmap {
    edge Hall -> Vault when true;
    edge Vault -> Hall when true;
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
action TakeOath() {
    requires loc == Hall && !oath;
    modifies oath;
    oath = true;
}
action ChangeFlavor() {
    requires flavor == Sweet;
    modifies flavor;
    flavor = Bitter;
}

title: HallWhisper
location: Hall
ambient: true
---
<<if oath>>
    Whisper: Your oath echoes.
<<else>>
    Whisper: Silence.
<<endif>>
===

title: VaultCouncil
location: Vault
---
<<match (patron, oath)>>
    <<case (Guild, true)>>
        Keeper: Guild oath recognized.
    <<default>>
        Keeper: Generic greeting.
<<endmatch>>
===
"#;
    let prog = compile_src(src);

    let exp = export_quotient_explicit(&prog, None, QuotientExportConfig::default())
        .expect("explicit quotient");
    let sym = export_quotient_symbolic(&prog, None, SymbolicConfig::default(), 1024, 64)
        .expect("symbolic quotient");

    assert!(!exp.truncated);
    assert!(!sym.truncated);
    assert_eq!(exp.states_explored, sym.states_explored);
    assert_eq!(exp.class_count, sym.class_count);

    // State conservation (E2): sum of class state_counts == states_explored.
    let exp_sum: u128 = exp.classes.iter().map(|c| c.state_count).sum();
    let sym_sum: u128 = sym.classes.iter().map(|c| c.state_count).sum();
    assert_eq!(exp_sum, exp.states_explored);
    assert_eq!(sym_sum, sym.states_explored);

    // Every class must match between explicit and symbolic on region, state_count, matching_nodes,
    // wildcard_hit, unused_active_vars, and cube labels (E4).
    for (ec, sc) in exp.classes.iter().zip(sym.classes.iter()) {
        assert_eq!(ec.region, sc.region);
        assert_eq!(ec.state_count, sc.state_count);
        assert_eq!(ec.matching_nodes, sc.matching_nodes);
        assert_eq!(ec.wildcard_hit, sc.wildcard_hit);
        assert_eq!(ec.unused_active_vars, sc.unused_active_vars);
        assert_eq!(ec.cube, sc.cube);
        assert!(ec.trace_replayed);
        assert!(sc.trace_replayed);
        assert!(ec.policy_mass.is_some());
        assert!(ec.mdp_max_mass.is_some());
        assert!(sc.policy_mass.is_none());
        assert!(sc.mdp_max_mass.is_none());
    }

    // Verify Vault has BOTH a specialized class (wildcard_hit == false) and a wildcard/default class (wildcard_hit == true),
    // and that `flavor` is flagged in `unused_active_vars` (while `oath` is NOT flagged at HallWhisper).
    let vault_specialized = exp
        .classes
        .iter()
        .find(|c| c.region.as_deref() == Some("Vault") && !c.wildcard_hit && !c.matching_nodes.is_empty())
        .expect("specialized Vault class");
    assert!(vault_specialized.unused_active_vars.contains(&"flavor".to_string()));
    assert!(!vault_specialized.unused_active_vars.contains(&"patron".to_string()));

    let vault_default = exp
        .classes
        .iter()
        .find(|c| c.region.as_deref() == Some("Vault") && c.wildcard_hit)
        .expect("wildcard/default Vault class");
    assert!(vault_default.unused_active_vars.contains(&"flavor".to_string()));

    let hall_cls = exp
        .classes
        .iter()
        .find(|c| c.region.as_deref() == Some("Hall"))
        .expect("Hall class");
    assert!(hall_cls.matching_nodes.contains(&"HallWhisper".to_string()));
    assert!(!hall_cls.unused_active_vars.contains(&"oath".to_string()));
    assert!(hall_cls.unused_active_vars.contains(&"flavor".to_string()));

    // Verify NDJSON serialization produces strictly one valid uniform JSON object per line.
    let ndjson = format_quotient_ndjson(&exp).expect("ndjson format");
    let lines: Vec<&str> = ndjson.lines().collect();
    assert_eq!(lines.len(), exp.class_count);
    let first_keys: BTreeSet<String> = serde_json::from_str::<serde_json::Value>(lines[0])
        .unwrap()
        .as_object()
        .unwrap()
        .keys()
        .cloned()
        .collect();
    for line in &lines {
        let v: serde_json::Value = serde_json::from_str(line).expect("valid JSON line");
        let keys: BTreeSet<String> = v.as_object().unwrap().keys().cloned().collect();
        assert_eq!(keys, first_keys, "all NDJSON lines must share uniform schema");
    }
}

#[test]
fn quotient_truncated_smc_fallback_is_fail_closed_and_sound() {
    let src = r#"
region A, B;
state {
    loc: region = A;
    step: int[0..10] = 0;
    flag: bool = false;
}
navmap {
    edge A -> B when step >= 2;
}
action Step() {
    requires step < 10;
    modifies step;
    step += 1;
}
action Flip() {
    requires !flag;
    modifies flag;
    flag = true;
}
"#;
    let prog = compile_src(src);

    let full = export_quotient_explicit(&prog, None, QuotientExportConfig::default())
        .expect("full quotient");
    assert!(!full.truncated);

    // Tight max_states triggers truncation + anytime-valid SMC confidence sequence.
    let trunc = export_quotient_explicit(
        &prog,
        None,
        QuotientExportConfig {
            max_states: 5,
            smc_on_bounded: true,
            smc_samples: 400,
            smc_max_steps: 64,
            smc_alpha: 0.01,
            smc_seed: 42,
            ..QuotientExportConfig::default()
        },
    )
    .expect("truncated smc quotient");

    assert!(trunc.truncated);
    assert!(!trunc.classes.is_empty());
    for cls in &trunc.classes {
        assert!(cls.truncated, "every NDJSON record must carry truncated=true");
        let smc = cls
            .smc_policy_mass
            .as_ref()
            .expect("smc_policy_mass populated when truncated + smc_on_bounded");
        assert_eq!(smc.samples, 400);
        assert!(0.0 <= smc.lo && smc.lo <= smc.hi && smc.hi <= 1.0);
        // Region A starts at init, so its hitting prob is exactly 1.0 -> SMC must bracket 1.0!
        if cls.region.as_deref() == Some("A") {
            assert!(smc.hi >= 0.99, "initial region A must have SMC hi near 1.0, got {smc:?}");
            assert_eq!(smc.hits, 400);
        }
    }
}

#[test]
fn cubes_edge_cases_unsat_scope_max_cubes_cap_and_unknown_var() {
    let src = r#"
state {
    a: int[0..3] = 0;
    b: bool = false;
}
action IncA() {
    requires a < 3;
    modifies a;
    a += 1;
}
action FlipB() {
    requires !b;
    modifies b;
    b = true;
}
"#;
    let prog = compile_src(src);

    // Unknown var -> Err
    let err = export_cubes_explicit(
        &prog,
        Some(&["no_such_var".into()]),
        None,
        None,
        None,
        CubeExportConfig::default(),
    )
    .unwrap_err();
    assert!(err.contains("unknown state variable"));

    // Unsatisfiable --when false -> 0 cubes, 0 states
    let unsat = export_cubes_explicit(
        &prog,
        Some(&["a".into(), "b".into()]),
        None,
        Some(&jaquay_ir::IrExpr::Const(Value::Bool(false))),
        Some("false".into()),
        CubeExportConfig::default(),
    )
    .expect("unsat scope");
    assert_eq!(unsat.cube_count, 0);
    assert_eq!(unsat.total_scoped_states, 0);
    assert_eq!(unsat.total_projected_tuples, 0);
    assert!(!unsat.truncated);

    // Tight max_cubes cap fails closed with truncated=true
    let src2 = r#"
state {
    x: int[0..3] = 0;
    y: int[0..3] = 0;
}
action Diag() {
    requires x < 3 && y < 3;
    modifies x, y;
    x += 1;
    y += 1;
}
"#;
    let prog2 = compile_src(src2);
    let capped = export_cubes_explicit(
        &prog2,
        Some(&["x".into(), "y".into()]),
        None,
        None,
        None,
        CubeExportConfig {
            max_cubes: 2,
            ..CubeExportConfig::default()
        },
    )
    .expect("capped cubes");
    assert!(capped.truncated, "exceeding max_cubes must set truncated=true");
    assert_eq!(capped.cube_count, 2);
}
