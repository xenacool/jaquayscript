use jaquay_codegen::runtime_core::{
    DEFAULT_MAX_GATE_CONFIGS, DEFAULT_MAX_STATES, NavGateFallbackReason, NavGateVarDep,
    NavMapVerificationMode, extract_nav_gate_plan, verify_navmap_gate_abstracted,
    verify_navmap_gate_abstracted_with, verify_navmap_reachable_with,
};
use jaquay_ir::{CompiledProgram, Value, compile_program, open_nav_adjacency};
use jaquay_lang::parse_program;
use proptest::prelude::*;

fn compile_src(src: &str) -> CompiledProgram {
    let ast = parse_program(src).expect("parse failed");
    compile_program(&ast).expect("compile failed")
}

fn var_id(prog: &CompiledProgram, name: &str) -> u16 {
    prog.vars
        .iter()
        .find(|v| v.name == name)
        .unwrap_or_else(|| panic!("missing var {name}"))
        .id
}

#[test]
fn million_state_world_verifies_in_milliseconds_and_catches_all_mutant_classes() {
    // 20 orthogonal narrative booleans (2^20 = 1,048,576 states) + 8-item set (2^8) +
    // 8-lever map (2^8) + hp int[0..3] => >2^38 reachable states!
    // NavMap guards ONLY read: `Key in inv`, `Torch in inv`, `levers[North]`, `levers[South]`, `hp >= 2`.
    // Projected gate product = 2 * 2 * 2 * 2 * 4 = 64 configurations!
    let mut bloat_vars = String::new();
    let mut bloat_actions = String::new();
    for i in 0..20 {
        bloat_vars.push_str(&format!("        lore_{i}: bool = false;\n"));
        bloat_actions.push_str(&format!(
            "    action ToggleLore{i}() {{ requires !lore_{i}; modifies lore_{i}; lore_{i} = true; }}\n"
        ));
    }

    let src = format!(
        r#"
    enum Item {{ Key, Torch, Coin, Scroll, Ring, Map, Gem, Flute }}
    enum Lever {{ North, South, East, West, Up, Down, Inner, Outer }}
    region Entry, Hall, Vault, Crypt;

    state {{
        loc: region = Entry;
        inv: set<Item> = {{}};
        levers: map<Lever, bool> = {{ _: false }};
        hp: int[0..3] = 3;
{bloat_vars}
    }}

    navmap {{
        edge Entry <-> Hall when true;
        edge Hall <-> Vault when ((Key in inv) && levers[North] && hp >= 2);
        edge Hall <-> Crypt when ((Torch in inv) && levers[South]);
    }}

{bloat_actions}
    action PickKey() {{ requires true; modifies inv; inv = inv union {{Key}}; }}
    action PickTorch() {{ requires true; modifies inv; inv = inv union {{Torch}}; }}
    action FlipNorth() {{ requires true; modifies levers; levers[North] = !levers[North]; }}
    action FlipSouth() {{ requires true; modifies levers; levers[South] = !levers[South]; }}
    action TakeHit() {{ requires hp > 0; modifies hp; hp -= 1; }}
    "#
    );

    let prog = compile_src(&src);

    // Faithful host walkability function matching the navmap guards.
    let inv_id = var_id(&prog, "inv") as usize;
    let levers_id = var_id(&prog, "levers") as usize;
    let hp_id = var_id(&prog, "hp") as usize;
    let levers_val_ty = match &prog.vars[levers_id].ty {
        jaquay_ir::IrType::Map { value, .. } => (**value).clone(),
        _ => unreachable!(),
    };

    let faithful_walk = |st: &jaquay_ir::WorldState, from: u16, to: u16| -> bool {
        let Value::Set(inv_mask) = st.vars[inv_id] else {
            return false;
        };
        let Value::Map(levers_packed) = st.vars[levers_id] else {
            return false;
        };
        let Value::Int(hp) = st.vars[hp_id] else {
            return false;
        };
        let has_key = inv_mask.contains(0);
        let has_torch = inv_mask.contains(1);
        let north = prog.map_get(&levers_val_ty, levers_packed, 0) == Value::Bool(true);
        let south = prog.map_get(&levers_val_ty, levers_packed, 1) == Value::Bool(true);
        // Regions: 0=Entry, 1=Hall, 2=Vault, 3=Crypt
        match (from, to) {
            (0, 1) | (1, 0) => true,
            (1, 2) | (2, 1) => has_key && north && hp >= 2,
            (1, 3) | (3, 1) => has_torch && south,
            _ => false,
        }
    };

    // 1. Explicit reachable BFS MUST truncate and fail closed at max_states = 2_000.
    let bfs_err = verify_navmap_reachable_with(&prog, 2_000, &mut |st, f, t| faithful_walk(st, f, t))
        .expect_err("explicit BFS must fail closed on >1M-state world");
    assert!(bfs_err[0].contains("fail-closed"), "{bfs_err:?}");

    // 2. Gate-Abstraction verifies the exact NavMap bijection in milliseconds over 64 projected configs!
    let cov = verify_navmap_gate_abstracted(&prog, 2_000, &mut |st, f, t| faithful_walk(st, f, t))
        .expect("Gate-Abstraction must prove faithful >1M-state world");
    assert_eq!(cov.configurations_checked, 64);
    assert_eq!(cov.states_explored, 64);
    assert_eq!(cov.edge_queries, 64 * 4 * 3);
    match &cov.mode {
        NavMapVerificationMode::GateAbstraction {
            gate_vars,
            gate_product,
        } => {
            assert_eq!(*gate_product, 64);
            assert!(gate_vars.contains(&"inv{Key,Torch}".to_string()), "{gate_vars:?}");
            assert!(gate_vars.contains(&"levers[North,South]".to_string()), "{gate_vars:?}");
            assert!(gate_vars.contains(&"hp".to_string()), "{gate_vars:?}");
        }
        other => panic!("expected GateAbstraction mode, got {other:?}"),
    }

    // 3. Mutant A: stuck-closed Vault gate
    let err_stuck = verify_navmap_gate_abstracted(&prog, 2_000, &mut |st, f, t| {
        if (f, t) == (1, 2) {
            false
        } else {
            faithful_walk(st, f, t)
        }
    })
    .expect_err("must catch stuck-closed Vault gate");
    assert!(
        err_stuck
            .iter()
            .any(|e| e.contains("NavMap mismatch: spec expects Hall -> Vault OPEN")),
        "{err_stuck:?}"
    );

    // 4. Mutant B: illegal Crypt bypass (ignores levers[South])
    let err_bypass = verify_navmap_gate_abstracted(&prog, 2_000, &mut |st, f, t| {
        if (f, t) == (1, 3) {
            let Value::Set(m) = st.vars[inv_id] else { return false; };
            m.contains(1) // forgot `&& south`!
        } else {
            faithful_walk(st, f, t)
        }
    })
    .expect_err("must catch illegal Crypt bypass");
    assert!(
        err_bypass
            .iter()
            .any(|e| e.contains("NavMap bypass: spec expects Hall -> Crypt CLOSED")),
        "{err_bypass:?}"
    );

    // 5. Mutant C: obstructed open doorway Entry -> Hall
    let err_blocked = verify_navmap_gate_abstracted(&prog, 2_000, &mut |st, f, t| {
        if (f, t) == (0, 1) {
            false
        } else {
            faithful_walk(st, f, t)
        }
    })
    .expect_err("must catch obstructed open doorway");
    assert!(
        err_blocked
            .iter()
            .any(|e| e.contains("NavMap mismatch: spec expects Entry -> Hall OPEN")),
        "{err_blocked:?}"
    );
}

#[test]
fn constant_key_projection_promotes_conservatively_on_whole_set_or_quantifier() {
    // Guard uses `card(inv) >= 1` and `forall l in Lever :: levers[l]` -> BOTH must promote to Full!
    let src = r#"
    enum Item { A, B, C }
    enum Lever { L1, L2 }
    region R0, R1;
    state {
        loc: region = R0;
        inv: set<Item> = {};
        levers: map<Lever, bool> = { _: false };
    }
    navmap {
        edge R0 <-> R1 when ((A in inv) && card(inv) >= 1 && (forall l in Lever :: levers[l]));
    }
    "#;
    let prog = compile_src(src);
    let plan = extract_nav_gate_plan(&prog, &[], DEFAULT_MAX_GATE_CONFIGS).expect("plan");
    assert_eq!(plan.deps.get(&var_id(&prog, "inv")), Some(&NavGateVarDep::Full));
    assert_eq!(plan.deps.get(&var_id(&prog, "levers")), Some(&NavGateVarDep::Full));
    // 2^3 * 2^2 = 32
    assert_eq!(plan.gate_product, 32);
}

#[test]
fn extra_dep_vars_catches_host_side_extra_dependency_and_rejects_invalid_var_id() {
    let src = r#"
    region A, B;
    state {
        loc: region = A;
        gate: bool = false;
        secret_flag: bool = false;
    }
    navmap {
        edge A <-> B when gate;
    }
    action FlipGate() { requires true; modifies gate; gate = !gate; }
    action FlipSecret() { requires true; modifies secret_flag; secret_flag = !secret_flag; }
    "#;
    let prog = compile_src(src);
    let gate_vid = var_id(&prog, "gate") as usize;
    let secret_vid = var_id(&prog, "secret_flag");

    // Buggy host: closes A->B whenever `secret_flag == true`, even though spec only checks `gate`!
    let mut buggy_host = |st: &jaquay_ir::WorldState, from: u16, to: u16| -> bool {
        if (from, to) == (0, 1) || (from, to) == (1, 0) {
            st.vars[gate_vid] == Value::Bool(true)
                && st.vars[secret_vid as usize] == Value::Bool(false)
        } else {
            false
        }
    };

    // When the host declares its extra dependency `secret_vid`, Gate-Abstraction catches the bug!
    let err = verify_navmap_gate_abstracted_with(
        &prog,
        DEFAULT_MAX_STATES,
        DEFAULT_MAX_GATE_CONFIGS,
        &[secret_vid],
        &mut buggy_host,
    )
    .expect_err("declaring extra_dep_vars must catch host bug depending on secret_flag");
    assert!(
        err.iter()
            .any(|e| e.contains("NavMap mismatch: spec expects A -> B OPEN")),
        "{err:?}"
    );

    // Invalid extra var id fails closed with a clear error.
    let bad_id = verify_navmap_gate_abstracted_with(
        &prog,
        DEFAULT_MAX_STATES,
        DEFAULT_MAX_GATE_CONFIGS,
        &[999],
        &mut buggy_host,
    )
    .expect_err("invalid extra var id must fail closed");
    assert!(bad_id[0].contains("out of range"), "{bad_id:?}");
}

#[test]
fn non_local_guard_and_cap_overflow_fall_back_transparently_to_explicit_bfs() {
    // 1. Non-local guard (`visited(Intro)`) -> falls back transparently to ExplicitReachableBfs.
    let non_local_src = r#"
    region A, B;
    state {
        loc: region = A;
    }
    navmap {
        edge A <-> B when visited(Intro);
    }
    title: Intro
    location: A
    ---
    Guide: Go right ahead.
    ===
    "#;
    let prog1 = compile_src(non_local_src);
    assert_eq!(
        extract_nav_gate_plan(&prog1, &[], DEFAULT_MAX_GATE_CONFIGS),
        Err(NavGateFallbackReason::NonLocalGuard("Visited"))
    );
    let cov1 = verify_navmap_gate_abstracted(&prog1, DEFAULT_MAX_STATES, &mut |st, f, t| {
        let adj = open_nav_adjacency(&prog1, st).unwrap();
        adj[f as usize].contains(t as u32)
    })
    .expect("non-local guard should transparently fall back to explicit BFS and pass");
    assert_eq!(cov1.mode, NavMapVerificationMode::ExplicitReachableBfs);

    // 2. Cap overflow (`max_gate_configs = 2` for a 4-config gate product) -> falls back to BFS.
    let cap_src = r#"
    region A, B;
    state {
        loc: region = A;
        x: bool = false;
        y: bool = false;
    }
    navmap {
        edge A <-> B when (x && y);
    }
    action SetX() { requires !x; modifies x; x = true; }
    action SetY() { requires !y; modifies y; y = true; }
    "#;
    let prog2 = compile_src(cap_src);
    assert_eq!(
        extract_nav_gate_plan(&prog2, &[], 2),
        Err(NavGateFallbackReason::ExceedsCap { product: 4, cap: 2 })
    );
    let cov2 = verify_navmap_gate_abstracted_with(&prog2, DEFAULT_MAX_STATES, 2, &[], &mut |st, f, t| {
        let adj = open_nav_adjacency(&prog2, st).unwrap();
        adj[f as usize].contains(t as u32)
    })
    .expect("cap overflow should transparently fall back to explicit BFS and pass");
    assert_eq!(cov2.mode, NavMapVerificationMode::ExplicitReachableBfs);
}

#[test]
fn real_example_specs_verify_via_gate_abstraction_with_tiny_gate_products() {
    for (path, max_expected_product) in [
        ("../../examples/mini_jaquays/dungeon.jaq", 16usize),
        ("../../examples/clockwork_tower/tower.jaq", 128usize),
        ("../../examples/sunken_reliquary/reliquary.jaq", 64usize),
    ] {
        let full = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(path);
        let src = std::fs::read_to_string(&full).expect("read example");
        let prog = compile_src(&src);
        let cov = verify_navmap_gate_abstracted(&prog, DEFAULT_MAX_STATES, &mut |st, f, t| {
            let adj = open_nav_adjacency(&prog, st).unwrap();
            adj[f as usize].contains(t as u32)
        })
        .unwrap_or_else(|e| panic!("Gate-Abstraction failed on {path}: {e:?}"));
        match cov.mode {
            NavMapVerificationMode::GateAbstraction { gate_product, .. } => {
                assert!(
                    gate_product <= max_expected_product,
                    "{path}: expected gate_product <= {max_expected_product}, got {gate_product}"
                );
            }
            other => panic!("{path}: expected GateAbstraction mode, got {other:?}"),
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    /// Differential oracle: across random 4-region worlds with scalar, constant-key map,
    /// constant-element set guards, orthogonal bloat vars, and random navmesh mutants:
    /// 1. Whenever Gate-Abstraction returns `Ok`, explicit BFS MUST also return `Ok` (0 false passes).
    /// 2. Whenever explicit BFS catches a reachable mismatch on `(from, to)`, Gate-Abstraction MUST
    ///    also return `Err` catching that exact edge & direction (0 missed bugs).
    #[test]
    fn proptest_gate_abstraction_sound_over_approximation_vs_explicit_bfs(
        init_flag in any::<bool>(),
        init_k in 0i64..=2,
        guard_mode in 0u8..4u8,
        mutant_mode in 0u8..4u8, // 0=faithful, 1=stuck closed R1->R2, 2=bypass R1->R3, 3=blocked R0->R1
    ) {
        let guard_12 = match guard_mode {
            0 => "(flag && (Key in bag))",
            1 => "(switches[S0] && k >= 1)",
            2 => "((Key in bag) && switches[S1])",
            _ => "(flag || (k == 2 && switches[S0]))",
        };
        let src = format!(
            r#"
            enum Item {{ Key, Coin, Dust }}
            enum Switch {{ S0, S1, S2 }}
            region R0, R1, R2, R3;
            state {{
                loc: region = R0;
                flag: bool = {init_flag};
                k: int[0..2] = {init_k};
                bag: set<Item> = {{}};
                switches: map<Switch, bool> = {{ _: false }};
                bloat: bool = false;
            }}
            navmap {{
                edge R0 <-> R1 when true;
                edge R1 <-> R2 when {guard_12};
                edge R1 <-> R3 when (switches[S0] && (Key in bag));
            }}
            action FlipFlag() {{ requires true; modifies flag; flag = !flag; }}
            action BumpK() {{ requires k < 2; modifies k; k += 1; }}
            action GetKey() {{ requires true; modifies bag; bag = bag union {{Key}}; }}
            action FlipS0() {{ requires true; modifies switches; switches[S0] = !switches[S0]; }}
            action FlipS1() {{ requires true; modifies switches; switches[S1] = !switches[S1]; }}
            action FlipBloat() {{ requires true; modifies bloat; bloat = !bloat; }}
            "#
        );
        let prog = compile_src(&src);

        let mut host_walk = |st: &jaquay_ir::WorldState, f: u16, t: u16| -> bool {
            let adj = open_nav_adjacency(&prog, st).unwrap();
            let base = adj[f as usize].contains(t as u32);
            match mutant_mode {
                1 if (f, t) == (1, 2) => false,
                2 if (f, t) == (1, 3) => true,
                3 if (f, t) == (0, 1) => false,
                _ => base,
            }
        };

        let ga = verify_navmap_gate_abstracted(&prog, DEFAULT_MAX_STATES, &mut host_walk);
        let bfs = verify_navmap_reachable_with(&prog, DEFAULT_MAX_STATES, &mut host_walk);

        // Soundness invariant I-GA1: Gate-Abstraction PASS => Explicit BFS PASS!
        if let Ok(ref cov) = ga {
            let is_ga = matches!(cov.mode, NavMapVerificationMode::GateAbstraction { .. });
            prop_assert!(is_ga, "expected GateAbstraction mode, got {:?}", cov.mode);
            prop_assert!(
                bfs.is_ok(),
                "SOUNDNESS VIOLATION: Gate-Abstraction passed but explicit BFS failed: {:?}",
                bfs
            );
        }
        // Completeness of bug detection: any reachable BFS failure MUST be caught by Gate-Abstraction!
        if let Err(ref bfs_errs) = bfs {
            let ga_errs = ga.expect_err("Gate-Abstraction MUST catch every reachable BFS mismatch");
            for be in bfs_errs {
                let prefix = be.split('[').next().unwrap().trim();
                prop_assert!(
                    ga_errs.iter().any(|ge| ge.starts_with(prefix)),
                    "Gate-Abstraction missed BFS mismatch prefix '{prefix}': ga={ga_errs:?}"
                );
            }
        }
    }
}
