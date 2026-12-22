//! Adversarial >64-element boundary tests for Stage 1 (`BitSet256` ceiling lift):
//! - Spec A: 80 scalarized state variables (via records) — verifies compilation, frame checking on
//!   var #75, explicit BFS, POR, and ROBBD symbolic checking above the old 64-var ceiling.
//! - Spec B: 72 regions + `set<Region>` — verifies NavMap adjacency, `can_reach(R71)`, `reachable(R0, R71)`,
//!   and explicit BFS reaching `R71` above the old 64-region ceiling.
//! - Spec C: 72 dialogue nodes — verifies `visited(Node71)` tracking above the old 64-node ceiling.
//! - Spec D: >256 elements (257 regions / 257 vars / 257 nodes) fail closed with `CompileError`.

use jaquay_checker::{
    CheckConfig, CheckOptions, SymbolicConfig, Verdict, check_program, check_program_symbolic,
    check_program_with_options,
};
use jaquay_ir::{compile_program, nav_reachable_mask, open_nav_adjacency};
use jaquay_lang::parse_program;

#[test]
fn eighty_scalarized_vars_compile_check_por_and_symbolic() {
    // 20 records * 4 bool fields = 80 scalarized state variables (vars 64..79 live in word 1!)
    let mut src = String::from("record Quad { a: bool, b: bool, c: bool, d: bool }\nstate {\n");
    for i in 0..20 {
        src.push_str(&format!(
            "    r{i}: Quad = Quad {{ a: false, b: false, c: false, d: false }};\n"
        ));
    }
    src.push_str("}\n");
    src.push_str(
        r#"
action FlipTail() {
    requires !r19.d;
    modifies r19;
    r19.d = true;
}

action FlipHead() {
    requires !r0.a;
    modifies r0;
    r0.a = true;
}

invariant HeadOrTailSafe: !(r0.a && r19.b);
reachable CanSetVar79: r19.d && r0.a;
"#,
    );

    let ast = parse_program(&src).expect("parse 80-var spec");
    let ir = compile_program(&ast).expect("compile 80-var spec");
    assert_eq!(ir.vars.len(), 80);

    // Explicit BFS
    let rep = check_program(&ir, CheckConfig::default());
    assert!(rep.overall_pass, "explicit check failed: {rep:#?}");
    assert_eq!(rep.states_explored, 4);

    // POR (uses BitSet256 read/write masks across word 1!)
    let por_rep = check_program_with_options(
        &ir,
        CheckOptions {
            use_por: true,
            ..CheckOptions::default()
        },
    );
    assert!(por_rep.overall_pass, "POR check failed: {por_rep:#?}");

    // Symbolic ROBBD (uses BitSet256 modifies_mask across word 1!)
    let sym = check_program_symbolic(&ir, SymbolicConfig::default())
        .expect("ROBBD symbolic check must support 80 scalarized vars");
    assert!(sym.overall_pass, "symbolic check failed: {sym:#?}");

    // Negative frame-check test: mutating r19.d (var_id = 79) without `modifies r19` MUST fail!
    let bad_src = src.replace("modifies r19;", "modifies r0;");
    let bad_ast = parse_program(&bad_src).expect("parse bad frame spec");
    let err = compile_program(&bad_ast).expect_err("undeclared mutation of var #79 must be rejected");
    assert!(err.to_string().contains("modifies"), "unexpected err: {err}");
}

#[test]
fn seventy_two_regions_and_region_set_work_end_to_end() {
    let mut src = String::from("region ");
    for i in 0..72 {
        if i > 0 {
            src.push_str(", ");
        }
        src.push_str(&format!("R{i}"));
    }
    src.push_str(";\nstate {\n    loc: region = R0;\n    marks: set<region> = {R0, R71};\n}\n");
    src.push_str("navmap {\n");
    for i in 0..71 {
        src.push_str(&format!("    edge R{i} -> R{};\n", i + 1));
    }
    src.push_str("}\n");
    src.push_str(
        r#"
invariant EndpointsMarked: (R0 in marks) && (R71 in marks) && card(marks) == 2;
invariant StartCanReachEnd: reachable(R0, R71);
reachable ReachR71: at(R71);
"#,
    );

    let ast = parse_program(&src).expect("parse 72-region spec");
    let ir = compile_program(&ast).expect("compile 72-region spec");
    assert_eq!(ir.regions.len(), 72);

    let adj = open_nav_adjacency(&ir, &ir.initial_state()).expect("open_nav_adjacency");
    let reached = nav_reachable_mask(0, &adj);
    assert!(reached.contains(71), "R71 must be reachable from R0");
    assert_eq!(reached.count_ones(), 72);

    let rep = check_program(&ir, CheckConfig::default());
    assert!(rep.overall_pass, "72-region check failed: {rep:#?}");
    assert_eq!(rep.states_explored, 72);
}

#[test]
fn seventy_two_dialogue_nodes_track_visited_above_64() {
    let mut src = String::from("region Hub;\nstate { loc: region = Hub; }\n");
    src.push_str("reachable VisitedTailNode: visited(Node71);\n");
    src.push_str("ctl CanVisitTail: EF visited(Node71);\n\n");

    // Node0 is location-bound to Hub and jumps linearly through Node1 .. Node71.
    for i in 0..72 {
        src.push_str(&format!("title: Node{i}\n"));
        if i == 0 {
            src.push_str("location: Hub\n");
        }
        src.push_str("---\n");
        if i < 71 {
            src.push_str(&format!("<<jump Node{}>>\n", i + 1));
        } else {
            src.push_str("Narrator: Reached the 72nd dialogue node.\n");
            src.push_str("<<stop>>\n");
        }
        src.push_str("===\n");
    }

    let ast = parse_program(&src).expect("parse 72-node spec");
    let ir = compile_program(&ast).expect("compile 72-node spec");
    assert_eq!(ir.nodes.len(), 72);
    assert!(ir.nodes[71].tracks_visited);

    let rep = check_program(&ir, CheckConfig::default());
    assert!(rep.overall_pass, "72-node check failed: {rep:#?}");
    assert!(rep.unreachable_nodes.is_empty());
    assert!(
        rep.properties
            .iter()
            .all(|p| p.verdict == Verdict::Pass)
    );
}

#[test]
fn over_256_regions_vars_or_nodes_fail_closed_at_compile_time() {
    // 257 regions
    let mut r_src = String::from("region ");
    for i in 0..257 {
        if i > 0 {
            r_src.push_str(", ");
        }
        r_src.push_str(&format!("R{i}"));
    }
    r_src.push_str(";\n");
    let r_err = compile_program(&parse_program(&r_src).unwrap()).unwrap_err();
    assert!(r_err.to_string().contains("256"), "unexpected err: {r_err}");

    // 257 state vars
    let mut v_src = String::from("state {\n");
    for i in 0..257 {
        v_src.push_str(&format!("    v{i}: bool = false;\n"));
    }
    v_src.push_str("}\n");
    let v_err = compile_program(&parse_program(&v_src).unwrap()).unwrap_err();
    assert!(v_err.to_string().contains("256"), "unexpected err: {v_err}");

    // 257 dialogue nodes
    let mut n_src = String::from("region Hub;\nstate { loc: Region = Hub; }\n");
    for i in 0..257 {
        n_src.push_str(&format!("title: N{i}\n---\n<<stop>>\n===\n"));
    }
    let n_err = compile_program(&parse_program(&n_src).unwrap()).unwrap_err();
    assert!(n_err.to_string().contains("256"), "unexpected err: {n_err}");
}
