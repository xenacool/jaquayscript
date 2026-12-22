//! Regression oracle for Issue #35:
//! - `program_fingerprint` must be invariant to relative vs. absolute invocation paths,
//!   cross-machine checkouts, and comment/whitespace line shifts across all diagnostic-bearing
//!   IR structs (`tags`, `actors`, `interjections`, `phases`, `passive_checks`, `builds`,
//!   `chains`, and `requires` clauses).
//! - `jaquay-codegen`'s `EMBEDDED_IR_JSON` must never leak machine-specific or CWD-relative
//!   `source_file` paths and must match `program_fingerprint` of disk-compiled programs.
//! - Saves created from relative-path, absolute-path, and embedded-IR builds must cross-load
//!   losslessly while still rejecting semantically different programs (non-vacuity).

use jaquay_codegen::generate_rust_module;
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::parse_program_file;
use jaquay_runtime::{load_state_json, program_fingerprint, save_state_json};
use std::path::{Component, Path, PathBuf};

/// Computes a genuine relative path from `base` to `target` without changing process CWD.
fn relative_path_from(base: &Path, target: &Path) -> PathBuf {
    let base_c: Vec<Component<'_>> = base.components().collect();
    let target_c: Vec<Component<'_>> = target.components().collect();
    let mut common = 0usize;
    while common < base_c.len() && common < target_c.len() && base_c[common] == target_c[common] {
        common += 1;
    }
    let mut rel = PathBuf::new();
    for _ in common..base_c.len() {
        rel.push("..");
    }
    for comp in &target_c[common..] {
        rel.push(comp.as_os_str());
    }
    rel
}

/// Extracts the string literal value of `const EMBEDDED_IR_JSON: &str = "...";` from generated Rust.
fn extract_embedded_ir_json(rust_src: &str) -> String {
    let marker = "const EMBEDDED_IR_JSON: &str = ";
    let start = rust_src
        .find(marker)
        .expect("generated module contains EMBEDDED_IR_JSON")
        + marker.len();
    let rest = &rust_src[start..];
    let end = rest
        .find(";\n")
        .expect("EMBEDDED_IR_JSON terminated by ';\\n'");
    let literal = &rest[..end];
    serde_json::from_str::<String>(literal).expect("valid Rust/JSON string literal")
}

#[test]
fn relative_vs_absolute_paths_preserve_fingerprint_cross_load_saves_and_strip_embedded_ir() {
    let unique = format!("jaquay_issue35_fp_{}", std::process::id());
    let root = std::env::temp_dir().join(&unique);
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(&root).unwrap();

    let inc_src = r#"
interject: Scout
at: GateSlot
when: phase_act >= Night
---
Scout: Watch the ridge line!
===
"#;
    let main_src = r#"
include "companion_hook.jaq";

region Gate, Keep;

state {
    loc: region = Gate;
    wit: int[1..5] = 2;
    opened: bool = false;
}

phase phase_act { Dusk, Night };

actor Scout {
    home: Gate;
    status: Alive;
    companion: true;
    in_party: true;
}

build Scholar { wit = 4 };
build Guard { wit = 2 };

tag GateOpened = opened;

navmap {
    edge Gate <-> Keep when opened;
}

action AdvanceNight() {
    requires phase_act == Dusk;
    modifies phase_act;
    phase_act = Night;
}

action OpenGate() {
    requires !opened && alive(Scout);
    modifies opened;
    opened = true;
}

title: GateWatch
location: Gate
requires: !opened
modifies: wit
---
<<antipassive WitVoice when wit <= 2>>
Wit: Hard to read the markings.
<<endantipassive>>
<<passive WitVoice when wit >= 4>>
Wit: Classic masonry sigils.
<<endpassive>>
<<interject_slot GateSlot max 1>>
-> Study markings
    <<set wit +|= 2>>
===

chain WitArc: antipassive(WitVoice) -> passive(WitVoice);
"#;

    let inc_path = root.join("companion_hook.jaq");
    let main_abs = root.join("campaign.jaq");
    std::fs::write(&inc_path, inc_src).unwrap();
    std::fs::write(&main_abs, main_src).unwrap();

    // Also create a comment/whitespace-shifted copy with identical operational semantics.
    let shifted_abs = root.join("campaign_shifted.jaq");
    std::fs::write(
        &shifted_abs,
        format!("// extra header comment 1\n// extra header comment 2\n\n\n{main_src}"),
    )
    .unwrap();

    // Also create a semantically mutated copy (non-vacuity check).
    let mutated_abs = root.join("campaign_mutated.jaq");
    std::fs::write(
        &mutated_abs,
        main_src.replace("tag GateOpened = opened;", "tag GateOpened = !opened;"),
    )
    .unwrap();

    let cwd = std::fs::canonicalize(std::env::current_dir().unwrap()).unwrap();
    let canon_abs = std::fs::canonicalize(&main_abs).unwrap();
    let rel_path = relative_path_from(&cwd, &canon_abs);
    assert!(
        rel_path.is_relative(),
        "expected relative path, got {}",
        rel_path.display()
    );
    assert!(
        canon_abs.is_absolute(),
        "expected absolute path, got {}",
        canon_abs.display()
    );

    let prog_abs = compile_program(&parse_program_file(&canon_abs).unwrap()).unwrap();
    let prog_rel = compile_program(&parse_program_file(&rel_path).unwrap()).unwrap();
    let prog_shifted = compile_program(&parse_program_file(&shifted_abs).unwrap()).unwrap();
    let prog_mutated = compile_program(&parse_program_file(&mutated_abs).unwrap()).unwrap();

    // Verify the test actually populates different raw `source_file` strings across all structs
    // (confirming the pre-fix bug is genuinely exercised!).
    assert_ne!(prog_abs.tags[0].source_file, prog_rel.tags[0].source_file);
    assert_ne!(prog_abs.actors[0].source_file, prog_rel.actors[0].source_file);
    assert_ne!(
        prog_abs.interjections[0].source_file,
        prog_rel.interjections[0].source_file
    );
    assert_ne!(prog_abs.phases[0].source_file, prog_rel.phases[0].source_file);
    assert_ne!(prog_abs.builds[0].source_file, prog_rel.builds[0].source_file);
    assert_ne!(prog_abs.chains[0].source_file, prog_rel.chains[0].source_file);
    assert_ne!(prog_abs.tags[0].line, prog_shifted.tags[0].line);

    // 1. Fingerprints MUST match identically across relative, absolute, and comment-shifted builds!
    let fp_abs = program_fingerprint(&prog_abs);
    let fp_rel = program_fingerprint(&prog_rel);
    let fp_shifted = program_fingerprint(&prog_shifted);
    let fp_mutated = program_fingerprint(&prog_mutated);

    assert_eq!(fp_rel, fp_abs, "relative vs absolute fingerprint mismatch");
    assert_eq!(fp_rel, fp_shifted, "line-shifted fingerprint mismatch");
    assert_ne!(
        fp_rel, fp_mutated,
        "semantically mutated program must produce a distinct fingerprint"
    );

    // 2. Saves cross-load cleanly across relative, absolute, and shifted compilations.
    let st = prog_rel.initial_state();
    let save_from_rel = save_state_json(&prog_rel, &st);
    let loaded_on_abs =
        load_state_json(&prog_abs, &save_from_rel).expect("save from relative loads on absolute");
    assert_eq!(loaded_on_abs, st);
    let loaded_on_shifted = load_state_json(&prog_shifted, &save_from_rel)
        .expect("save from relative loads on line-shifted build");
    assert_eq!(loaded_on_shifted, st);
    assert!(
        load_state_json(&prog_mutated, &save_from_rel).is_err(),
        "save must still reject semantically mutated program"
    );

    // 3. `jaquay-codegen` output MUST be byte-identical between relative & absolute paths,
    //    MUST NOT leak any filesystem path into `EMBEDDED_IR_JSON`, and its deserialized IR
    //    MUST match `program_fingerprint` and cross-load saves!
    let rs_rel = generate_rust_module(&prog_rel);
    let rs_abs = generate_rust_module(&prog_abs);
    assert_eq!(
        rs_rel, rs_abs,
        "generated Rust module must be byte-identical regardless of relative vs absolute path"
    );
    let embedded_json = extract_embedded_ir_json(&rs_abs);
    assert!(
        !embedded_json.contains(&unique),
        "EMBEDDED_IR_JSON leaked temp checkout directory path!"
    );
    assert!(
        !embedded_json.contains("campaign.jaq") && !embedded_json.contains("companion_hook.jaq"),
        "EMBEDDED_IR_JSON leaked source_file path!"
    );
    assert!(
        !embedded_json.contains("\"source_file\""),
        "EMBEDDED_IR_JSON must omit all diagnostic source_file keys"
    );

    let embedded_prog: CompiledProgram =
        serde_json::from_str(&embedded_json).expect("EMBEDDED_IR_JSON deserializes cleanly");
    assert_eq!(program_fingerprint(&embedded_prog), fp_abs);
    assert_eq!(
        load_state_json(&embedded_prog, &save_from_rel).expect("embedded IR loads disk save"),
        st
    );

    let _ = std::fs::remove_dir_all(&root);
}
