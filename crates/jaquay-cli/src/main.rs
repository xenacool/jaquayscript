mod cmd;
mod export_smv;
mod graph;
mod lsp;
mod nav_diff;
mod sim;
mod strings;

pub(crate) use cmd::compile_cli_bool_expr;

use jaquay_ir::compile_program;
use jaquay_lang::parse_program_file;
use std::env;
use std::path::Path;
use std::process::ExitCode;

fn print_usage() {
    eprintln!("jaquay — Formally Verified Dialogue & World-Action Authoring Language");
    eprintln!();
    eprintln!("USAGE:");
    eprintln!("  jaquay check <file.jaq> [--max-states <N>] [--por] [--no-symmetry]");
    eprintln!("                          [--symbolic] [--max-bdd-nodes <N>]");
    eprintln!("                          [--slice <Name> | --all-slices]");
    eprintln!("                          [--audit-failsafes] [--audit-phases] [--audit-clocks]");
    eprintln!("                          [--guided] [--astar-weight <W>]");
    eprintln!("                          [--fuzz-on-bounded <steps>] [--emit-cert <path.json>] [--json]");
    eprintln!("  jaquay check-zones <z1.jaq> <z2.jaq> [...] [--max-states <N>]");
    eprintln!("                     [--lint-diversity] [--similarity-threshold <F>] [--strict] [--json]");
    eprintln!("  jaquay matrix <file.jaq> --vars v1,v2,... [--at-node <Node>] [--when <expr>]");
    eprintln!("                           [--symbolic] [--max-states <N>] [--max-bdd-nodes <N>] [--json]");
    eprintln!("  jaquay stats <file.jaq> [--policy uniform|no-backtrack] [--vars v1,v2,...]");
    eprintln!("                          [--when <expr>] [--target <expr>] [--max-states <N>] [--eps <E>]");
    eprintln!("                          [--coverage] [--top-k <K>] [--emit-cert <path.json>]");
    eprintln!("                          [--smc | --smc-on-bounded] [--samples <N>] [--max-steps <K>]");
    eprintln!("                          [--alpha <A>] [--seed <S>] [--half-width <W>] [--json]");
    eprintln!("  jaquay blindspots <file.jaq> [--policy uniform|no-backtrack] [--when <expr>]");
    eprintln!("                               [--vars v1,v2,...] [--top-k <K>] [--max-states <N>]");
    eprintln!("                               [--eps <E>] [--strict-consequences] [--emit-cert <path.json>] [--json]");
    eprintln!("  jaquay tags <file.jaq> [--policy uniform|no-backtrack] [--max-states <N>]");
    eprintln!("                         [--eps <E>] [--json]");
    eprintln!("  jaquay builds <file.jaq> [--ending <expr>] [--symbolic] [--max-states <N>]");
    eprintln!("                           [--max-bdd-nodes <N>] [--json]");
    eprintln!("  jaquay budget <file.jaq> [--axes v1,v2,...] [--policy uniform|no-backtrack]");
    eprintln!("                           [--max-states <N>] [--eps <E>] [--strict] [--json]");
    eprintln!("  jaquay runs <file.jaq> [--targets t1,t2,...] [--max-states <N>] [--json]");
    eprintln!("  jaquay economy <file.jaq> [--resources v1,v2,...] [--targets t1,t2,...]");
    eprintln!("                            [--key-items k1,k2,...] [--loadouts s1,s2,...]");
    eprintln!("                            [--max-states <N>] [--strict] [--json]");
    eprintln!("  jaquay investigate <file.jaq> [--min-paths <K>] [--clues v1,v2,...]");
    eprintln!("                                [--respawn-var <v>] [--max-states <N>] [--json]");
    eprintln!("  jaquay verify-cert <cert.json> [--backend lean|rust|both] [--oracle <path>]");
    eprintln!("                                 [--timeout <secs>] [--json]");
    eprintln!("  jaquay fuzz <file.jaq> [--steps <N>] [--restarts <K>] [--seed <S>] [--json]");
    eprintln!("  jaquay export <file.jaq> --format smv|cubes|ndjson [--vars v1,v2,...]");
    eprintln!("                           [--at-node <Node>] [--when <expr>] [--symbolic]");
    eprintln!("                           [--policy uniform|no-backtrack] [--max-states <N>]");
    eprintln!("                           [--max-bdd-nodes <N>] [--max-cubes <N>] [--max-classes <N>]");
    eprintln!("                           [--eps <E>] [--smc-on-bounded] [--samples <N>] [--seed <S>]");
    eprintln!("                           [--json] [--out <path>]");
    eprintln!("  jaquay codegen <file.jaq> [--out <path.rs>]");
    eprintln!("  jaquay navmap <file.jaq> [--lint-topology] [--goal <Region>] [--strict]");
    eprintln!("                           [--json] [--max-states <N>]");
    eprintln!("  jaquay nav-diff <file.jaq> <engine_navmap.json> [--json]");
    eprintln!("  jaquay strings <file.jaq> [--format csv|json] [--check-ids]");
    eprintln!("  jaquay graph <file.jaq> [--format mermaid|dot|html|svg] [--highlight-failure <Property>]");
    eprintln!("                          [--vars v1,v2,...] [--policy uniform|no-backtrack]");
    eprintln!("                          [--when <expr>] [--eps <E>] [--max-states <N>] [--out <path>]");
    eprintln!("  jaquay lsp [--max-states <N>]");
    eprintln!("  jaquay sim <file.jaq> [--script \"cmd1; cmd2; ...\"] [--script-file <path>]");
    eprintln!("                        [--replay-failure <PropertyName>] [--max-states <N>]");
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.get(1).map(|s| s.as_str()) == Some("lsp") {
        return lsp::run_lsp(&args[2..]);
    }
    if args.get(1).map(|s| s.as_str()) == Some("check-zones") {
        return cmd::check::run_check_zones(&args[2..]);
    }
    if args.get(1).map(|s| s.as_str()) == Some("verify-cert") {
        return cmd::cert::run_verify_cert(&args[2..]);
    }
    if args.len() < 3 {
        print_usage();
        return ExitCode::from(2);
    }

    // Allow flags before or after `<file.jaq>` (e.g., `jaquay check --symbolic foo.jaq`).
    let args = {
        let mut normalized = args;
        if normalized[2].starts_with('-') && normalized[1] != "nav-diff" {
            let value_flags = [
                "--max-states",
                "--max-bdd-nodes",
                "--max-cubes",
                "--max-classes",
                "--slice",
                "--astar-weight",
                "--fuzz-on-bounded",
                "--vars",
                "--at-node",
                "--when",
                "--target",
                "--ending",
                "--policy",
                "--eps",
                "--top-k",
                "--samples",
                "--max-steps",
                "--alpha",
                "--half-width",
                "--steps",
                "--restarts",
                "--seed",
                "--format",
                "--out",
                "--highlight-failure",
                "--script",
                "--script-file",
                "--replay-failure",
                "--emit-cert",
                "--goal",
                "--similarity-threshold",
                "--axes",
                "--targets",
                "--resources",
                "--key-items",
                "--loadouts",
                "--min-paths",
                "--clues",
                "--respawn-var",
            ];
            let mut idx = 2usize;
            let mut pos_idx = None;
            while idx < normalized.len() {
                if !normalized[idx].starts_with('-') {
                    pos_idx = Some(idx);
                    break;
                }
                if value_flags.contains(&normalized[idx].as_str()) {
                    idx += 2;
                } else {
                    idx += 1;
                }
            }
            if let Some(p) = pos_idx {
                let file_arg = normalized.remove(p);
                normalized.insert(2, file_arg);
            }
        }
        normalized
    };
    let cmd = args[1].as_str();
    let path = &args[2];
    let ast = match parse_program_file(Path::new(path)) {
        Ok(p) => p,
        Err(e) => {
            eprintln!("parse error in '{path}': {e}");
            return ExitCode::from(1);
        }
    };
    let compiled = match compile_program(&ast) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("compile error in '{path}': {e}");
            return ExitCode::from(1);
        }
    };

    let flags = &args[3..];
    match cmd {
        "check" => cmd::check::run_check(&compiled, path, flags),
        "matrix" => cmd::matrix::run_matrix(&ast, &compiled, path, flags),
        "stats" => cmd::stats::run_stats(&ast, &compiled, path, flags),
        "blindspots" => cmd::blindspots::run_blindspots(&ast, &compiled, path, flags),
        "tags" => cmd::tags::run_tags(&compiled, path, flags),
        "builds" => cmd::builds::run_builds(&ast, &compiled, path, flags),
        "budget" => cmd::budget::run_budget(&compiled, path, flags),
        "runs" => cmd::runs::run_runs(&ast, &compiled, path, flags),
        "economy" => cmd::economy::run_economy(&ast, &compiled, path, flags),
        "investigate" => cmd::investigate::run_investigate(&compiled, path, flags),
        "codegen" => cmd::misc::run_codegen(&compiled, flags),
        "fuzz" => cmd::misc::run_fuzz(&compiled, path, flags),
        "navmap" => cmd::misc::run_navmap(&compiled, path, flags),
        "export" => cmd::export::run_export(&ast, &compiled, path, flags),
        "nav-diff" => nav_diff::run_nav_diff(&compiled, path, flags),
        "strings" => strings::run_strings(&compiled, path, flags),
        "graph" => graph::run_graph(&ast, &compiled, path, flags),
        "sim" => cmd::misc::run_sim(&compiled, path, flags),
        _ => {
            print_usage();
            ExitCode::from(2)
        }
    }
}
