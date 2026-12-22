pub mod blindspots;
pub mod budget;
pub mod builds;
pub mod cert;
pub mod check;
pub mod economy;
pub mod export;
pub mod investigate;
pub mod matrix;
pub mod misc;
pub mod runs;
pub mod stats;
pub mod tags;

use jaquay_checker::{CertificateBundle, Verdict};
use jaquay_ir::compile_program;
use jaquay_lang::parse_program;
use std::fs;

pub(crate) fn compile_cli_bool_expr(
    ast: &jaquay_lang::Program,
    flag_name: &str,
    expr_src: &str,
) -> Result<jaquay_ir::IrExpr, String> {
    let synth_src = format!("invariant __cli_expr: {expr_src};");
    let synth_ast = parse_program(&synth_src)
        .map_err(|e| format!("invalid `{flag_name}` expression '{expr_src}': {e}"))?;
    let mut ast_with_expr = ast.clone();
    ast_with_expr.properties.extend(synth_ast.properties);
    let c = compile_program(&ast_with_expr)
        .map_err(|e| format!("invalid `{flag_name}` expression '{expr_src}': {e}"))?;
    match c.properties.last() {
        Some(jaquay_ir::IrProperty::Invariant { expr, .. }) => Ok(expr.clone()),
        _ => Err(format!("invalid `{flag_name}` expression '{expr_src}'")),
    }
}

pub(crate) fn print_property(p: &jaquay_checker::PropertyReport) {
    let badge = match p.verdict {
        Verdict::Pass => "[PASS]",
        Verdict::Fail => "[FAIL]",
        Verdict::BoundedUnknown => "[BOUNDED/UNKNOWN]",
        Verdict::UnsupportedInSlice => "[UNSUPPORTED/SLICE]",
        Verdict::UnsupportedInSymbolic => "[UNSUPPORTED/SYMBOLIC]",
    };
    println!("{badge} {:22} ({}) — {}", p.name, p.kind, p.detail);
    if !p.trace.is_empty() {
        let heading = if p.verdict == Verdict::Pass {
            "  Witness trace"
        } else {
            "  Counterexample trace"
        };
        println!(
            "{heading} (kernel replay verified: {}):",
            p.trace_replayed
        );
        for (idx, step) in p.trace.iter().enumerate() {
            println!("    {idx:2}. {:32} => {}", step.action, step.state_summary);
        }
    }
    if !p.cycle.is_empty() {
        println!("  Fair counterexample cycle (loops infinitely):");
        for (idx, step) in p.cycle.iter().enumerate() {
            println!("    ↻{idx:2}. {:31} => {}", step.action, step.state_summary);
        }
    }
}

pub(crate) fn format_trace_inline(trace: &[jaquay_checker::TraceStep]) -> String {
    if trace.len() <= 1 {
        "<init>".to_string()
    } else {
        trace[1..]
            .iter()
            .map(|s| s.action.as_str())
            .collect::<Vec<_>>()
            .join(" -> ")
    }
}

pub(crate) fn write_cert_bundle(path: &str, bundle: &CertificateBundle) -> Result<(), String> {
    let json = serde_json::to_string_pretty(bundle)
        .map_err(|e| format!("failed to serialize certificate bundle: {e}"))?;
    fs::write(path, json).map_err(|e| format!("I/O error writing '{path}': {e}"))
}
