use jaquay_checker::{CertificateBundle, verify_bundle_lean, verify_bundle_rust};
use std::fs;
use std::path::Path;
use std::process::ExitCode;

pub fn run_verify_cert(args: &[String]) -> ExitCode {
    let mut cert_path: Option<String> = None;
    let mut backend = "lean".to_string();
    let mut oracle_path: Option<String> = None;
    let mut timeout_secs = 30u64;
    let mut json_out = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--json" => json_out = true,
            "--backend" => {
                i += 1;
                match args.get(i).map(|s| s.as_str()) {
                    Some("lean") | Some("rust") | Some("both") => {
                        backend = args[i].clone();
                    }
                    other => {
                        eprintln!(
                            "error: unknown --backend {:?} (expected `lean`, `rust`, or `both`)",
                            other
                        );
                        return ExitCode::from(2);
                    }
                }
            }
            "--oracle" => {
                i += 1;
                if let Some(p) = args.get(i) {
                    oracle_path = Some(p.clone());
                } else {
                    eprintln!("error: --oracle expects a path to `jaquay-lean-oracle`");
                    return ExitCode::from(2);
                }
            }
            "--timeout" => {
                i += 1;
                match args.get(i).and_then(|s| s.parse::<u64>().ok()) {
                    Some(t) if t > 0 => timeout_secs = t,
                    _ => {
                        eprintln!("error: --timeout expects a positive integer (seconds)");
                        return ExitCode::from(2);
                    }
                }
            }
            other if !other.starts_with('-') && cert_path.is_none() => {
                cert_path = Some(other.to_string());
            }
            other => {
                eprintln!("error: unknown argument '{other}' for `jaquay verify-cert`");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let Some(path) = cert_path else {
        eprintln!("error: `jaquay verify-cert` expects a <cert.json> path");
        return ExitCode::from(2);
    };
    let raw = match fs::read_to_string(&path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error reading certificate file '{path}': {e}");
            return ExitCode::from(1);
        }
    };
    let bundle: CertificateBundle = match serde_json::from_str(&raw) {
        Ok(b) => b,
        Err(e) => {
            eprintln!("error parsing certificate bundle '{path}': {e}");
            return ExitCode::from(1);
        }
    };

    let oracle_ref = oracle_path.as_deref().map(Path::new);
    match backend.as_str() {
        "lean" => match verify_bundle_lean(&bundle, oracle_ref, timeout_secs) {
            Ok(rep) => emit_verify_report(&path, &bundle, &rep, json_out),
            Err(e) => {
                eprintln!("verify-cert (lean) error: {e}");
                ExitCode::from(1)
            }
        },
        "rust" => match verify_bundle_rust(&bundle) {
            Ok(rep) => emit_verify_report(&path, &bundle, &rep, json_out),
            Err(e) => {
                eprintln!("verify-cert (rust) error: {e}");
                ExitCode::from(1)
            }
        },
        "both" => {
            let lean_rep = match verify_bundle_lean(&bundle, oracle_ref, timeout_secs) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("verify-cert (lean) error: {e}");
                    return ExitCode::from(1);
                }
            };
            let rust_rep = match verify_bundle_rust(&bundle) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("verify-cert (rust) error: {e}");
                    return ExitCode::from(1);
                }
            };
            let parity = lean_rep.results.len() == rust_rep.results.len()
                && lean_rep
                    .results
                    .iter()
                    .zip(rust_rep.results.iter())
                    .all(|(l, r)| l.valid == r.valid);
            if json_out {
                let out = serde_json::json!({
                    "lean": lean_rep,
                    "rust": rust_rep,
                    "parity": parity,
                    "all_valid": lean_rep.all_valid && rust_rep.all_valid && parity,
                    "assumptions": bundle.assumptions,
                    "omitted_properties": bundle.omitted_properties,
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&out).expect("verify-cert report serializes")
                );
            } else {
                println!(
                    "=== JaquayScript Proof-Carrying Certificate Verification: {path} ==="
                );
                println!(
                    "Backends: lean4_cert ({}/{}) & rust_i128_mirror ({}/{}) | Exact parity: {}",
                    lean_rep.passed, lean_rep.total, rust_rep.passed, rust_rep.total, parity
                );
                for (l, r) in lean_rep.results.iter().zip(rust_rep.results.iter()) {
                    let tag = if l.valid && r.valid { "VALID" } else { "INVALID" };
                    println!(
                        "  [{tag}] {} ({}) [lean={}, rust={}]",
                        l.label, l.cert_kind, l.valid, r.valid
                    );
                }
                print_bundle_caveats(&bundle);
            }
            if lean_rep.all_valid && rust_rep.all_valid && parity {
                ExitCode::SUCCESS
            } else {
                ExitCode::from(1)
            }
        }
        _ => ExitCode::from(2),
    }
}

fn print_bundle_caveats(bundle: &CertificateBundle) {
    if !bundle.assumptions.is_empty() {
        println!("Assumptions ({}):", bundle.assumptions.len());
        for a in &bundle.assumptions {
            println!("  [ASSUME] {a}");
        }
    }
    if !bundle.omitted_properties.is_empty() {
        println!(
            "Omitted (uncertified) properties ({}):",
            bundle.omitted_properties.len()
        );
        for o in &bundle.omitted_properties {
            println!("  [OMITTED] {} ({}): {}", o.label, o.kind, o.reason);
        }
    }
}

fn emit_verify_report(
    path: &str,
    bundle: &CertificateBundle,
    rep: &jaquay_checker::BundleVerifyReport,
    json_out: bool,
) -> ExitCode {
    if json_out {
        let mut out = serde_json::to_value(rep).expect("verify-cert report serializes");
        if let Some(obj) = out.as_object_mut() {
            if !bundle.assumptions.is_empty() {
                obj.insert(
                    "assumptions".into(),
                    serde_json::to_value(&bundle.assumptions).expect("assumptions serialize"),
                );
            }
            if !bundle.omitted_properties.is_empty() {
                obj.insert(
                    "omitted_properties".into(),
                    serde_json::to_value(&bundle.omitted_properties)
                        .expect("omitted_properties serialize"),
                );
            }
        }
        println!(
            "{}",
            serde_json::to_string_pretty(&out).expect("verify-cert report serializes")
        );
    } else {
        println!("=== JaquayScript Proof-Carrying Certificate Verification: {path} ===");
        println!(
            "Backend: {} | Valid: {}/{} | Failed: {}",
            rep.backend, rep.passed, rep.total, rep.failed
        );
        for item in &rep.results {
            let tag = if item.valid { "VALID" } else { "INVALID" };
            if let Some(detail) = &item.detail {
                println!("  [{tag}] {} ({}): {detail}", item.label, item.cert_kind);
            } else {
                println!("  [{tag}] {} ({})", item.label, item.cert_kind);
            }
        }
        print_bundle_caveats(bundle);
    }
    if rep.all_valid {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
