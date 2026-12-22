//! `jaquay nav-diff <file.jaq> <engine_navmap.json> [--json]`:
//! Diffs an engine-exported navmesh/level-editor JSON topology against a `.jaq` NavMap.

use jaquay_codegen::render_expr;
use jaquay_ir::CompiledProgram;
use serde_json::{Map, Value as Json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::process::ExitCode;

#[derive(Debug, Clone)]
struct EngineTopology {
    regions: BTreeSet<String>,
    edges: BTreeSet<(String, String)>,
}

fn parse_engine_topology(json_str: &str) -> Result<EngineTopology, String> {
    let root: Json =
        serde_json::from_str(json_str).map_err(|e| format!("invalid JSON: {e}"))?;
    let obj = root
        .as_object()
        .ok_or_else(|| "top-level engine navmap must be a JSON object".to_string())?;

    let regions_val = obj
        .get("regions")
        .and_then(Json::as_array)
        .ok_or_else(|| "missing or non-array field 'regions'".to_string())?;
    let mut regions = BTreeSet::new();
    for (idx, item) in regions_val.iter().enumerate() {
        let name = if let Some(s) = item.as_str() {
            s
        } else if let Some(s) = item.get("name").and_then(Json::as_str) {
            s
        } else {
            return Err(format!(
                "regions[{idx}]: expected a region name string or {{\"name\": ...}} object"
            ));
        };
        if name.is_empty() {
            return Err(format!("regions[{idx}]: region name must not be empty"));
        }
        regions.insert(name.to_string());
    }

    let edges_val = obj
        .get("edges")
        .and_then(Json::as_array)
        .ok_or_else(|| "missing or non-array field 'edges'".to_string())?;
    let mut edges = BTreeSet::new();
    for (idx, item) in edges_val.iter().enumerate() {
        let eobj = item
            .as_object()
            .ok_or_else(|| format!("edges[{idx}]: expected an object {{\"from\": ..., \"to\": ...}}"))?;
        let from = eobj
            .get("from")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("edges[{idx}]: missing string field 'from'"))?;
        let to = eobj
            .get("to")
            .and_then(Json::as_str)
            .ok_or_else(|| format!("edges[{idx}]: missing string field 'to'"))?;
        let bidirectional = match eobj.get("bidirectional") {
            None => false,
            Some(v) => v.as_bool().ok_or_else(|| {
                format!("edges[{idx}]: optional field 'bidirectional' must be a boolean")
            })?,
        };
        edges.insert((from.to_string(), to.to_string()));
        if bidirectional {
            edges.insert((to.to_string(), from.to_string()));
        }
    }

    Ok(EngineTopology { regions, edges })
}

pub fn run_nav_diff(compiled: &CompiledProgram, jaq_path: &str, args: &[String]) -> ExitCode {
    let mut engine_path: Option<String> = None;
    let mut json_out = false;
    for arg in args {
        match arg.as_str() {
            "--json" => json_out = true,
            flag if flag.starts_with('-') => {
                eprintln!("error: unknown flag '{flag}'");
                return ExitCode::from(2);
            }
            path => {
                if engine_path.is_some() {
                    eprintln!("error: unexpected extra argument '{path}'");
                    return ExitCode::from(2);
                }
                engine_path = Some(path.to_string());
            }
        }
    }

    let Some(engine_path) = engine_path else {
        eprintln!("usage: jaquay nav-diff <file.jaq> <engine_navmap.json> [--json]");
        return ExitCode::from(2);
    };

    let engine_src = match fs::read_to_string(&engine_path) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("error: failed to read '{engine_path}': {e}");
            return ExitCode::from(2);
        }
    };

    let engine = match parse_engine_topology(&engine_src) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("error: invalid engine navmap '{engine_path}': {e}");
            return ExitCode::from(2);
        }
    };

    let spec_regions: BTreeSet<String> = compiled.regions.iter().cloned().collect();
    let mut spec_edges: BTreeMap<(String, String), Vec<String>> = BTreeMap::new();
    for e in &compiled.nav_edges {
        let from = compiled.regions[e.from as usize].clone();
        let to = compiled.regions[e.to as usize].clone();
        spec_edges
            .entry((from, to))
            .or_default()
            .push(render_expr(compiled, &e.guard));
    }

    let missing_regions: Vec<String> = spec_regions.difference(&engine.regions).cloned().collect();
    let extra_regions: Vec<String> = engine.regions.difference(&spec_regions).cloned().collect();
    let undeclared_bypass_edges: Vec<(String, String)> = engine
        .edges
        .iter()
        .filter(|pair| !spec_edges.contains_key(*pair))
        .cloned()
        .collect();
    let missing_required_edges: Vec<(String, String, String)> = spec_edges
        .iter()
        .filter(|(pair, _)| !engine.edges.contains(*pair))
        .map(|((from, to), guards)| (from.clone(), to.clone(), guards.join(" || ")))
        .collect();

    let matched = missing_regions.is_empty()
        && extra_regions.is_empty()
        && undeclared_bypass_edges.is_empty()
        && missing_required_edges.is_empty();

    if json_out {
        let mut root = Map::new();
        root.insert("matched".into(), Json::Bool(matched));
        root.insert("spec_region_count".into(), Json::from(spec_regions.len()));
        root.insert("spec_edge_count".into(), Json::from(spec_edges.len()));
        root.insert("engine_region_count".into(), Json::from(engine.regions.len()));
        root.insert("engine_edge_count".into(), Json::from(engine.edges.len()));
        root.insert(
            "missing_regions".into(),
            Json::Array(missing_regions.iter().cloned().map(Json::String).collect()),
        );
        root.insert(
            "extra_regions".into(),
            Json::Array(extra_regions.iter().cloned().map(Json::String).collect()),
        );
        root.insert(
            "undeclared_bypass_edges".into(),
            Json::Array(
                undeclared_bypass_edges
                    .iter()
                    .map(|(f, t)| {
                        let mut m = Map::new();
                        m.insert("from".into(), Json::String(f.clone()));
                        m.insert("to".into(), Json::String(t.clone()));
                        Json::Object(m)
                    })
                    .collect(),
            ),
        );
        root.insert(
            "missing_required_edges".into(),
            Json::Array(
                missing_required_edges
                    .iter()
                    .map(|(f, t, guard)| {
                        let mut m = Map::new();
                        m.insert("from".into(), Json::String(f.clone()));
                        m.insert("to".into(), Json::String(t.clone()));
                        m.insert("guard".into(), Json::String(guard.clone()));
                        Json::Object(m)
                    })
                    .collect(),
            ),
        );
        println!(
            "{}",
            serde_json::to_string_pretty(&Json::Object(root)).expect("nav-diff JSON serializes")
        );
    } else {
        println!("=== NavMap Diff: {jaq_path} vs {engine_path} ===");
        println!(
            "Spec: {} region(s), {} directed edge(s) | Engine: {} region(s), {} directed edge(s)",
            spec_regions.len(),
            spec_edges.len(),
            engine.regions.len(),
            engine.edges.len()
        );
        if !missing_regions.is_empty() {
            println!(
                "Missing regions ({}): {}",
                missing_regions.len(),
                missing_regions.join(", ")
            );
        }
        if !extra_regions.is_empty() {
            println!(
                "Extra regions ({}): {}",
                extra_regions.len(),
                extra_regions.join(", ")
            );
        }
        if !undeclared_bypass_edges.is_empty() {
            println!("Undeclared bypass edges ({}):", undeclared_bypass_edges.len());
            for (from, to) in &undeclared_bypass_edges {
                println!("  + {from} -> {to}  (present in engine navmap, forbidden by .jaq spec)");
            }
        }
        if !missing_required_edges.is_empty() {
            println!("Missing required edges ({}):", missing_required_edges.len());
            for (from, to, guard) in &missing_required_edges {
                println!("  - {from} -> {to}  (required by .jaq spec when {guard})");
            }
        }
        if matched {
            println!(
                "[PASS] Engine navmap topology matches JaquayScript NavMap ({} regions, {} directed edges).",
                spec_regions.len(),
                spec_edges.len()
            );
        } else {
            println!("[FAIL] Engine navmap topology diverges from JaquayScript NavMap.");
        }
    }

    if matched {
        ExitCode::SUCCESS
    } else {
        ExitCode::from(1)
    }
}
