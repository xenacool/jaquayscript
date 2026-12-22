//! `jaquay strings <file.jaq> [--format csv|json] [--check-ids]`:
//! Deterministic Yarn localization string table export and `#line:id` lint.

use jaquay_ir::{CompiledProgram, DialogueInstr};
use serde_json::{Map, Value as Json};
use std::collections::BTreeMap;
use std::process::ExitCode;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum OutputFormat {
    Csv,
    Json,
}

#[derive(Debug, Clone)]
struct DialogueString {
    node: String,
    line_id: Option<String>,
    speaker: Option<String>,
    text: String,
    tags: Vec<String>,
    passive_check: Option<String>,
}

fn extract_strings(compiled: &CompiledProgram) -> Vec<DialogueString> {
    let mut rows = Vec::new();
    for node in &compiled.nodes {
        // Track enclosing `<<passive>>` / `<<antipassive>>` blocks via `(end_pc, label)`.
        let mut active_passives: Vec<(usize, String)> = Vec::new();
        for (pc, instr) in node.instrs.iter().enumerate() {
            active_passives.retain(|(end_pc, _)| pc < *end_pc);
            if let DialogueInstr::RecordPassiveCheck { passive_id } = instr
                && let Some(p) = compiled.passive_checks.get(*passive_id as usize) {
                    let kind_tag = match p.kind {
                        jaquay_lang::PassiveCheckKind::Passive => "passive",
                        jaquay_lang::PassiveCheckKind::AntiPassive => "antipassive",
                    };
                    let end_pc = pc
                        .checked_sub(1)
                        .and_then(|prev| match node.instrs.get(prev) {
                            Some(DialogueInstr::JumpIfFalse { target_pc, .. }) => {
                                Some(*target_pc as usize)
                            }
                            _ => None,
                        })
                        .unwrap_or(node.instrs.len());
                    active_passives.push((end_pc, format!("{kind_tag}:{}", p.name)));
                }
            if let DialogueInstr::Line {
                speaker,
                text,
                tags,
                line_id,
                ..
            } = instr
            {
                rows.push(DialogueString {
                    node: node.title.clone(),
                    line_id: line_id.clone(),
                    speaker: speaker.clone(),
                    text: text.clone(),
                    tags: tags.clone(),
                    passive_check: active_passives.last().map(|(_, lbl)| lbl.clone()),
                });
            }
        }
    }
    rows
}

fn csv_escape(field: &str) -> String {
    if field.contains([',', '"', '\n', '\r']) {
        format!("\"{}\"", field.replace('"', "\"\""))
    } else {
        field.to_string()
    }
}

fn format_csv(rows: &[DialogueString]) -> String {
    let mut out = String::from("node,line_id,speaker,text,tags\n");
    for r in rows {
        let fields = [
            csv_escape(&r.node),
            csv_escape(r.line_id.as_deref().unwrap_or("")),
            csv_escape(r.speaker.as_deref().unwrap_or("")),
            csv_escape(&r.text),
            csv_escape(&r.tags.join(" ")),
        ];
        out.push_str(&fields.join(","));
        out.push('\n');
    }
    out
}

fn format_json(rows: &[DialogueString]) -> String {
    let arr: Vec<Json> = rows
        .iter()
        .map(|r| {
            let mut m = Map::new();
            m.insert("node".into(), Json::String(r.node.clone()));
            m.insert(
                "line_id".into(),
                r.line_id
                    .as_ref()
                    .map(|s| Json::String(s.clone()))
                    .unwrap_or(Json::Null),
            );
            m.insert(
                "speaker".into(),
                r.speaker
                    .as_ref()
                    .map(|s| Json::String(s.clone()))
                    .unwrap_or(Json::Null),
            );
            m.insert("text".into(), Json::String(r.text.clone()));
            m.insert(
                "tags".into(),
                Json::Array(r.tags.iter().cloned().map(Json::String).collect()),
            );
            if let Some(pc) = &r.passive_check {
                m.insert("passive_check".into(), Json::String(pc.clone()));
            }
            Json::Object(m)
        })
        .collect();
    serde_json::to_string_pretty(&Json::Array(arr)).expect("strings JSON serializes")
}

fn check_line_ids(rows: &[DialogueString]) -> Vec<String> {
    let mut errors = Vec::new();
    let mut occurrences: BTreeMap<&str, Vec<(&str, usize)>> = BTreeMap::new();

    for (idx, r) in rows.iter().enumerate() {
        match r.line_id.as_deref().map(str::trim) {
            None | Some("") => {
                errors.push(format!(
                    "missing #line:id on line #{} in node '{}': {:?}",
                    idx + 1,
                    r.node,
                    r.text
                ));
            }
            Some(id) => {
                occurrences.entry(id).or_default().push((&r.node, idx + 1));
            }
        }
    }

    for (id, locs) in occurrences {
        if locs.len() > 1 {
            let where_list: Vec<String> = locs
                .iter()
                .map(|(node, line_no)| format!("{node} (line #{line_no})"))
                .collect();
            errors.push(format!(
                "duplicate #line:{id} appears {} times: {}",
                locs.len(),
                where_list.join(", ")
            ));
        }
    }

    errors
}

pub fn run_strings(compiled: &CompiledProgram, jaq_path: &str, args: &[String]) -> ExitCode {
    let mut format = OutputFormat::Csv;
    let mut check_ids = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--format" => {
                let Some(val) = args.get(i + 1) else {
                    eprintln!("error: --format expects 'csv' or 'json'");
                    return ExitCode::from(2);
                };
                format = match val.as_str() {
                    "csv" => OutputFormat::Csv,
                    "json" => OutputFormat::Json,
                    other => {
                        eprintln!("error: unsupported --format '{other}' (expected 'csv' or 'json')");
                        return ExitCode::from(2);
                    }
                };
                i += 1;
            }
            "--format=csv" => format = OutputFormat::Csv,
            "--format=json" => format = OutputFormat::Json,
            "--check-ids" => check_ids = true,
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let rows = extract_strings(compiled);
    match format {
        OutputFormat::Csv => print!("{}", format_csv(&rows)),
        OutputFormat::Json => println!("{}", format_json(&rows)),
    }

    if check_ids {
        let errs = check_line_ids(&rows);
        if !errs.is_empty() {
            eprintln!(
                "localization #line:id check failed for '{jaq_path}' ({} error(s)):",
                errs.len()
            );
            for err in &errs {
                eprintln!("  - {err}");
            }
            return ExitCode::from(1);
        }
    }

    ExitCode::SUCCESS
}
