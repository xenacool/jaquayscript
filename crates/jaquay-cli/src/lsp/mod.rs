//! `jaquay lsp`: zero-dependency LSP 3.17 JSON-RPC 2.0 stdio server for JaquayScript.
//!
//! Capabilities:
//! - `textDocumentSync` (Full = 1): `didOpen`, `didChange`, `didSave`, `didClose`
//! - `textDocument/publishDiagnostics`: parse errors, compile errors, model-checking failures
//!   with counterexample summaries, fail-closed `BoundedUnknown` warnings, and unreachable
//!   dialogue node / action / choice warnings anchored to source declaration lines
//! - `textDocument/definition`: jump to enum, variant, region, state var, phase/band, clock,
//!   build, chain, tag, actor, action, dialogue node (incl. `ambient`), passive/inline check,
//!   or property declaration (including cross-file `include` targets)
//! - `textDocument/hover`: Markdown type/contract/NavMap/phase/build/chain/passive/check/live-verdict hover
//! - `textDocument/documentSymbol`: outline symbols for editor navigation
//! - `textDocument/completion`: context-aware keyword, dialogue directive, and in-scope symbol completions

use jaquay_checker::{CheckConfig, CheckReport, PropertyReport, Verdict, check_program};
use jaquay_ir::{CompiledProgram, compile_program};
use jaquay_lang::{ParseError, parse_program, parse_program_with_base};
use serde_json::{Value as JsonValue, json};
use std::collections::{HashMap, HashSet};
use std::io::{self, BufRead, BufReader, BufWriter, Write};
use std::path::Path;
use std::process::ExitCode;

mod hover;
mod index;

use hover::build_hover_markdown;
use index::*;

struct DocumentState {
    text: String,
    index: SourceIndex,
    compiled: Option<CompiledProgram>,
    report: Option<CheckReport>,
}

struct LspServer {
    max_states: usize,
    docs: HashMap<String, DocumentState>,
    shutdown_requested: bool,
}

impl LspServer {
    fn new(max_states: usize) -> Self {
        Self {
            max_states,
            docs: HashMap::new(),
            shutdown_requested: false,
        }
    }

    fn request_shutdown(&mut self) {
        self.shutdown_requested = true;
    }

    fn exit_code(&self) -> ExitCode {
        if self.shutdown_requested {
            ExitCode::SUCCESS
        } else {
            ExitCode::from(1)
        }
    }

    fn handle_did_save(&mut self, uri: &str, text: Option<&str>) -> Option<Vec<JsonValue>> {
        let text = text
            .map(|s| s.to_string())
            .or_else(|| self.docs.get(uri).map(|d| d.text.clone()))?;
        Some(self.analyze_and_store(uri, text))
    }

    fn handle_did_close(&mut self, uri: &str) {
        self.docs.remove(uri);
    }

    fn store_empty_doc(&mut self, uri: &str, text: String, index: SourceIndex) {
        self.docs.insert(
            uri.to_string(),
            DocumentState {
                text,
                index,
                compiled: None,
                report: None,
            },
        );
    }

    fn analyze_and_store(&mut self, uri: &str, text: String) -> Vec<JsonValue> {
        let index = SourceIndex::build(&text);
        let mut diagnostics = Vec::new();

        let base_dir_buf = uri
            .strip_prefix("file://")
            .and_then(|p| Path::new(p).parent().map(|d| d.to_path_buf()));
        let ast = match match base_dir_buf.as_deref() {
            Some(dir) => parse_program_with_base(&text, dir, uri),
            None => parse_program(&text),
        } {
            Ok(a) => a,
            Err(err) => {
                let (line0, msg) = match err {
                    ParseError::Syntax { line, message } => {
                        (line.saturating_sub(1) as u32, format!("Parse error: {message}"))
                    }
                    ParseError::FileSyntax {
                        file,
                        line,
                        message,
                    } => {
                        let l0 = if file == uri {
                            line.saturating_sub(1) as u32
                        } else {
                            0
                        };
                        (l0, format!("Parse error ({file}:{line}): {message}"))
                    }
                };
                diagnostics.push(make_diagnostic(
                    index.line_range(line0),
                    1,
                    "parse-error",
                    msg,
                ));
                self.store_empty_doc(uri, text, index);
                return diagnostics;
            }
        };

        let compiled = match compile_program(&ast) {
            Ok(c) => c,
            Err(e) => {
                let msg = e.to_string();
                let range = find_error_range(&index, &msg);
                diagnostics.push(make_diagnostic(
                    range,
                    1,
                    "compile-error",
                    format!("Compile error: {msg}"),
                ));
                self.store_empty_doc(uri, text, index);
                return diagnostics;
            }
        };

        let report = check_program(
            &compiled,
            CheckConfig {
                max_states: self.max_states,
            },
        );

        // 1. Runtime contract violations -> Error (severity 1)
        for err in &report.runtime_errors {
            let range = index
                .lookup(&err.name)
                .map(|d| d.range.clone())
                .unwrap_or_else(|| index.line_range(0));
            diagnostics.push(make_diagnostic(
                range,
                1,
                "runtime-contract",
                format_property_diagnostic(err),
            ));
        }

        // 2. Declared properties -> Error on Fail, Warning on BoundedUnknown
        for prop in &report.properties {
            let range = index
                .lookup_kind(&prop.name, DeclKind::Property)
                .or_else(|| index.lookup(&prop.name))
                .map(|d| d.range.clone())
                .unwrap_or_else(|| index.line_range(0));
            match prop.verdict {
                Verdict::Pass => {}
                Verdict::Fail => {
                    diagnostics.push(make_diagnostic(
                        range,
                        1,
                        "verification-fail",
                        format_property_diagnostic(prop),
                    ));
                }
                Verdict::BoundedUnknown => {
                    diagnostics.push(make_diagnostic(
                        range,
                        2,
                        "bounded-unknown",
                        format!(
                            "[BOUNDED/UNKNOWN] {} ({}): {} (state budget max_states={} reached; fails closed)",
                            prop.name, prop.kind, prop.detail, report.max_states
                        ),
                    ));
                }
                Verdict::UnsupportedInSlice | Verdict::UnsupportedInSymbolic => {
                    diagnostics.push(make_diagnostic(
                        range,
                        3,
                        "unsupported-in-mode",
                        format!("[{:?}] {} ({}): {}", prop.verdict, prop.name, prop.kind, prop.detail),
                    ));
                }
            }
        }

        // 3. Dead / unreachable content diagnostics -> Warning (severity 2)
        for node_name in &report.unreachable_nodes {
            let range = index
                .lookup_kind(node_name, DeclKind::DialogueNode)
                .or_else(|| index.lookup(node_name))
                .map(|d| d.range.clone())
                .unwrap_or_else(|| index.line_range(0));
            diagnostics.push(make_diagnostic(
                range,
                2,
                "unreachable-node",
                format!("Unreachable dialogue node `{node_name}` (never visited in explored state space)"),
            ));
        }
        for act_entry in &report.unreachable_actions {
            let base = act_entry.split("::").next().unwrap_or(act_entry);
            let range = index
                .lookup_kind(base, DeclKind::Action)
                .or_else(|| index.lookup(base))
                .map(|d| d.range.clone())
                .unwrap_or_else(|| index.line_range(0));
            diagnostics.push(make_diagnostic(
                range,
                2,
                "unreachable-action",
                format!("Unreachable action/branch `{act_entry}` (never fires in explored state space)"),
            ));
        }
        for choice_entry in &report.unreachable_choices {
            let range = index
                .choice_ranges
                .get(choice_entry)
                .cloned()
                .or_else(|| {
                    let node = choice_entry.split(" -> ").next().unwrap_or("");
                    index
                        .lookup_kind(node, DeclKind::DialogueNode)
                        .or_else(|| index.lookup(node))
                        .map(|d| d.range.clone())
                })
                .unwrap_or_else(|| index.line_range(0));
            diagnostics.push(make_diagnostic(
                range,
                2,
                "unreachable-choice",
                format!("Unreachable dialogue choice `{choice_entry}` (never enabled in explored state space)"),
            ));
        }

        self.docs.insert(
            uri.to_string(),
            DocumentState {
                text,
                index,
                compiled: Some(compiled),
                report: Some(report),
            },
        );
        diagnostics
    }

    fn handle_definition(&self, params: &JsonValue) -> JsonValue {
        let Some((uri, line, character)) = extract_text_doc_pos(params) else {
            return JsonValue::Null;
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Null;
        };
        let Some((word, raw_line, word_start)) = word_span_at_position(&doc.text, line, character)
        else {
            return JsonValue::Null;
        };
        let before = raw_line[..word_start].trim_end();

        // Disambiguate shared names (e.g. `antipassive(Encyclopedia)` vs `enum Skill::Encyclopedia`,
        // or `build Physical` vs `enum Skill::Physical`) using immediate syntactic context.
        let context_decl = if before.ends_with("antipassive(") || before.ends_with("<<antipassive") {
            doc.index
                .lookup_matching(&word, |d| {
                    d.kind == DeclKind::PassiveCheck && d.detail.starts_with("<<antipassive")
                })
                .or_else(|| doc.index.lookup_kind(&word, DeclKind::PassiveCheck))
        } else if before.ends_with("passive(") || before.ends_with("<<passive") {
            doc.index
                .lookup_matching(&word, |d| {
                    d.kind == DeclKind::PassiveCheck && d.detail.starts_with("<<passive")
                })
                .or_else(|| doc.index.lookup_kind(&word, DeclKind::PassiveCheck))
        } else if before.ends_with("build") {
            doc.index.lookup_kind(&word, DeclKind::Build)
        } else if before.ends_with("chain") {
            doc.index.lookup_kind(&word, DeclKind::Chain)
        } else if before.ends_with("clock") {
            doc.index.lookup_kind(&word, DeclKind::Clock)
        } else if before.ends_with("phase") {
            doc.index.lookup_kind(&word, DeclKind::Phase)
        } else {
            None
        };

        if let Some(decl) = context_decl.or_else(|| doc.index.lookup(&word)) {
            return json!({
                "uri": uri,
                "range": decl.range.to_json(),
            });
        }

        // Cross-file fallback for declarations imported via `include "..."`.
        if let Some(ref prog) = doc.compiled
            && let Some((sf, line1)) = find_cross_file_decl(prog, &word)
        {
            return resolve_cross_file_location(sf, line1, &word);
        }
        JsonValue::Null
    }

    fn handle_hover(&self, params: &JsonValue) -> JsonValue {
        let Some((uri, line, character)) = extract_text_doc_pos(params) else {
            return JsonValue::Null;
        };
        let Some(doc) = self.docs.get(uri) else {
            return JsonValue::Null;
        };
        let Some((word, raw_line, word_start)) = word_span_at_position(&doc.text, line, character)
        else {
            return JsonValue::Null;
        };

        let in_directive = is_inside_directive(raw_line, word_start);
        match build_hover_markdown(doc, &word, in_directive) {
            Some(value) => json!({
                "contents": {
                    "kind": "markdown",
                    "value": value,
                }
            }),
            None => JsonValue::Null,
        }
    }

    fn handle_document_symbols(&self, params: &JsonValue) -> JsonValue {
        let Some(uri) = params
            .get("textDocument")
            .and_then(|td| td.get("uri"))
            .and_then(|u| u.as_str())
        else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let syms: Vec<JsonValue> = doc
            .index
            .decls
            .iter()
            .filter(|d| !matches!(d.kind, DeclKind::EnumMember | DeclKind::PhaseBand))
            .map(|d| {
                json!({
                    "name": d.name,
                    "detail": d.detail,
                    "kind": d.kind.lsp_symbol_kind(),
                    "range": d.line_range.to_json(),
                    "selectionRange": d.range.to_json(),
                })
            })
            .collect();
        JsonValue::Array(syms)
    }

    fn handle_completion(&self, params: &JsonValue) -> JsonValue {
        let Some((uri, line, character)) = extract_text_doc_pos(params) else {
            return json!([]);
        };
        let Some(doc) = self.docs.get(uri) else {
            return json!([]);
        };
        let raw_line = doc.text.lines().nth(line as usize).unwrap_or("");
        let cursor_byte = utf16_to_byte(raw_line, character);
        let before = &raw_line[..cursor_byte];

        // Extract identifier prefix currently being typed right before cursor.
        let prefix_start = before
            .bytes()
            .rposition(|b| !is_ident_char(b as char))
            .map(|p| p + 1)
            .unwrap_or(0);
        let prefix = &before[prefix_start..];
        let prefix_lower = prefix.to_ascii_lowercase();
        let before_prefix = &before[..prefix_start];
        let in_directive = is_inside_directive(raw_line, prefix_start)
            || before_prefix.trim_end().ends_with("<<");
        let in_dialogue = doc.index.is_in_dialogue_body(line);

        let mut items: Vec<JsonValue> = Vec::new();
        let mut seen: HashSet<String> = HashSet::new();
        let mut push_item = |label: &str, kind: u32, detail: &str, insert_text: Option<&str>| {
            if !prefix_lower.is_empty() && !label.to_ascii_lowercase().starts_with(&prefix_lower) {
                return;
            }
            if !seen.insert(label.to_string()) {
                return;
            }
            let mut obj = json!({
                "label": label,
                "kind": kind,
                "detail": detail,
            });
            if let Some(ins) = insert_text {
                obj["insertText"] = json!(ins);
            }
            items.push(obj);
        };

        if in_directive {
            for (kw, detail, snippet) in [
                ("passive", "Zero-state-cost high-skill passive voice check", "passive Name when cond>>"),
                ("antipassive", "Zero-state-cost low-skill anti-passive voice check", "antipassive Name when cond>>"),
                ("endpassive", "Close passive voice block", "endpassive>>"),
                ("endantipassive", "Close anti-passive voice block", "endantipassive>>"),
                ("white_check", "Retryable check with watermark & reopen rules", "white_check Name on var prob 1/2 reopen_on_mods>>"),
                ("red_check", "One-shot check with dynamic modifiers", "red_check Name prob 1/2>>"),
                ("mod", "Additive rational check probability modifier", "mod +1/6 \"Label\" when cond>>"),
                ("prob_when", "Conditional base check probability override", "prob_when cond => 2/3>>"),
                ("reopen_on", "Additional trigger that reopens a locked White Check", "reopen_on var>>"),
                ("pass", "Check pass branch", "pass>>"),
                ("fail", "Check fail branch", "fail>>"),
                ("endcheck", "Close check block", "endcheck>>"),
                ("interject", "Companion interjection block", "interject Actor when cond>>"),
                ("if", "Conditional dialogue branch", "if cond>>"),
                ("set", "Mutate state variable (must be in modifies:)", "set var = expr>>"),
                ("emit", "Emit host event", "emit EventName>>"),
            ] {
                push_item(kw, 14, detail, Some(snippet));
            }
        } else if !in_dialogue {
            for (kw, detail) in [
                ("phase", "Ordered world-phase or integer threshold cascade"),
                ("build", "Starting archetype/build profile for `jaquay builds`"),
                ("chain", "Temporal ordered skill/predicate chain (`s1 -> s2`)"),
                ("clock", "Cyclic day/slot clock with optional fatigue limit"),
                ("missable_after", "Intentional lockout contract (`missable_after(cond) ...`)"),
                ("rest_safe", "Clock fatigue anti-starvation contract"),
                ("deadline_feasible", "Clock deadline reachability contract"),
                ("co_reachable", "Single-playthrough co-reachability contract"),
                ("mutually_exclusive", "Mutual-exclusivity contract"),
                ("ambient title:", "Zero-state-cost read-only ambient dialogue node"),
                ("actor", "Mortal/companion actor entity declaration"),
                ("tag", "Zero-state-cost named boolean predicate"),
                ("action", "State transition action"),
                ("host action", "Host-driven nondeterministic outcome action"),
                ("navmap", "Spatial region navigation graph"),
                ("invariant", "Global safety invariant"),
                ("no_softlock", "CTL liveness / anti-softlock property"),
                ("failsafe_completable", "Adversarial actor-loss survivability contract"),
                ("prob_max", "Maximum MDP reachability probability bound"),
                ("prob_min", "Minimum MDP reachability probability bound"),
            ] {
                push_item(kw, 14, detail, None);
            }
        }

        // In-scope document symbols (variables, phases, bands, builds, chains, voices, nodes, etc.)
        for decl in &doc.index.decls {
            push_item(
                &decl.name,
                decl.kind.lsp_completion_kind(),
                &decl.detail,
                None,
            );
        }

        JsonValue::Array(items)
    }
}

fn is_inside_directive(line: &str, byte_pos: usize) -> bool {
    let prefix = &line[..byte_pos.min(line.len())];
    match prefix.rfind("<<") {
        Some(open) => !prefix[open + 2..].contains(">>"),
        None => false,
    }
}

fn find_cross_file_decl<'a>(prog: &'a CompiledProgram, word: &str) -> Option<(&'a str, usize)> {
    if let Some(t) = prog.tags.iter().find(|t| t.name == word)
        && let Some(ref sf) = t.source_file
    {
        return Some((sf.as_str(), t.line));
    }
    if let Some(a) = prog.actors.iter().find(|a| a.name == word)
        && let Some(ref sf) = a.source_file
    {
        return Some((sf.as_str(), a.line));
    }
    if let Some(p) = prog.phases.iter().find(|p| p.var_name == word)
        && let Some(ref sf) = p.source_file
    {
        return Some((sf.as_str(), p.line));
    }
    if let Some(c) = prog.clocks.iter().find(|c| c.name == word)
        && let Some(ref sf) = c.source_file
    {
        return Some((sf.as_str(), c.line));
    }
    if let Some(b) = prog.builds.iter().find(|b| b.name == word)
        && let Some(ref sf) = b.source_file
    {
        return Some((sf.as_str(), b.line));
    }
    if let Some(ch) = prog.chains.iter().find(|ch| ch.name == word)
        && let Some(ref sf) = ch.source_file
    {
        return Some((sf.as_str(), ch.line));
    }
    if let Some(pc) = prog.passive_checks.iter().find(|pc| pc.name == word)
        && let Some(ref sf) = pc.source_file
    {
        return Some((sf.as_str(), pc.line));
    }
    None
}

fn resolve_cross_file_location(sf: &str, line1: usize, name: &str) -> JsonValue {
    let target_uri = if sf.starts_with("file://") {
        sf.to_string()
    } else {
        format!("file://{sf}")
    };
    let line0 = line1.saturating_sub(1) as u32;
    let (start_char, end_char) = if let Some(path_str) = target_uri.strip_prefix("file://")
        && let Ok(src) = std::fs::read_to_string(path_str)
        && let Some(raw_line) = src.lines().nth(line0 as usize)
        && let Some(sb) = find_ident_byte(raw_line, name)
    {
        (
            utf16_col(raw_line, sb),
            utf16_col(raw_line, sb + name.len()),
        )
    } else {
        (0, utf16_len(name))
    };
    json!({
        "uri": target_uri,
        "range": LspRange {
            line: line0,
            start_char,
            end_char,
        }.to_json(),
    })
}

fn format_property_diagnostic(prop: &PropertyReport) -> String {
    let mut msg = format!("[FAIL] {} ({}): {}", prop.name, prop.kind, prop.detail);
    if !prop.trace.is_empty() {
        let actions: Vec<&str> = prop
            .trace
            .iter()
            .filter(|s| s.action != "<init>")
            .map(|s| s.action.as_str())
            .collect();
        if !actions.is_empty() {
            let preview: Vec<&str> = actions.iter().take(6).copied().collect();
            msg.push_str(&format!("\nCounterexample: {}", preview.join(" -> ")));
            if actions.len() > 6 {
                msg.push_str(&format!(" -> ... ({} steps total)", actions.len()));
            }
        }
        if !prop.cycle.is_empty() {
            let cyc: Vec<&str> = prop.cycle.iter().map(|s| s.action.as_str()).collect();
            msg.push_str(&format!("\nCycle: [{}]", cyc.join(" -> ")));
        }
    }
    msg
}

fn find_error_range(index: &SourceIndex, msg: &str) -> LspRange {
    for decl in &index.decls {
        if msg.contains(&decl.name) {
            return decl.range.clone();
        }
    }
    index.line_range(0)
}

fn make_diagnostic(range: LspRange, severity: u32, code: &str, message: String) -> JsonValue {
    json!({
        "range": range.to_json(),
        "severity": severity,
        "code": code,
        "source": "jaquay",
        "message": message,
    })
}

fn extract_text_doc_pos(params: &JsonValue) -> Option<(&str, u32, u32)> {
    let uri = params
        .get("textDocument")?
        .get("uri")?
        .as_str()?;
    let pos = params.get("position")?;
    let line = pos.get("line")?.as_u64()? as u32;
    let character = pos.get("character")?.as_u64()? as u32;
    Some((uri, line, character))
}

/// Read one `Content-Length`-framed JSON-RPC message from `reader`.
/// Returns `Ok(None)` cleanly on EOF.
fn read_lsp_message(reader: &mut impl BufRead) -> io::Result<Option<JsonValue>> {
    let mut content_length: Option<usize> = None;
    let mut saw_any_header = false;
    loop {
        let mut line = String::new();
        let n = reader.read_line(&mut line)?;
        if n == 0 {
            if !saw_any_header {
                return Ok(None);
            }
            return Err(io::Error::new(
                io::ErrorKind::UnexpectedEof,
                "EOF while reading LSP headers",
            ));
        }
        saw_any_header = true;
        let trimmed = line.trim_end_matches(&['\r', '\n'][..]);
        if trimmed.is_empty() {
            break;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
        {
            content_length = v.trim().parse::<usize>().ok();
        }
    }

    let len = content_length.ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            "LSP message missing Content-Length header",
        )
    })?;

    let mut body = vec![0u8; len];
    reader.read_exact(&mut body)?;
    let msg: JsonValue = serde_json::from_slice(&body)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, format!("invalid JSON: {e}")))?;
    Ok(Some(msg))
}

fn write_lsp_message(writer: &mut impl Write, payload: &JsonValue) -> io::Result<()> {
    let body = serde_json::to_vec(payload)
        .map_err(|e| io::Error::other(format!("JSON encode error: {e}")))?;
    write!(writer, "Content-Length: {}\r\n\r\n", body.len())?;
    writer.write_all(&body)?;
    writer.flush()
}

fn write_response(writer: &mut impl Write, id: JsonValue, result: JsonValue) -> io::Result<()> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": id,
            "result": result,
        }),
    )
}

fn write_error(
    writer: &mut impl Write,
    id: JsonValue,
    code: i64,
    message: &str,
) -> io::Result<()> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "id": id,
            "error": {
                "code": code,
                "message": message,
            }
        }),
    )
}

fn write_notification(writer: &mut impl Write, method: &str, params: JsonValue) -> io::Result<()> {
    write_lsp_message(
        writer,
        &json!({
            "jsonrpc": "2.0",
            "method": method,
            "params": params,
        }),
    )
}

pub fn run_lsp(flags: &[String]) -> ExitCode {
    let mut max_states: usize = 100_000;
    let mut i = 0;
    while i < flags.len() {
        match flags[i].as_str() {
            "--max-states" => {
                i += 1;
                if let Some(v) = flags.get(i).and_then(|s| s.parse().ok()) {
                    max_states = v;
                } else {
                    eprintln!("error: --max-states expects an integer");
                    return ExitCode::from(2);
                }
            }
            other => {
                eprintln!("error: unknown flag '{other}'");
                return ExitCode::from(2);
            }
        }
        i += 1;
    }

    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = BufReader::new(stdin.lock());
    let mut writer = BufWriter::new(stdout.lock());
    let mut server = LspServer::new(max_states);

    loop {
        let msg = match read_lsp_message(&mut reader) {
            Ok(Some(m)) => m,
            Ok(None) => break,
            Err(e) => {
                eprintln!("jaquay-lsp transport error: {e}");
                return ExitCode::from(1);
            }
        };

        let id = msg.get("id").cloned();
        let method = msg
            .get("method")
            .and_then(|m| m.as_str())
            .unwrap_or("");
        let params = msg.get("params").cloned().unwrap_or(JsonValue::Null);

        match method {
            "initialize" => {
                let result = json!({
                    "capabilities": {
                        "textDocumentSync": {
                            "openClose": true,
                            "change": 1,
                            "save": { "includeText": true }
                        },
                        "hoverProvider": true,
                        "definitionProvider": true,
                        "documentSymbolProvider": true,
                        "completionProvider": {
                            "triggerCharacters": ["<", ":", "("]
                        }
                    },
                    "serverInfo": {
                        "name": "jaquay-lsp",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                });
                if let Some(req_id) = id
                    && write_response(&mut writer, req_id, result).is_err()
                {
                    return ExitCode::from(1);
                }
            }
            "initialized" => {}
            "shutdown" => {
                server.request_shutdown();
                if let Some(req_id) = id
                    && write_response(&mut writer, req_id, JsonValue::Null).is_err()
                {
                    return ExitCode::from(1);
                }
            }
            "exit" => {
                return server.exit_code();
            }
            "textDocument/didOpen" => {
                if let Some(td) = params.get("textDocument")
                    && let (Some(uri), Some(text)) = (
                        td.get("uri").and_then(|v| v.as_str()),
                        td.get("text").and_then(|v| v.as_str()),
                    )
                {
                    let diags = server.analyze_and_store(uri, text.to_string());
                    let _ = write_notification(
                        &mut writer,
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "diagnostics": diags }),
                    );
                }
            }
            "textDocument/didChange" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(|u| u.as_str())
                    && let Some(text) = params
                        .get("contentChanges")
                        .and_then(|c| c.as_array())
                        .and_then(|arr| arr.last())
                        .and_then(|item| item.get("text"))
                        .and_then(|t| t.as_str())
                {
                    let diags = server.analyze_and_store(uri, text.to_string());
                    let _ = write_notification(
                        &mut writer,
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "diagnostics": diags }),
                    );
                }
            }
            "textDocument/didSave" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(|u| u.as_str())
                    && let Some(diags) = server.handle_did_save(
                        uri,
                        params.get("text").and_then(|t| t.as_str()),
                    )
                {
                    let _ = write_notification(
                        &mut writer,
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "diagnostics": diags }),
                    );
                }
            }
            "textDocument/didClose" => {
                if let Some(uri) = params
                    .get("textDocument")
                    .and_then(|td| td.get("uri"))
                    .and_then(|u| u.as_str())
                {
                    server.handle_did_close(uri);
                    let _ = write_notification(
                        &mut writer,
                        "textDocument/publishDiagnostics",
                        json!({ "uri": uri, "diagnostics": [] }),
                    );
                }
            }
            "textDocument/definition" => {
                if let Some(req_id) = id {
                    let result = server.handle_definition(&params);
                    if write_response(&mut writer, req_id, result).is_err() {
                        return ExitCode::from(1);
                    }
                }
            }
            "textDocument/hover" => {
                if let Some(req_id) = id {
                    let result = server.handle_hover(&params);
                    if write_response(&mut writer, req_id, result).is_err() {
                        return ExitCode::from(1);
                    }
                }
            }
            "textDocument/documentSymbol" => {
                if let Some(req_id) = id {
                    let result = server.handle_document_symbols(&params);
                    if write_response(&mut writer, req_id, result).is_err() {
                        return ExitCode::from(1);
                    }
                }
            }
            "textDocument/completion" => {
                if let Some(req_id) = id {
                    let result = server.handle_completion(&params);
                    if write_response(&mut writer, req_id, result).is_err() {
                        return ExitCode::from(1);
                    }
                }
            }
            _ => {
                // Unknown notification -> ignore; unknown request -> MethodNotFound (-32601)
                if let Some(req_id) = id {
                    let _ = write_error(
                        &mut writer,
                        req_id,
                        -32601,
                        &format!("Method not found: {method}"),
                    );
                }
            }
        }
    }

    ExitCode::SUCCESS
}
