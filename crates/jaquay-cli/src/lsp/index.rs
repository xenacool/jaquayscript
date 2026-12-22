//! Line-oriented source declaration index and UTF-16 position helpers for `jaquay lsp`.

use serde_json::{Value as JsonValue, json};
use std::collections::HashMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum DeclKind {
    Enum,
    EnumMember,
    Region,
    StateVar,
    Phase,
    PhaseBand,
    Clock,
    Build,
    Chain,
    Tag,
    Actor,
    Action,
    DialogueNode,
    PassiveCheck,
    InlineCheck,
    Property,
}

impl DeclKind {
    /// Standard LSP `SymbolKind` integer values.
    pub(super) fn lsp_symbol_kind(self) -> u32 {
        match self {
            DeclKind::Enum => 10,         // Enum
            DeclKind::EnumMember | DeclKind::PhaseBand => 22, // EnumMember
            DeclKind::Region => 3,        // Namespace
            DeclKind::StateVar | DeclKind::Phase => 13, // Variable
            DeclKind::Clock | DeclKind::Actor => 23, // Struct
            DeclKind::Build => 19,        // Object
            DeclKind::Chain | DeclKind::PassiveCheck | DeclKind::InlineCheck => 24, // Event
            DeclKind::Tag => 14,          // Constant
            DeclKind::Action => 12,       // Function
            DeclKind::DialogueNode => 5,  // Class
            DeclKind::Property => 7,      // Property
        }
    }

    /// Standard LSP `CompletionItemKind` integer values.
    pub(super) fn lsp_completion_kind(self) -> u32 {
        match self {
            DeclKind::Enum => 13,         // Enum
            DeclKind::EnumMember | DeclKind::PhaseBand => 20, // EnumMember
            DeclKind::Region => 9,        // Module
            DeclKind::StateVar | DeclKind::Phase => 6, // Variable
            DeclKind::Clock | DeclKind::Actor | DeclKind::Build => 22, // Struct
            DeclKind::Chain | DeclKind::PassiveCheck | DeclKind::InlineCheck => 23, // Event
            DeclKind::Tag => 21,          // Constant
            DeclKind::Action => 3,        // Function
            DeclKind::DialogueNode => 7,  // Class
            DeclKind::Property => 10,     // Property
        }
    }

    pub(super) fn label(self) -> &'static str {
        match self {
            DeclKind::Enum => "enum",
            DeclKind::EnumMember => "enum variant",
            DeclKind::Region => "region",
            DeclKind::StateVar => "state variable",
            DeclKind::Phase => "phase",
            DeclKind::PhaseBand => "phase band",
            DeclKind::Clock => "clock",
            DeclKind::Build => "build profile",
            DeclKind::Chain => "skill chain",
            DeclKind::Tag => "tag",
            DeclKind::Actor => "actor",
            DeclKind::Action => "action",
            DeclKind::DialogueNode => "dialogue node",
            DeclKind::PassiveCheck => "passive check",
            DeclKind::InlineCheck => "inline check",
            DeclKind::Property => "property",
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct LspRange {
    pub(super) line: u32,
    pub(super) start_char: u32,
    pub(super) end_char: u32,
}

impl LspRange {
    pub(super) fn to_json(&self) -> JsonValue {
        json!({
            "start": { "line": self.line, "character": self.start_char },
            "end": { "line": self.line, "character": self.end_char },
        })
    }
}

#[derive(Debug, Clone)]
pub(super) struct SymbolDecl {
    pub(super) name: String,
    pub(super) kind: DeclKind,
    pub(super) detail: String,
    pub(super) range: LspRange,
    /// Full line range for `DocumentSymbol.range` (contains `selectionRange`).
    pub(super) line_range: LspRange,
}

#[derive(Debug, Clone, Default)]
pub(super) struct SourceIndex {
    pub(super) decls: Vec<SymbolDecl>,
    pub(super) by_name: HashMap<String, Vec<usize>>,
    /// Keyed by `"{NodeTitle} -> {ChoiceLabel}"` (matching `CheckReport::unreachable_choices`).
    pub(super) choice_ranges: HashMap<String, LspRange>,
    /// Inclusive 0-based `(start_line, end_line)` spans of dialogue bodies (`---` .. `===`).
    pub(super) dialogue_body_spans: Vec<(u32, u32)>,
    /// Line lengths in UTF-16 code units (for clamping parse error ranges).
    pub(super) line_utf16_lens: Vec<u32>,
}

impl SourceIndex {
    pub(super) fn build(src: &str) -> Self {
        let mut idx = SourceIndex::default();
        let mut in_state_block = false;
        let mut state_brace_depth: i32 = 0;
        let mut dialogue_body_start: Option<u32> = None;
        let mut current_node_title: Option<String> = None;

        for (line_num, raw_line) in src.lines().enumerate() {
            let line_u32 = line_num as u32;
            let full_utf16 = utf16_len(raw_line);
            idx.line_utf16_lens.push(full_utf16);

            let line_no_comment = strip_line_comment(raw_line);
            let trimmed = line_no_comment.trim();
            if trimmed.is_empty() {
                continue;
            }

            if let Some(start_line) = dialogue_body_start {
                if trimmed == "===" {
                    idx.dialogue_body_spans.push((start_line, line_u32));
                    dialogue_body_start = None;
                    current_node_title = None;
                    continue;
                }
                if let Some(ref title) = current_node_title {
                    if let Some(after_arrow) = trimmed.strip_prefix("->") {
                        let label = extract_choice_label(after_arrow);
                        if !label.is_empty() {
                            let start_byte = raw_line.find("->").unwrap_or(0);
                            let end_byte = raw_line.trim_end().len().max(start_byte + 2);
                            let key = format!("{title} -> {label}");
                            idx.choice_ranges.entry(key).or_insert(LspRange {
                                line: line_u32,
                                start_char: utf16_col(raw_line, start_byte),
                                end_char: utf16_col(raw_line, end_byte),
                            });
                        }
                    }
                    // Index `<<passive Name ...>>` / `<<antipassive Name ...>>`
                    for kw in ["passive", "antipassive"] {
                        if let Some((name, start_byte)) =
                            find_directive_ident(line_no_comment, kw)
                        {
                            idx.push_line_decl(
                                raw_line,
                                line_u32,
                                full_utf16,
                                name,
                                start_byte,
                                DeclKind::PassiveCheck,
                                format!("<<{kw} {name}>> ({title})"),
                            );
                        }
                    }
                    // Index `<<white_check Name ...>>`, `<<red_check Name ...>>`, `<<check Name ...>>`
                    for kw in ["white_check", "red_check", "check"] {
                        if let Some((name, start_byte)) =
                            find_directive_ident(line_no_comment, kw)
                        {
                            idx.push_line_decl(
                                raw_line,
                                line_u32,
                                full_utf16,
                                name,
                                start_byte,
                                DeclKind::InlineCheck,
                                format!("<<{kw} {name}>> ({title})"),
                            );
                        }
                    }
                }
                continue;
            }

            if trimmed == "---" && current_node_title.is_some() {
                dialogue_body_start = Some(line_u32);
                continue;
            }

            if in_state_block {
                for ch in line_no_comment.chars() {
                    if ch == '{' {
                        state_brace_depth += 1;
                    } else if ch == '}' {
                        state_brace_depth -= 1;
                    }
                }
                if let Some(colon_pos) = line_no_comment.find(':') {
                    let lhs = line_no_comment[..colon_pos].trim();
                    if is_ident(lhs) {
                        let start_byte = find_ident_byte(raw_line, lhs).unwrap_or(0);
                        idx.push_line_decl(
                            raw_line,
                            line_u32,
                            full_utf16,
                            lhs,
                            start_byte,
                            DeclKind::StateVar,
                            trimmed.trim_end_matches(';').to_string(),
                        );
                    }
                }
                if state_brace_depth <= 0 {
                    in_state_block = false;
                    state_brace_depth = 0;
                }
                continue;
            }

            // `state {`
            if trimmed.starts_with("state") && trimmed[5..].trim_start().starts_with('{') {
                let mut depth = 0i32;
                for ch in line_no_comment.chars() {
                    if ch == '{' {
                        depth += 1;
                    } else if ch == '}' {
                        depth -= 1;
                    }
                }
                if depth > 0 {
                    in_state_block = true;
                    state_brace_depth = depth;
                }
                continue;
            }

            // `enum Name { A, B }`
            if let Some(rest) = strip_keyword(trimmed, "enum") {
                if let Some(name) = first_ident(rest) {
                    if let Some(start_byte) = find_ident_byte(raw_line, name) {
                        idx.push_line_decl(
                            raw_line,
                            line_u32,
                            full_utf16,
                            name,
                            start_byte,
                            DeclKind::Enum,
                            format!("enum {name}"),
                        );
                    }
                    idx.index_brace_items(
                        raw_line,
                        line_no_comment,
                        line_u32,
                        DeclKind::EnumMember,
                        |v| format!("{name}::{v}"),
                    );
                }
                continue;
            }

            // `region A, B, C;`
            if let Some(rest) = strip_keyword(trimmed, "region") {
                let body = rest.trim_end_matches(';');
                let mut search_from = raw_line.find("region").map(|p| p + 6).unwrap_or(0);
                for part in body.split(',') {
                    let r = part.trim();
                    if is_ident(r)
                        && let Some(rel) = raw_line[search_from..].find(r)
                    {
                        let start_byte = search_from + rel;
                        search_from = start_byte + r.len();
                        idx.push_span_decl(
                            raw_line,
                            line_u32,
                            r,
                            start_byte,
                            DeclKind::Region,
                            format!("region {r}"),
                        );
                    }
                }
                continue;
            }

            // `phase [non_monotonic] <var_name> [{ Band1, Band2 } | thresholds (...)]`
            if let Some(rest) = strip_keyword(trimmed, "phase") {
                let rest = strip_keyword(rest, "non_monotonic").unwrap_or(rest);
                if let Some(name) = first_ident(rest) {
                    if let Some(start_byte) = find_ident_byte(raw_line, name) {
                        idx.push_line_decl(
                            raw_line,
                            line_u32,
                            full_utf16,
                            name,
                            start_byte,
                            DeclKind::Phase,
                            trimmed.trim_end_matches(';').to_string(),
                        );
                    }
                    idx.index_brace_items(
                        raw_line,
                        line_no_comment,
                        line_u32,
                        DeclKind::PhaseBand,
                        |b| format!("phase {name}::{b}"),
                    );
                }
                continue;
            }

            // Simple `<kw> Name ...` top-level blocks (`clock`, `build`, `chain`, `actor`, `tag`)
            if let Some((kind, name, detail)) = parse_named_top_decl(trimmed) {
                if let Some(start_byte) = find_ident_byte(raw_line, name) {
                    idx.push_line_decl(
                        raw_line,
                        line_u32,
                        full_utf16,
                        name,
                        start_byte,
                        kind,
                        detail,
                    );
                }
                continue;
            }

            // `[host] action Name(...)`
            let action_rest = strip_keyword(trimmed, "host")
                .and_then(|r| strip_keyword(r, "action"))
                .map(|r| (true, r))
                .or_else(|| strip_keyword(trimmed, "action").map(|r| (false, r)));
            if let Some((is_host, rest)) = action_rest {
                if let Some(name) = first_ident(rest)
                    && let Some(start_byte) = find_ident_byte(raw_line, name)
                {
                    let detail = if is_host {
                        format!("host action {name}")
                    } else {
                        format!("action {name}")
                    };
                    idx.push_line_decl(
                        raw_line,
                        line_u32,
                        full_utf16,
                        name,
                        start_byte,
                        DeclKind::Action,
                        detail,
                    );
                }
                continue;
            }

            // `[ambient] title: NodeName`
            let (is_ambient, title_line) = match strip_keyword(trimmed, "ambient") {
                Some(rest) => (true, rest),
                None => (false, trimmed),
            };
            if let Some(rest) = title_line.strip_prefix("title:") {
                let name = rest.trim();
                if is_ident(name) {
                    current_node_title = Some(name.to_string());
                    if let Some(start_byte) = find_ident_byte(raw_line, name) {
                        let detail = if is_ambient {
                            format!("ambient dialogue node {name}")
                        } else {
                            format!("dialogue node {name}")
                        };
                        idx.push_line_decl(
                            raw_line,
                            line_u32,
                            full_utf16,
                            name,
                            start_byte,
                            DeclKind::DialogueNode,
                            detail,
                        );
                    }
                }
                continue;
            }

            // `missable_after(<cond>) [strict] <Name> ...`
            if let Some(name) = parse_missable_after_name(trimmed) {
                if let Some(start_byte) = find_ident_byte(raw_line, name) {
                    idx.push_line_decl(
                        raw_line,
                        line_u32,
                        full_utf16,
                        name,
                        start_byte,
                        DeclKind::Property,
                        format!("missable_after {name}"),
                    );
                }
                continue;
            }

            // Properties: invariant, transition_invariant, deadlock_free, reachable, no_softlock, ...
            for kw in [
                "invariant",
                "transition_invariant",
                "deadlock_free",
                "reachable",
                "no_softlock",
                "failsafe_completable",
                "rest_safe",
                "deadline_feasible",
                "co_reachable",
                "mutually_exclusive",
                "meaningful_choice",
                "reaction_coverage",
                "prob_min",
                "prob_max",
                "choice_impact",
                "ctl",
                "temporal",
            ] {
                if let Some(rest) = strip_keyword(trimmed, kw) {
                    if let Some(name) = first_ident(rest)
                        && let Some(start_byte) = find_ident_byte(raw_line, name)
                    {
                        idx.push_line_decl(
                            raw_line,
                            line_u32,
                            full_utf16,
                            name,
                            start_byte,
                            DeclKind::Property,
                            format!("{kw} {name}"),
                        );
                    }
                    break;
                }
            }
        }

        // Handle an unclosed dialogue body at EOF (e.g., while editing mid-node)
        if let Some(start_line) = dialogue_body_start {
            let last_line = idx.line_utf16_lens.len().saturating_sub(1) as u32;
            idx.dialogue_body_spans.push((start_line, last_line));
        }

        idx
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn push_line_decl(
        &mut self,
        raw_line: &str,
        line: u32,
        full_utf16: u32,
        name: &str,
        start_byte: usize,
        kind: DeclKind,
        detail: String,
    ) {
        self.push_decl(SymbolDecl {
            name: name.to_string(),
            kind,
            detail,
            range: LspRange {
                line,
                start_char: utf16_col(raw_line, start_byte),
                end_char: utf16_col(raw_line, start_byte + name.len()),
            },
            line_range: LspRange {
                line,
                start_char: 0,
                end_char: full_utf16,
            },
        });
    }

    pub(super) fn push_span_decl(
        &mut self,
        raw_line: &str,
        line: u32,
        name: &str,
        start_byte: usize,
        kind: DeclKind,
        detail: String,
    ) {
        let range = LspRange {
            line,
            start_char: utf16_col(raw_line, start_byte),
            end_char: utf16_col(raw_line, start_byte + name.len()),
        };
        self.push_decl(SymbolDecl {
            name: name.to_string(),
            kind,
            detail,
            line_range: range.clone(),
            range,
        });
    }

    pub(super) fn index_brace_items(
        &mut self,
        raw_line: &str,
        line_no_comment: &str,
        line: u32,
        kind: DeclKind,
        fmt_detail: impl Fn(&str) -> String,
    ) {
        if let (Some(lb), Some(rb)) = (line_no_comment.find('{'), line_no_comment.rfind('}'))
            && rb > lb
        {
            let inner = &line_no_comment[lb + 1..rb];
            let mut search_from = lb + 1;
            for part in inner.split(',') {
                let item = part.trim();
                if is_ident(item)
                    && let Some(rel) = raw_line[search_from..].find(item)
                {
                    let start_byte = search_from + rel;
                    search_from = start_byte + item.len();
                    self.push_span_decl(
                        raw_line,
                        line,
                        item,
                        start_byte,
                        kind,
                        fmt_detail(item),
                    );
                }
            }
        }
    }

    pub(super) fn push_decl(&mut self, decl: SymbolDecl) {
        let i = self.decls.len();
        self.by_name.entry(decl.name.clone()).or_default().push(i);
        self.decls.push(decl);
    }

    pub(super) fn lookup(&self, name: &str) -> Option<&SymbolDecl> {
        self.by_name
            .get(name)
            .and_then(|ids| ids.first())
            .map(|&i| &self.decls[i])
    }

    pub(super) fn lookup_kind(&self, name: &str, kind: DeclKind) -> Option<&SymbolDecl> {
        self.lookup_matching(name, |d| d.kind == kind)
    }

    pub(super) fn lookup_matching(
        &self,
        name: &str,
        pred: impl Fn(&SymbolDecl) -> bool,
    ) -> Option<&SymbolDecl> {
        self.by_name
            .get(name)?
            .iter()
            .map(|&i| &self.decls[i])
            .find(|d| pred(d))
    }

    pub(super) fn is_in_dialogue_body(&self, line_0based: u32) -> bool {
        self.dialogue_body_spans
            .iter()
            .any(|&(s, e)| line_0based > s && line_0based <= e)
    }

    pub(super) fn line_range(&self, line_0based: u32) -> LspRange {
        let len = self
            .line_utf16_lens
            .get(line_0based as usize)
            .copied()
            .unwrap_or(1)
            .max(1);
        LspRange {
            line: line_0based,
            start_char: 0,
            end_char: len,
        }
    }
}

fn parse_named_top_decl(trimmed: &str) -> Option<(DeclKind, &str, String)> {
    for (kw, kind, full_line_detail) in [
        ("clock", DeclKind::Clock, false),
        ("build", DeclKind::Build, false),
        ("chain", DeclKind::Chain, true),
        ("actor", DeclKind::Actor, false),
        ("tag", DeclKind::Tag, true),
    ] {
        if let Some(rest) = strip_keyword(trimmed, kw)
            && let Some(name) = first_ident(rest)
        {
            let detail = if full_line_detail {
                trimmed.trim_end_matches(';').to_string()
            } else {
                format!("{kw} {name}")
            };
            return Some((kind, name, detail));
        }
    }
    None
}

fn parse_missable_after_name(trimmed: &str) -> Option<&str> {
    let rest = trimmed.strip_prefix("missable_after")?;
    let after_kw = rest.trim_start();
    if rest.len() == after_kw.len() && !after_kw.starts_with('(') {
        return None;
    }
    let after_cond = if after_kw.starts_with('(') {
        let mut depth = 0i32;
        let mut close_pos = None;
        for (i, ch) in after_kw.char_indices() {
            match ch {
                '(' => depth += 1,
                ')' => {
                    depth -= 1;
                    if depth == 0 {
                        close_pos = Some(i);
                        break;
                    }
                }
                _ => {}
            }
        }
        after_kw[close_pos? + 1..].trim_start()
    } else {
        return None;
    };
    let after_strict = strip_keyword(after_cond, "strict").unwrap_or(after_cond);
    first_ident(after_strict)
}

fn find_directive_ident<'a>(line: &'a str, kw: &str) -> Option<(&'a str, usize)> {
    let pat = format!("<<{kw}");
    let mut search = 0usize;
    while let Some(rel) = line[search..].find(&pat) {
        let after_kw = search + rel + pat.len();
        let rest = &line[after_kw..];
        if rest.starts_with(char::is_whitespace) {
            let trimmed = rest.trim_start();
            let ws_len = rest.len() - trimmed.len();
            if let Some(name) = first_ident(trimmed) {
                return Some((name, after_kw + ws_len));
            }
        }
        search = after_kw;
    }
    None
}

pub(super) fn strip_line_comment(line: &str) -> &str {
    match line.find("//") {
        Some(pos) => &line[..pos],
        None => line,
    }
}

pub(super) fn strip_keyword<'a>(s: &'a str, kw: &str) -> Option<&'a str> {
    let rest = s.strip_prefix(kw)?;
    if rest.starts_with(char::is_whitespace) {
        Some(rest.trim_start())
    } else {
        None
    }
}

pub(super) fn is_ident_char(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

fn is_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_') && chars.all(is_ident_char)
}

pub(super) fn first_ident(s: &str) -> Option<&str> {
    let end = s
        .char_indices()
        .find(|(_, c)| !is_ident_char(*c))
        .map(|(i, _)| i)
        .unwrap_or(s.len());
    let candidate = &s[..end];
    if is_ident(candidate) {
        Some(candidate)
    } else {
        None
    }
}

pub(super) fn find_ident_byte(line: &str, ident: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut start = 0usize;
    while let Some(rel) = line[start..].find(ident) {
        let pos = start + rel;
        let end = pos + ident.len();
        let left_ok = pos == 0 || !is_ident_char(bytes[pos - 1] as char);
        let right_ok = end == bytes.len() || !is_ident_char(bytes[end] as char);
        if left_ok && right_ok {
            return Some(pos);
        }
        start = pos + 1;
    }
    None
}

pub(super) fn extract_choice_label(after_arrow: &str) -> String {
    let mut text = after_arrow.trim();
    if let Some(pos) = text.find("<<") {
        text = text[..pos].trim();
    }
    if let Some(pos) = text.find('#') {
        text = text[..pos].trim();
    }
    text.to_string()
}

pub(super) fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

pub(super) fn utf16_col(line: &str, byte_offset: usize) -> u32 {
    let clamped = byte_offset.min(line.len());
    line[..clamped].encode_utf16().count() as u32
}

pub(super) fn utf16_to_byte(line: &str, char_utf16: u32) -> usize {
    let mut cur_utf16 = 0u32;
    for (b, ch) in line.char_indices() {
        let w = ch.len_utf16() as u32;
        if cur_utf16 + w > char_utf16 {
            return b;
        }
        cur_utf16 += w;
    }
    line.len()
}

pub(super) fn word_span_at_position(src: &str, line_0based: u32, char_utf16: u32) -> Option<(String, &str, usize)> {
    let line = src.lines().nth(line_0based as usize)?;
    let mut byte_idx = utf16_to_byte(line, char_utf16);

    let bytes = line.as_bytes();
    if byte_idx >= bytes.len() {
        if byte_idx > 0 && is_ident_char(bytes[byte_idx - 1] as char) {
            byte_idx -= 1;
        } else {
            return None;
        }
    }
    if !is_ident_char(bytes[byte_idx] as char) {
        if byte_idx > 0 && is_ident_char(bytes[byte_idx - 1] as char) {
            byte_idx -= 1;
        } else {
            return None;
        }
    }

    let mut start = byte_idx;
    while start > 0 && is_ident_char(bytes[start - 1] as char) {
        start -= 1;
    }
    let mut end = byte_idx;
    while end < bytes.len() && is_ident_char(bytes[end] as char) {
        end += 1;
    }
    let word = &line[start..end];
    if is_ident(word) {
        Some((word.to_string(), line, start))
    } else {
        None
    }
}

