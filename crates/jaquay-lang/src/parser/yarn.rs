//! Yarn Spinner–inspired dialogue node, choice, command, and interpolation parser.

use super::expr::{
    parse_expr, parse_expr_str, parse_match_scrutinees, parse_match_tuple_pattern,
    parse_requires_clause_str,
};
use super::lexer::{ParseError, TokKind, TokStream, lex};
use super::spec_sub::{parse_assign_op, parse_emit_call};
use crate::ast::*;

pub(super) fn parse_yarn_node(start_line: usize, lines: &[&str]) -> Result<DialogueNode, ParseError> {
    let mut i = 0usize;
    let mut title = String::new();
    let mut ambient = false;
    let mut location = None;
    let mut requires = Vec::new();
    let mut ensures = None;
    let mut modifies = Vec::new();
    let mut decreases = None;
    let mut tags = Vec::new();

    // Parse headers until `---`
    let mut found_sep = false;
    while i < lines.len() {
        let line_no = start_line + i;
        let trimmed = lines[i].trim();
        if trimmed == "---" {
            found_sep = true;
            i += 1;
            break;
        }
        if trimmed.is_empty() || trimmed.starts_with("//") {
            i += 1;
            continue;
        }
        let (key, val) = trimmed.split_once(':').ok_or_else(|| ParseError::Syntax {
            line: line_no,
            message: format!("expected 'key: value' in dialogue header, got '{trimmed}'"),
        })?;
        let key = key.trim();
        let val = val.trim();
        let is_ambient_title = key
            .strip_prefix("ambient")
            .is_some_and(|rest| !rest.is_empty() && rest.trim() == "title");
        if is_ambient_title {
            ambient = true;
            title = val.to_string();
            i += 1;
            continue;
        }
        match key {
            "title" => title = val.to_string(),
            "ambient" => match val {
                "true" => ambient = true,
                "false" => ambient = false,
                other => {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "dialogue header 'ambient:' expects 'true' or 'false', got '{other}'"
                        ),
                    });
                }
            },
            "location" => location = Some(val.to_string()),
            "requires" => {
                requires.push(parse_requires_clause_str(val, line_no)?);
            }
            "ensures" => {
                let e = parse_expr_str(val, line_no)?;
                ensures = Some(match ensures {
                    Some(prev) => Expr::Binary(BinaryOp::And, Box::new(prev), Box::new(e)),
                    None => e,
                });
            }
            "modifies" => {
                for item in val.split(',') {
                    let s = item.trim();
                    if !s.is_empty() {
                        modifies.push(s.to_string());
                    }
                }
            }
            "decreases" => {
                decreases = Some(parse_expr_str(val, line_no)?);
            }
            "tags" => {
                for item in val.split_whitespace() {
                    tags.push(item.to_string());
                }
            }
            other => {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("unknown dialogue node header '{other}'"),
                });
            }
        }
        i += 1;
    }

    if !found_sep || title.is_empty() {
        return Err(ParseError::Syntax {
            line: start_line,
            message: "dialogue node missing 'title:' or '---' body delimiter".into(),
        });
    }

    // Collect body lines until `===`
    let body_start = i;
    let mut body_end = None;
    while i < lines.len() {
        if lines[i].trim() == "===" {
            body_end = Some(i);
            break;
        }
        i += 1;
    }
    let body_end = body_end.ok_or_else(|| ParseError::Syntax {
        line: start_line,
        message: format!("dialogue node '{title}' missing closing '==='"),
    })?;

    let body_slice: Vec<(usize, &str)> = (body_start..body_end)
        .map(|idx| (start_line + idx, lines[idx]))
        .collect();
    let mut cursor = 0usize;
    let body = parse_yarn_block(&body_slice, &mut cursor, 0, StopMode::None)?;

    Ok(DialogueNode {
        title,
        ambient,
        location,
        requires,
        ensures,
        modifies,
        decreases,
        tags,
        body,
    })
}

pub(super) fn parse_interject_node(
    start_line: usize,
    lines: &[&str],
) -> Result<InterjectDecl, ParseError> {
    let mut i = 0usize;
    let mut actor = String::new();
    let mut slot = String::new();
    let mut cond: Option<Expr> = None;
    let mut once = false;

    let mut found_sep = false;
    while i < lines.len() {
        let line_no = start_line + i;
        let trimmed = lines[i].trim();
        if trimmed == "---" {
            found_sep = true;
            i += 1;
            break;
        }
        if trimmed.is_empty() || trimmed.starts_with("//") {
            i += 1;
            continue;
        }
        let (key, val) = trimmed.split_once(':').ok_or_else(|| ParseError::Syntax {
            line: line_no,
            message: format!("expected 'key: value' in interject header, got '{trimmed}'"),
        })?;
        let key = key.trim();
        let val = val.trim();
        match key {
            "interject" => actor = val.to_string(),
            "at" | "slot" => slot = val.to_string(),
            "when" | "requires" => {
                let e = parse_expr_str(val, line_no)?;
                cond = Some(match cond {
                    Some(prev) => Expr::Binary(BinaryOp::And, Box::new(prev), Box::new(e)),
                    None => e,
                });
            }
            "once" => match val {
                "true" => once = true,
                "false" => once = false,
                other => {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "interject header 'once:' expects 'true' or 'false', got '{other}'"
                        ),
                    });
                }
            },
            other => {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!(
                        "unknown interject header '{other}' (expected interject, at, when, or once)"
                    ),
                });
            }
        }
        i += 1;
    }

    if !found_sep || actor.is_empty() || slot.is_empty() {
        return Err(ParseError::Syntax {
            line: start_line,
            message: "interject block requires 'interject: <Actor>', 'at: <Slot>', and '---' delimiter".into(),
        });
    }

    let body_start = i;
    let mut body_end = None;
    while i < lines.len() {
        if lines[i].trim() == "===" {
            body_end = Some(i);
            break;
        }
        i += 1;
    }
    let body_end = body_end.ok_or_else(|| ParseError::Syntax {
        line: start_line,
        message: format!("interject block for '{actor}' at '{slot}' missing closing '==='"),
    })?;

    let body_slice: Vec<(usize, &str)> = (body_start..body_end)
        .map(|idx| (start_line + idx, lines[idx]))
        .collect();
    let mut cursor = 0usize;
    let body = parse_yarn_block(&body_slice, &mut cursor, 0, StopMode::None)?;

    Ok(InterjectDecl {
        actor,
        slot,
        cond,
        once,
        body,
        line: start_line,
        source_file: None,
    })
}

fn indent_of(line: &str) -> usize {
    line.chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .map(|c| if c == '\t' { 4 } else { 1 })
        .sum()
}

fn strip_yarn_comment(line: &str) -> &str {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    let mut in_str = false;
    while i < bytes.len() {
        let b = bytes[i];
        if in_str {
            if b == b'\\' && i + 1 < bytes.len() {
                i += 2;
                continue;
            }
            if b == b'"' {
                in_str = false;
            }
            i += 1;
            continue;
        }
        if b == b'"' {
            in_str = true;
            i += 1;
            continue;
        }
        if b == b'/' && i + 1 < bytes.len() && bytes[i + 1] == b'/' {
            return &line[..i];
        }
        i += 1;
    }
    line
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StopMode {
    None,
    IfBranch,
    CheckBranch,
    MatchBranch,
    InterjectEnd,
    PassiveEnd,
    AntiPassiveEnd,
}

fn parse_yarn_block(
    lines: &[(usize, &str)],
    cursor: &mut usize,
    min_indent: usize,
    stop_mode: StopMode,
) -> Result<Vec<DialogueStmt>, ParseError> {
    let mut stmts = Vec::new();

    while *cursor < lines.len() {
        let (line_no, raw) = lines[*cursor];
        let cleaned = strip_yarn_comment(raw);
        let trimmed = cleaned.trim();
        if trimmed.is_empty() {
            *cursor += 1;
            continue;
        }
        let ind = indent_of(cleaned);
        if ind < min_indent {
            break;
        }
        if stop_mode == StopMode::IfBranch
            && (trimmed.starts_with("<<elseif ")
                || trimmed == "<<else>>"
                || trimmed == "<<endif>>")
        {
            break;
        }
        if stop_mode == StopMode::CheckBranch
            && (trimmed == "<<pass>>" || trimmed == "<<fail>>" || trimmed == "<<endcheck>>")
        {
            break;
        }
        if stop_mode == StopMode::MatchBranch
            && (trimmed.starts_with("<<case ")
                || trimmed == "<<default>>"
                || trimmed == "<<endmatch>>")
        {
            break;
        }
        if stop_mode == StopMode::InterjectEnd && trimmed == "<<endinterject>>" {
            break;
        }
        if stop_mode == StopMode::PassiveEnd && trimmed == "<<endpassive>>" {
            break;
        }
        if stop_mode == StopMode::AntiPassiveEnd && trimmed == "<<endantipassive>>" {
            break;
        }

        // Shortcut choices: group consecutive `->` options at the same indent
        if trimmed.starts_with("->") {
            let choice_indent = ind;
            let mut choices = Vec::new();
            while *cursor < lines.len() {
                let (c_line, c_raw) = lines[*cursor];
                let c_clean = strip_yarn_comment(c_raw);
                let c_trim = c_clean.trim();
                if c_trim.is_empty() {
                    *cursor += 1;
                    continue;
                }
                let c_ind = indent_of(c_clean);
                if c_ind != choice_indent || !c_trim.starts_with("->") {
                    break;
                }
                let (label, cond, once, header_check) = parse_choice_header(&c_trim[2..], c_line)?;
                *cursor += 1;
                let body = if let Some(mut spec) = header_check {
                    let (pass_body, fail_body) = parse_check_branches(
                        lines,
                        cursor,
                        choice_indent + 1,
                        c_line,
                        &mut spec,
                    )?;
                    vec![DialogueStmt::InlineCheck {
                        name: spec.name,
                        kind: spec.kind,
                        pass_prob: spec.pass_prob,
                        prob_rules: spec.prob_rules,
                        modifiers: spec.modifiers,
                        pass_body,
                        fail_body,
                    }]
                } else {
                    parse_yarn_block(lines, cursor, choice_indent + 1, StopMode::None)?
                };
                choices.push(DialogueChoice {
                    label,
                    cond,
                    once,
                    body,
                });
            }
            stmts.push(DialogueStmt::ChoiceGroup(choices));
            continue;
        }

        // Commands: `<<...>>`
        if trimmed.starts_with("<<") && trimmed.ends_with(">>") {
            let cmd = trimmed[2..trimmed.len() - 2].trim();
            if let Some(cond_src) = cmd.strip_prefix("if ") {
                let mut branches = Vec::new();
                let mut cond = parse_expr_str(cond_src, line_no)?;
                *cursor += 1;
                let mut body = parse_yarn_block(lines, cursor, min_indent, StopMode::IfBranch)?;
                branches.push((cond, body));

                let mut else_body = Vec::new();
                loop {
                    if *cursor >= lines.len() {
                        return Err(ParseError::Syntax {
                            line: line_no,
                            message: "unclosed '<<if>>' block (expected '<<endif>>')".into(),
                        });
                    }
                    let (b_line, b_raw) = lines[*cursor];
                    let b_trim = strip_yarn_comment(b_raw).trim();
                    if let Some(rest) = b_trim
                        .strip_prefix("<<elseif ")
                        .and_then(|s| s.strip_suffix(">>"))
                    {
                        cond = parse_expr_str(rest, b_line)?;
                        *cursor += 1;
                        body = parse_yarn_block(lines, cursor, min_indent, StopMode::IfBranch)?;
                        branches.push((cond, body));
                    } else if b_trim == "<<else>>" {
                        *cursor += 1;
                        else_body = parse_yarn_block(lines, cursor, min_indent, StopMode::IfBranch)?;
                    } else if b_trim == "<<endif>>" {
                        *cursor += 1;
                        break;
                    } else {
                        return Err(ParseError::Syntax {
                            line: b_line,
                            message: format!("expected <<elseif>>, <<else>>, or <<endif>>, got '{b_trim}'"),
                        });
                    }
                }
                stmts.push(DialogueStmt::If {
                    branches,
                    else_body,
                });
                continue;
            }
            if let Some(match_rest) = cmd.strip_prefix("match ") {
                let toks = lex(match_rest, line_no)?;
                let mut mts = TokStream::new(toks);
                let scrutinees = parse_match_scrutinees(&mut mts)?;
                let exhaustive_reachable = mts.eat_kw("exhaustive_reachable");
                if !mts.at_eof() {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "unexpected token {:?} in <<match>> header",
                            mts.peek().kind
                        ),
                    });
                }
                let arity = scrutinees.len();
                *cursor += 1;
                let mut arms = Vec::new();
                let mut default_body = Vec::new();
                let mut has_default = false;
                loop {
                    // Skip blank/comment lines before first <<case>> or <<default>>
                    while *cursor < lines.len()
                        && strip_yarn_comment(lines[*cursor].1).trim().is_empty()
                    {
                        *cursor += 1;
                    }
                    if *cursor >= lines.len() {
                        return Err(ParseError::Syntax {
                            line: line_no,
                            message: "unclosed '<<match>>' block (expected '<<endmatch>>')".into(),
                        });
                    }
                    let (b_line, b_raw) = lines[*cursor];
                    let b_trim = strip_yarn_comment(b_raw).trim();
                    if let Some(pat_src) = b_trim
                        .strip_prefix("<<case ")
                        .and_then(|s| s.strip_suffix(">>"))
                    {
                        if has_default {
                            return Err(ParseError::Syntax {
                                line: b_line,
                                message: "'<<case>>' after '<<default>>' is unreachable".into(),
                            });
                        }
                        let ptoks = lex(pat_src, b_line)?;
                        let mut pts = TokStream::new(ptoks);
                        let pat = parse_match_tuple_pattern(&mut pts, arity)?;
                        if !pts.at_eof() {
                            return Err(ParseError::Syntax {
                                line: b_line,
                                message: format!(
                                    "unexpected trailing token {:?} in <<case>> pattern",
                                    pts.peek().kind
                                ),
                            });
                        }
                        *cursor += 1;
                        let body = parse_yarn_block(lines, cursor, min_indent, StopMode::MatchBranch)?;
                        match pat {
                            None => {
                                default_body = body;
                                has_default = true;
                            }
                            Some(pats) => arms.push((pats, body)),
                        }
                    } else if b_trim == "<<default>>" {
                        if has_default {
                            return Err(ParseError::Syntax {
                                line: b_line,
                                message: "duplicate '<<default>>' in '<<match>>' block".into(),
                            });
                        }
                        *cursor += 1;
                        default_body =
                            parse_yarn_block(lines, cursor, min_indent, StopMode::MatchBranch)?;
                        has_default = true;
                    } else if b_trim == "<<endmatch>>" {
                        *cursor += 1;
                        break;
                    } else {
                        return Err(ParseError::Syntax {
                            line: b_line,
                            message: format!(
                                "expected <<case ...>>, <<default>>, or <<endmatch>>, got '{b_trim}'"
                            ),
                        });
                    }
                }
                stmts.push(DialogueStmt::Match {
                    scrutinees,
                    exhaustive_reachable,
                    arms,
                    default_body,
                    has_default,
                });
                continue;
            }
            if let Some(rest) = cmd.strip_prefix("interject ") {
                let (actor, cond, once) = parse_interject_header(rest.trim(), line_no)?;
                *cursor += 1;
                let body = parse_yarn_block(lines, cursor, min_indent, StopMode::InterjectEnd)?;
                if *cursor >= lines.len()
                    || strip_yarn_comment(lines[*cursor].1).trim() != "<<endinterject>>"
                {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "unclosed `<<interject {actor} ...>>` block (expected `<<endinterject>>`)"
                        ),
                    });
                }
                *cursor += 1;
                stmts.push(DialogueStmt::Interject {
                    actor,
                    cond,
                    once,
                    body,
                    line: line_no,
                });
                continue;
            }
            if let Some(rest) = cmd.strip_prefix("interject_slot ") {
                let (slot_name, max_triggers) = parse_interject_slot_cmd(rest.trim(), line_no)?;
                stmts.push(DialogueStmt::InterjectSlot {
                    name: slot_name,
                    max_triggers,
                    line: line_no,
                });
                *cursor += 1;
                continue;
            }
            if let Some(rest) = cmd.strip_prefix("passive ") {
                let (name, cond) = parse_passive_header(rest.trim(), "passive", line_no)?;
                *cursor += 1;
                let body = parse_yarn_block(lines, cursor, min_indent, StopMode::PassiveEnd)?;
                if *cursor >= lines.len()
                    || strip_yarn_comment(lines[*cursor].1).trim() != "<<endpassive>>"
                {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "unclosed `<<passive {name} ...>>` block (expected `<<endpassive>>`)"
                        ),
                    });
                }
                *cursor += 1;
                stmts.push(DialogueStmt::PassiveCheck {
                    name,
                    kind: PassiveCheckKind::Passive,
                    cond,
                    body,
                    line: line_no,
                });
                continue;
            }
            if let Some(rest) = cmd.strip_prefix("antipassive ") {
                let (name, cond) = parse_passive_header(rest.trim(), "antipassive", line_no)?;
                *cursor += 1;
                let body = parse_yarn_block(lines, cursor, min_indent, StopMode::AntiPassiveEnd)?;
                if *cursor >= lines.len()
                    || strip_yarn_comment(lines[*cursor].1).trim() != "<<endantipassive>>"
                {
                    return Err(ParseError::Syntax {
                        line: line_no,
                        message: format!(
                            "unclosed `<<antipassive {name} ...>>` block (expected `<<endantipassive>>`)"
                        ),
                    });
                }
                *cursor += 1;
                stmts.push(DialogueStmt::PassiveCheck {
                    name,
                    kind: PassiveCheckKind::AntiPassive,
                    cond,
                    body,
                    line: line_no,
                });
                continue;
            }
            if let Some(mut check_spec) = parse_check_command(cmd, line_no)? {
                *cursor += 1;
                let (pass_body, fail_body) =
                    parse_check_branches(lines, cursor, min_indent, line_no, &mut check_spec)?;
                stmts.push(DialogueStmt::InlineCheck {
                    name: check_spec.name,
                    kind: check_spec.kind,
                    pass_prob: check_spec.pass_prob,
                    prob_rules: check_spec.prob_rules,
                    modifiers: check_spec.modifiers,
                    pass_body,
                    fail_body,
                });
                continue;
            }
            stmts.push(parse_yarn_command(cmd, line_no)?);
            *cursor += 1;
            continue;
        }

        // Plain dialogue line: `Speaker: Text {expr} #tag #line:id`
        stmts.push(parse_dialogue_line(trimmed, line_no)?);
        *cursor += 1;
    }

    Ok(stmts)
}

fn parse_interject_header(
    rest: &str,
    line_no: usize,
) -> Result<(String, Option<Expr>, bool), ParseError> {
    let mut s = rest.trim();
    let mut once = false;
    if let Some(before) = s.strip_suffix(" once") {
        once = true;
        s = before.trim();
    } else if s.ends_with("\tonce") {
        once = true;
        s = s[..s.len() - 5].trim();
    }
    let (actor_part, cond) = if let Some((a, c)) = s.split_once(" when ") {
        let cond_expr = parse_expr_str(c.trim(), line_no)?;
        (a.trim(), Some(cond_expr))
    } else {
        (s.trim(), None)
    };
    if actor_part.is_empty()
        || !actor_part
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!(
                "expected actor name in `<<interject Actor [when <expr>] [once]>>`, got '{actor_part}'"
            ),
        });
    }
    Ok((actor_part.to_string(), cond, once))
}

fn parse_interject_slot_cmd(
    rest: &str,
    line_no: usize,
) -> Result<(String, Option<u8>), ParseError> {
    let parts: Vec<&str> = rest.split_whitespace().collect();
    match parts.as_slice() {
        [name] => Ok(((*name).to_string(), None)),
        [name, "max", n_str] => {
            let n: u8 = n_str.parse().map_err(|_| ParseError::Syntax {
                line: line_no,
                message: format!("invalid `max` count '{n_str}' in `<<interject_slot {rest}>>`"),
            })?;
            if n != 1 {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!(
                        "`<<interject_slot {name} max {n}>>`: only `max 1` (priority-first) or unbounded (omit `max`) is supported"
                    ),
                });
            }
            Ok(((*name).to_string(), Some(1)))
        }
        _ => Err(ParseError::Syntax {
            line: line_no,
            message: format!(
                "expected `<<interject_slot Name [max 1]>>`, got `<<interject_slot {rest}>>`"
            ),
        }),
    }
}

struct ParsedCheckHeader {
    name: String,
    kind: InlineCheckKind,
    pass_prob: Option<(u64, u64)>,
    prob_rules: Vec<CheckProbRuleDecl>,
    modifiers: Vec<CheckModifierDecl>,
}

fn parse_passive_header(
    rest: &str,
    kw: &str,
    line_no: usize,
) -> Result<(String, Expr), ParseError> {
    let (name_part, cond_part) = rest.split_once(" when ").ok_or_else(|| ParseError::Syntax {
        line: line_no,
        message: format!(
            "`<<{kw} Name when <expr>>>` requires a `when <expr>` guard, got `<<{kw} {rest}>>`"
        ),
    })?;
    let name = validate_check_name(name_part.trim(), line_no)?;
    let cond = parse_expr_str(cond_part.trim(), line_no)?;
    Ok((name, cond))
}

fn parse_unsigned_rational(ts: &mut TokStream, line_no: usize) -> Result<(u64, u64), ParseError> {
    let num = match ts.peek().kind {
        TokKind::Int(n) => {
            ts.bump();
            n
        }
        ref other => {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("expected probability numerator integer, found {other:?}"),
            });
        }
    };
    let den = if ts.eat(&TokKind::Slash) {
        match ts.peek().kind {
            TokKind::Int(d) => {
                ts.bump();
                d
            }
            ref other => {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("expected probability denominator integer, found {other:?}"),
                });
            }
        }
    } else {
        1
    };
    if num < 0 || den <= 0 || num > den {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!(
                "check pass probability must be in [0, 1] (`0 <= p <= q`, `q > 0`), got {num}/{den}"
            ),
        });
    }
    Ok((num as u64, den as u64))
}

fn parse_signed_modifier(
    ts: &mut TokStream,
    line_no: usize,
) -> Result<CheckModifierDecl, ParseError> {
    let sign: i64 = if ts.eat(&TokKind::Plus) {
        1
    } else if ts.eat(&TokKind::Minus) {
        -1
    } else {
        1
    };
    let raw_num = match ts.peek().kind {
        TokKind::Int(n) if n >= 0 => {
            ts.bump();
            n
        }
        ref other => {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("expected modifier numerator integer, found {other:?}"),
            });
        }
    };
    let den = if ts.eat(&TokKind::Slash) {
        match ts.peek().kind {
            TokKind::Int(d) if d > 0 => {
                ts.bump();
                d as u64
            }
            TokKind::Int(d) => {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("modifier denominator must be positive, got {d}"),
                });
            }
            ref other => {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("expected modifier denominator integer, found {other:?}"),
                });
            }
        }
    } else {
        1
    };
    let label = if matches!(ts.peek().kind, TokKind::Str(_)) {
        Some(ts.expect_str()?)
    } else {
        None
    };
    ts.expect_kw("when")?;
    let cond = parse_expr(ts)?;
    let delta_num = raw_num.checked_mul(sign).ok_or_else(|| ParseError::Syntax {
        line: line_no,
        message: "modifier numerator overflow".into(),
    })?;
    Ok(CheckModifierDecl {
        delta_num,
        delta_den: den,
        label,
        cond,
    })
}

fn parse_prob_when_str(rest: &str, line_no: usize) -> Result<CheckProbRuleDecl, ParseError> {
    let (cond_src, prob_src) = rest.rsplit_once("=>").ok_or_else(|| ParseError::Syntax {
        line: line_no,
        message: format!("expected `<<prob_when <cond> => p/q>>`, got `<<prob_when {rest}>>`"),
    })?;
    let cond = parse_expr_str(cond_src.trim(), line_no)?;
    let toks = lex(prob_src.trim(), line_no)?;
    let mut ts = TokStream::new(toks);
    let (num, den) = parse_unsigned_rational(&mut ts, line_no)?;
    if !ts.at_eof() {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!("unexpected trailing tokens in `<<prob_when {rest}>>`"),
        });
    }
    Ok(CheckProbRuleDecl { cond, num, den })
}

fn parse_check_trailing_clauses(
    ts: &mut TokStream,
    kind: &mut InlineCheckKind,
    pass_prob: &mut Option<(u64, u64)>,
    modifiers: &mut Vec<CheckModifierDecl>,
    check_name: &str,
    line_no: usize,
) -> Result<(), ParseError> {
    while !ts.at_eof() {
        if ts.eat_kw("reopen_on") {
            let InlineCheckKind::White { reopen_on, .. } = kind else {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!(
                        "`reopen_on` is only valid on white checks (check '{check_name}')"
                    ),
                });
            };
            reopen_on.push(parse_expr(ts)?);
            while ts.eat(&TokKind::Comma) {
                reopen_on.push(parse_expr(ts)?);
            }
        } else if ts.eat_kw("reopen_on_mods") {
            let InlineCheckKind::White { reopen_on_mods, .. } = kind else {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!(
                        "`reopen_on_mods` is only valid on white checks (check '{check_name}')"
                    ),
                });
            };
            *reopen_on_mods = true;
        } else if ts.eat_kw("prob") {
            if pass_prob.is_some() {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("duplicate `prob` clause on check '{check_name}'"),
                });
            }
            *pass_prob = Some(parse_unsigned_rational(ts, line_no)?);
        } else if ts.eat_kw("mod") {
            modifiers.push(parse_signed_modifier(ts, line_no)?);
        } else {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!(
                    "unexpected token {:?} in check '{check_name}' header",
                    ts.peek().kind
                ),
            });
        }
    }
    Ok(())
}

/// Parses `check Name [passive | red | white on <expr>] [reopen_on ...] [reopen_on_mods] [prob p/q] [mod ...]`,
/// `white_check Name on <expr> [...]`, or `red_check Name [...]`.
/// Returns `Ok(None)` if `cmd` is not a check command.
fn parse_check_command(
    cmd: &str,
    line_no: usize,
) -> Result<Option<ParsedCheckHeader>, ParseError> {
    if let Some(rest) = cmd.strip_prefix("white_check ") {
        let toks = lex(rest.trim(), line_no)?;
        let mut ts = TokStream::new(toks);
        let raw_name = ts.expect_ident()?;
        let name = validate_check_name(&raw_name, line_no)?;
        if !ts.eat_kw("on") {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!(
                    "white_check requires watermark expression: expected `<<white_check Name on <expr>>>`, got `<<{cmd}>>`"
                ),
            });
        }
        let watermark = parse_expr(&mut ts)?;
        let mut kind = InlineCheckKind::White {
            watermark,
            reopen_on: Vec::new(),
            reopen_on_mods: false,
        };
        let mut pass_prob = None;
        let mut modifiers = Vec::new();
        parse_check_trailing_clauses(&mut ts, &mut kind, &mut pass_prob, &mut modifiers, &name, line_no)?;
        return Ok(Some(ParsedCheckHeader {
            name,
            kind,
            pass_prob,
            prob_rules: Vec::new(),
            modifiers,
        }));
    }
    if let Some(rest) = cmd.strip_prefix("red_check ") {
        let toks = lex(rest.trim(), line_no)?;
        let mut ts = TokStream::new(toks);
        let raw_name = ts.expect_ident()?;
        let name = validate_check_name(&raw_name, line_no)?;
        let mut kind = InlineCheckKind::Red;
        let mut pass_prob = None;
        let mut modifiers = Vec::new();
        parse_check_trailing_clauses(&mut ts, &mut kind, &mut pass_prob, &mut modifiers, &name, line_no)?;
        return Ok(Some(ParsedCheckHeader {
            name,
            kind,
            pass_prob,
            prob_rules: Vec::new(),
            modifiers,
        }));
    }
    if let Some(rest) = cmd.strip_prefix("check ") {
        let toks = lex(rest.trim(), line_no)?;
        let mut ts = TokStream::new(toks);
        let raw_name = ts.expect_ident()?;
        let name = validate_check_name(&raw_name, line_no)?;
        let mut kind = if ts.eat_kw("passive") {
            InlineCheckKind::Passive
        } else if ts.eat_kw("red") {
            InlineCheckKind::Red
        } else if ts.eat_kw("white") {
            if !ts.eat_kw("on") {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: format!(
                        "white check requires `on <watermark_expr>`: expected `<<check {name} white on <expr>>>`"
                    ),
                });
            }
            let watermark = parse_expr(&mut ts)?;
            InlineCheckKind::White {
                watermark,
                reopen_on: Vec::new(),
                reopen_on_mods: false,
            }
        } else {
            InlineCheckKind::Passive
        };
        let mut pass_prob = None;
        let mut modifiers = Vec::new();
        parse_check_trailing_clauses(&mut ts, &mut kind, &mut pass_prob, &mut modifiers, &name, line_no)?;
        return Ok(Some(ParsedCheckHeader {
            name,
            kind,
            pass_prob,
            prob_rules: Vec::new(),
            modifiers,
        }));
    }
    Ok(None)
}

fn validate_check_name(raw: &str, line_no: usize) -> Result<String, ParseError> {
    if raw.is_empty()
        || !raw
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
        || !raw.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
    {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!("invalid check name '{raw}' (expected identifier)"),
        });
    }
    Ok(raw.to_string())
}

fn parse_check_branches(
    lines: &[(usize, &str)],
    cursor: &mut usize,
    min_indent: usize,
    start_line: usize,
    spec: &mut ParsedCheckHeader,
) -> Result<(Vec<DialogueStmt>, Vec<DialogueStmt>), ParseError> {
    let check_name = spec.name.clone();
    let mut pass_body: Option<Vec<DialogueStmt>> = None;
    let mut fail_body: Option<Vec<DialogueStmt>> = None;

    loop {
        while *cursor < lines.len() && strip_yarn_comment(lines[*cursor].1).trim().is_empty() {
            *cursor += 1;
        }
        if *cursor >= lines.len() {
            return Err(ParseError::Syntax {
                line: start_line,
                message: format!(
                    "unclosed check '{check_name}' (expected '<<pass>>', '<<fail>>', and '<<endcheck>>')"
                ),
            });
        }
        let (b_line, b_raw) = lines[*cursor];
        let b_clean = strip_yarn_comment(b_raw);
        let b_trim = b_clean.trim();
        let b_ind = indent_of(b_clean);
        if b_ind < min_indent {
            return Err(ParseError::Syntax {
                line: b_line,
                message: format!(
                    "unclosed check '{check_name}' before dedent (expected '<<endcheck>>')"
                ),
            });
        }
        if pass_body.is_none()
            && fail_body.is_none()
            && b_trim.starts_with("<<")
            && b_trim.ends_with(">>")
        {
            let inner = b_trim[2..b_trim.len() - 2].trim();
            if let Some(mod_rest) = inner.strip_prefix("mod ") {
                let toks = lex(mod_rest.trim(), b_line)?;
                let mut ts = TokStream::new(toks);
                let m = parse_signed_modifier(&mut ts, b_line)?;
                if !ts.at_eof() {
                    return Err(ParseError::Syntax {
                        line: b_line,
                        message: format!("unexpected trailing tokens in `<<mod {mod_rest}>>`"),
                    });
                }
                spec.modifiers.push(m);
                *cursor += 1;
                continue;
            }
            if let Some(pw_rest) = inner.strip_prefix("prob_when ") {
                spec.prob_rules.push(parse_prob_when_str(pw_rest.trim(), b_line)?);
                *cursor += 1;
                continue;
            }
            if let Some(ro_rest) = inner.strip_prefix("reopen_on ") {
                let InlineCheckKind::White { reopen_on, .. } = &mut spec.kind else {
                    return Err(ParseError::Syntax {
                        line: b_line,
                        message: format!(
                            "`<<reopen_on ...>>` is only valid on white checks (check '{check_name}')"
                        ),
                    });
                };
                let toks = lex(ro_rest.trim(), b_line)?;
                let mut ts = TokStream::new(toks);
                reopen_on.push(parse_expr(&mut ts)?);
                while ts.eat(&TokKind::Comma) {
                    reopen_on.push(parse_expr(&mut ts)?);
                }
                if !ts.at_eof() {
                    return Err(ParseError::Syntax {
                        line: b_line,
                        message: format!("unexpected trailing tokens in `<<reopen_on {ro_rest}>>`"),
                    });
                }
                *cursor += 1;
                continue;
            }
            if inner == "reopen_on_mods" {
                let InlineCheckKind::White { reopen_on_mods, .. } = &mut spec.kind else {
                    return Err(ParseError::Syntax {
                        line: b_line,
                        message: format!(
                            "`<<reopen_on_mods>>` is only valid on white checks (check '{check_name}')"
                        ),
                    });
                };
                *reopen_on_mods = true;
                *cursor += 1;
                continue;
            }
        }
        if b_trim == "<<pass>>" {
            if pass_body.is_some() {
                return Err(ParseError::Syntax {
                    line: b_line,
                    message: format!("duplicate '<<pass>>' branch in check '{check_name}'"),
                });
            }
            *cursor += 1;
            pass_body = Some(parse_yarn_block(
                lines,
                cursor,
                min_indent,
                StopMode::CheckBranch,
            )?);
        } else if b_trim == "<<fail>>" {
            if fail_body.is_some() {
                return Err(ParseError::Syntax {
                    line: b_line,
                    message: format!("duplicate '<<fail>>' branch in check '{check_name}'"),
                });
            }
            *cursor += 1;
            fail_body = Some(parse_yarn_block(
                lines,
                cursor,
                min_indent,
                StopMode::CheckBranch,
            )?);
        } else if b_trim == "<<endcheck>>" {
            *cursor += 1;
            break;
        } else {
            return Err(ParseError::Syntax {
                line: b_line,
                message: format!(
                    "expected <<pass>>, <<fail>>, or <<endcheck>> in check '{check_name}', got '{b_trim}'"
                ),
            });
        }
    }

    if pass_body.is_none() && fail_body.is_none() {
        return Err(ParseError::Syntax {
            line: start_line,
            message: format!(
                "check '{check_name}' must declare at least one <<pass>> or <<fail>> branch"
            ),
        });
    }

    Ok((pass_body.unwrap_or_default(), fail_body.unwrap_or_default()))
}

fn parse_choice_header(
    rest: &str,
    line_no: usize,
) -> Result<(String, Option<Expr>, bool, Option<ParsedCheckHeader>), ParseError> {
    let mut text = rest.trim().to_string();
    let mut cond = None;
    let mut once = false;
    let mut header_check = None;

    while let Some(start) = text.find("<<") {
        let end = text[start..].find(">>").ok_or_else(|| ParseError::Syntax {
            line: line_no,
            message: "unclosed '<<' modifier on choice line".into(),
        })? + start;
        let inside = text[start + 2..end].trim().to_string();
        text.replace_range(start..end + 2, "");
        if inside == "once" {
            once = true;
        } else if let Some(c) = inside.strip_prefix("if ") {
            cond = Some(parse_expr_str(c, line_no)?);
        } else if let Some(chk) = parse_check_command(&inside, line_no)? {
            if header_check.is_some() {
                return Err(ParseError::Syntax {
                    line: line_no,
                    message: "duplicate check modifier on the same choice line".into(),
                });
            }
            header_check = Some(chk);
        } else {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("unsupported choice modifier '<<{inside}>>'"),
            });
        }
    }

    Ok((text.trim().to_string(), cond, once, header_check))
}

fn parse_yarn_command(cmd: &str, line_no: usize) -> Result<DialogueStmt, ParseError> {
    if let Some(rest) = cmd.strip_prefix("set ") {
        let toks = lex(rest, line_no)?;
        let mut ts = TokStream::new(toks);
        let var = ts.expect_ident()?;
        let field = if ts.eat(&TokKind::Dot) {
            Some(ts.expect_ident()?)
        } else {
            None
        };
        let key = if field.is_none() && ts.eat(&TokKind::LBracket) {
            let k = parse_expr(&mut ts)?;
            ts.expect(&TokKind::RBracket)?;
            Some(k)
        } else {
            None
        };
        let op = parse_assign_op(&mut ts)?;
        let expr = parse_expr(&mut ts)?;
        if !ts.at_eof() {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("unexpected trailing tokens in <<set {rest}>>"),
            });
        }
        Ok(match (field, key) {
            (Some(field), _) => DialogueStmt::SetField {
                var,
                field,
                op,
                expr,
            },
            (None, Some(key)) => DialogueStmt::SetIndex { var, key, op, expr },
            (None, None) => DialogueStmt::Set { var, op, expr },
        })
    } else if let Some(target) = cmd.strip_prefix("jump ") {
        Ok(DialogueStmt::Jump(target.trim().to_string()))
    } else if let Some(target) = cmd.strip_prefix("detour ") {
        Ok(DialogueStmt::Detour(target.trim().to_string()))
    } else if cmd == "return" {
        Ok(DialogueStmt::Return)
    } else if cmd == "stop" {
        Ok(DialogueStmt::Stop)
    } else if let Some(act) = cmd.strip_prefix("do ") {
        let act = act.trim();
        if act.contains('(') {
            match parse_expr_str(act, line_no)? {
                Expr::Call(name, args) => Ok(DialogueStmt::DoActionWith(name, args)),
                other => Err(ParseError::Syntax {
                    line: line_no,
                    message: format!("expected <<do Action(args)>>, got {other:?}"),
                }),
            }
        } else {
            Ok(DialogueStmt::DoAction(act.to_string()))
        }
    } else if let Some(ev_rest) = cmd.strip_prefix("emit ") {
        let toks = lex(ev_rest.trim(), line_no)?;
        let mut ts = TokStream::new(toks);
        let (name, args) = parse_emit_call(&mut ts)?;
        if !ts.at_eof() {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("unexpected trailing tokens in <<emit {ev_rest}>>"),
            });
        }
        Ok(DialogueStmt::Emit { name, args })
    } else if let Some(expr) = cmd.strip_prefix("assert ") {
        Ok(DialogueStmt::Assert(parse_expr_str(expr, line_no)?))
    } else if let Some(expr) = cmd.strip_prefix("assume ") {
        Ok(DialogueStmt::Assume(parse_expr_str(expr, line_no)?))
    } else if let Some(rest) = cmd.strip_prefix("kill")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        Ok(DialogueStmt::KillActor(parse_yarn_single_arg(rest, "kill", line_no)?))
    } else if let Some(rest) = cmd.strip_prefix("recruit")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        Ok(DialogueStmt::RecruitActor(parse_yarn_single_arg(rest, "recruit", line_no)?))
    } else if let Some(rest) = cmd.strip_prefix("dismiss")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        Ok(DialogueStmt::DismissActor(parse_yarn_single_arg(rest, "dismiss", line_no)?))
    } else if let Some(rest) = cmd.strip_prefix("move_actor")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        let (actor, target) = parse_yarn_two_args(rest, "move_actor", line_no)?;
        Ok(DialogueStmt::MoveActor { actor, target })
    } else if let Some(rest) = cmd.strip_prefix("tick")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        let (clock, delta) = parse_yarn_clock_cmd(rest, "tick", line_no)?;
        Ok(DialogueStmt::TickClock { clock, delta })
    } else if let Some(rest) = cmd.strip_prefix("rest")
        && (rest.starts_with(' ') || rest.starts_with('('))
    {
        let (clock, delta) = parse_yarn_clock_cmd(rest, "rest", line_no)?;
        Ok(DialogueStmt::RestClock { clock, delta })
    } else {
        Err(ParseError::Syntax {
            line: line_no,
            message: format!("unknown dialogue command '<<{cmd}>>'"),
        })
    }
}

fn parse_yarn_clock_cmd(
    rest: &str,
    name: &str,
    line_no: usize,
) -> Result<(String, Option<Expr>), ParseError> {
    let trimmed = rest.trim();
    let inner = if let Some(s) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        s.trim()
    } else {
        trimmed
    };
    let toks = lex(inner, line_no)?;
    let mut ts = TokStream::new(toks);
    let clock = ts.expect_ident()?;
    let delta = if ts.at_eof() {
        None
    } else {
        let _ = ts.eat(&TokKind::Comma);
        Some(parse_expr(&mut ts)?)
    };
    if !ts.at_eof() {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!("unexpected trailing tokens in `<<{name} {inner}>>`"),
        });
    }
    Ok((clock, delta))
}

fn parse_yarn_single_arg(rest: &str, name: &str, line_no: usize) -> Result<Expr, ParseError> {
    let trimmed = rest.trim();
    let inner = if let Some(s) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        s.trim()
    } else {
        trimmed
    };
    if inner.is_empty() {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!("`<<{name} ...>>` requires an actor argument"),
        });
    }
    parse_expr_str(inner, line_no)
}

fn parse_yarn_two_args(rest: &str, name: &str, line_no: usize) -> Result<(Expr, Expr), ParseError> {
    let trimmed = rest.trim();
    if let Some(s) = trimmed.strip_prefix('(').and_then(|s| s.strip_suffix(')')) {
        let toks = lex(s, line_no)?;
        let mut ts = TokStream::new(toks);
        let a = parse_expr(&mut ts)?;
        ts.expect(&TokKind::Comma)?;
        let b = parse_expr(&mut ts)?;
        if !ts.at_eof() {
            return Err(ParseError::Syntax {
                line: line_no,
                message: format!("unexpected trailing tokens in `<<{name}(...)>>`"),
            });
        }
        return Ok((a, b));
    }
    let toks = lex(trimmed, line_no)?;
    let mut ts = TokStream::new(toks);
    let a = parse_expr(&mut ts)?;
    let _ = ts.eat(&TokKind::Comma);
    let b = parse_expr(&mut ts)?;
    if !ts.at_eof() {
        return Err(ParseError::Syntax {
            line: line_no,
            message: format!("unexpected trailing tokens in `<<{name} ...>>`"),
        });
    }
    Ok((a, b))
}

/// Returns the byte spans `(open, close)` of top-level, brace-balanced `{...}` interpolation
/// groups in a dialogue line (so `{match mood { Calm => 1, _ => 0 }}` is a single group).
/// A stray `}` outside any group is treated as literal text.
pub fn interpolation_spans(text: &str) -> Result<Vec<(usize, usize)>, String> {
    let mut spans = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    for (i, ch) in text.char_indices() {
        match ch {
            '{' => {
                if depth == 0 {
                    start = i;
                }
                depth += 1;
            }
            '}' if depth > 0 => {
                depth -= 1;
                if depth == 0 {
                    spans.push((start, i));
                }
            }
            _ => {}
        }
    }
    if depth != 0 {
        return Err("unclosed '{' interpolation in dialogue line".into());
    }
    Ok(spans)
}

fn split_interpolations(text: &str, line_no: usize) -> Result<Vec<&str>, ParseError> {
    let spans = interpolation_spans(text).map_err(|message| ParseError::Syntax {
        line: line_no,
        message,
    })?;
    Ok(spans.into_iter().map(|(o, c)| &text[o + 1..c]).collect())
}

fn parse_dialogue_line(trimmed: &str, line_no: usize) -> Result<DialogueStmt, ParseError> {
    // Extract trailing `#tags` and `#line:id`
    let mut tags = Vec::new();
    let mut line_id = None;
    let mut body_end = trimmed.len();
    for (idx, part) in trimmed.match_indices('#') {
        let _ = part;
        let tail = trimmed[idx..].trim();
        // Treat `#` tokens at the end (separated by whitespace) as metadata tags
        if idx == 0 || trimmed.as_bytes()[idx - 1].is_ascii_whitespace() {
            body_end = body_end.min(idx);
            for tok in tail.split_whitespace() {
                if let Some(id) = tok.strip_prefix("#line:") {
                    line_id = Some(id.to_string());
                } else if let Some(t) = tok.strip_prefix('#') {
                    tags.push(t.to_string());
                }
            }
            break;
        }
    }
    let main_part = trimmed[..body_end].trim();

    // Optional `Speaker: text`
    let (speaker, text) = if let Some((sp, rest)) = main_part.split_once(':') {
        let sp_trim = sp.trim();
        if !sp_trim.is_empty()
            && sp_trim
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == ' ')
        {
            (Some(sp_trim.to_string()), rest.trim().to_string())
        } else {
            (None, main_part.to_string())
        }
    } else {
        (None, main_part.to_string())
    };

    // Parse `{expr}` interpolations inside text so variables are type-checked
    // (brace-balanced so inline `match e { ... }` expressions work).
    let mut interpolations = Vec::new();
    for expr_str in split_interpolations(&text, line_no)? {
        interpolations.push(parse_expr_str(expr_str, line_no)?);
    }

    Ok(DialogueStmt::Line {
        speaker,
        text,
        interpolations,
        tags,
        line_id,
    })
}
