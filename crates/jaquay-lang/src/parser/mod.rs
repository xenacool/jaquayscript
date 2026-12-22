//! Unified parser for JaquayScript specifications and Yarn Spinner–inspired dialogue nodes.

mod expr;
mod lexer;
mod spec;
mod spec_sub;
mod yarn;

pub use expr::parse_expr_str;
pub use lexer::ParseError;
pub use yarn::interpolation_spans;

use crate::ast::Program;
use lexer::{TokStream, lex_program};
use std::collections::HashSet;
use std::path::{Component, Path, PathBuf};

/// Parse a complete unified JaquayScript source file (spec blocks + Yarn dialogue nodes).
///
/// Note: `include "..."` directives are recorded in `Program::includes` without reading disk;
/// use [`parse_program_file`] or [`parse_program_with_base`] to resolve multi-file includes.
pub fn parse_program(src: &str) -> Result<Program, ParseError> {
    let (toks, raw_nodes) = lex_program(src)?;
    let mut program = Program {
        includes: Vec::new(),
        consts: Vec::new(),
        tags: Vec::new(),
        pure_defs: Vec::new(),
        enums: Vec::new(),
        records: Vec::new(),
        actors: Vec::new(),
        phases: Vec::new(),
        clocks: Vec::new(),
        builds: Vec::new(),
        chains: Vec::new(),
        interjections: Vec::new(),
        regions: Vec::new(),
        states: Vec::new(),
        nav_edges: Vec::new(),
        actions: Vec::new(),
        nodes: Vec::with_capacity(raw_nodes.len()),
        properties: Vec::new(),
        zone_contract: None,
        slices: Vec::new(),
    };

    for raw in raw_nodes {
        let is_interject = raw
            .lines
            .first()
            .is_some_and(|l| l.trim_start().starts_with("interject:"));
        if is_interject {
            program
                .interjections
                .push(yarn::parse_interject_node(raw.start_line, &raw.lines)?);
        } else {
            program
                .nodes
                .push(yarn::parse_yarn_node(raw.start_line, &raw.lines)?);
        }
    }

    let mut ts = TokStream::new(toks);
    spec::parse_spec_declarations(&mut ts, &mut program)?;
    Ok(program)
}

fn normalize_path(path: &Path) -> PathBuf {
    if let Ok(canon) = std::fs::canonicalize(path) {
        return canon;
    }
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                out.pop();
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

fn attach_file_error(file: &str, err: ParseError) -> ParseError {
    match err {
        ParseError::Syntax { line, message } => ParseError::FileSyntax {
            file: file.to_string(),
            line,
            message,
        },
        other => other,
    }
}

fn merge_program_into(dst: &mut Program, src: Program, file: &str) -> Result<(), ParseError> {
    if src.zone_contract.is_some() {
        if dst.zone_contract.is_some() {
            return Err(ParseError::FileSyntax {
                file: file.to_string(),
                line: 1,
                message: "duplicate `zone` contract block across included files".into(),
            });
        }
        dst.zone_contract = src.zone_contract;
    }
    dst.consts.extend(src.consts);
    for mut tag in src.tags {
        if tag.source_file.is_none() {
            tag.source_file = Some(file.to_string());
        }
        dst.tags.push(tag);
    }
    dst.pure_defs.extend(src.pure_defs);
    dst.enums.extend(src.enums);
    dst.records.extend(src.records);
    for mut actor in src.actors {
        if actor.source_file.is_none() {
            actor.source_file = Some(file.to_string());
        }
        dst.actors.push(actor);
    }
    for mut phase in src.phases {
        if phase.source_file.is_none() {
            phase.source_file = Some(file.to_string());
        }
        dst.phases.push(phase);
    }
    for mut clock in src.clocks {
        if clock.source_file.is_none() {
            clock.source_file = Some(file.to_string());
        }
        dst.clocks.push(clock);
    }
    for mut build in src.builds {
        if build.source_file.is_none() {
            build.source_file = Some(file.to_string());
        }
        dst.builds.push(build);
    }
    for mut chain in src.chains {
        if chain.source_file.is_none() {
            chain.source_file = Some(file.to_string());
        }
        dst.chains.push(chain);
    }
    for mut interj in src.interjections {
        if interj.source_file.is_none() {
            interj.source_file = Some(file.to_string());
        }
        dst.interjections.push(interj);
    }
    dst.regions.extend(src.regions);
    dst.states.extend(src.states);
    dst.nav_edges.extend(src.nav_edges);
    dst.actions.extend(src.actions);
    dst.nodes.extend(src.nodes);
    dst.properties.extend(src.properties);
    dst.slices.extend(src.slices);
    Ok(())
}

fn resolve_includes_rec(
    cur_prog: Program,
    cur_dir: &Path,
    cur_display: &str,
    stack: &mut Vec<(PathBuf, String)>,
    loaded: &mut HashSet<PathBuf>,
    out: &mut Program,
) -> Result<(), ParseError> {
    let includes = cur_prog.includes.clone();
    for inc in includes {
        let inc_path = Path::new(&inc.path);
        if inc_path.is_absolute() {
            return Err(ParseError::FileSyntax {
                file: cur_display.to_string(),
                line: inc.line,
                message: format!(
                    "`include` requires a relative path, got absolute path '{}'",
                    inc.path
                ),
            });
        }
        let target_raw = cur_dir.join(inc_path);
        let target_key = normalize_path(&target_raw);
        let target_display = target_raw.display().to_string();

        if let Some(pos) = stack.iter().position(|(p, _)| *p == target_key) {
            let mut chain: Vec<String> = stack[pos..].iter().map(|(_, d)| d.clone()).collect();
            chain.push(target_display);
            return Err(ParseError::FileSyntax {
                file: cur_display.to_string(),
                line: inc.line,
                message: format!("circular `include` detected: {}", chain.join(" -> ")),
            });
        }
        if loaded.contains(&target_key) {
            continue;
        }
        let child_src = std::fs::read_to_string(&target_raw).map_err(|e| ParseError::FileSyntax {
            file: cur_display.to_string(),
            line: inc.line,
            message: format!("failed to read included file '{}': {e}", inc.path),
        })?;
        let child_prog =
            parse_program(&child_src).map_err(|e| attach_file_error(&target_display, e))?;
        let child_dir = target_raw.parent().unwrap_or_else(|| Path::new("."));
        stack.push((target_key.clone(), target_display.clone()));
        resolve_includes_rec(child_prog, child_dir, &target_display, stack, loaded, out)?;
        stack.pop();
        loaded.insert(target_key);
    }

    let mut stripped = cur_prog;
    stripped.includes.clear();
    merge_program_into(out, stripped, cur_display)?;
    Ok(())
}

/// Parses a JaquayScript entry file from disk, recursively resolving relative `include "...";`
/// directives with deterministic cycle detection, diamond deduplication, and `file:line` diagnostics.
pub fn parse_program_file(path: &Path) -> Result<Program, ParseError> {
    let display = path.display().to_string();
    let src = std::fs::read_to_string(path).map_err(|e| ParseError::FileSyntax {
        file: display.clone(),
        line: 1,
        message: format!("failed to read file: {e}"),
    })?;
    let base_dir = path.parent().unwrap_or_else(|| Path::new("."));
    parse_program_with_base(&src, base_dir, &display)
}

/// Parses in-memory source text (e.g. an open LSP editor buffer) while resolving `include "...";`
/// directives relative to `base_dir`.
pub fn parse_program_with_base(
    src: &str,
    base_dir: &Path,
    display_name: &str,
) -> Result<Program, ParseError> {
    let mut root_prog = parse_program(src).map_err(|e| attach_file_error(display_name, e))?;
    if root_prog.includes.is_empty() {
        for tag in &mut root_prog.tags {
            if tag.source_file.is_none() {
                tag.source_file = Some(display_name.to_string());
            }
        }
        for actor in &mut root_prog.actors {
            if actor.source_file.is_none() {
                actor.source_file = Some(display_name.to_string());
            }
        }
        for phase in &mut root_prog.phases {
            if phase.source_file.is_none() {
                phase.source_file = Some(display_name.to_string());
            }
        }
        for clock in &mut root_prog.clocks {
            if clock.source_file.is_none() {
                clock.source_file = Some(display_name.to_string());
            }
        }
        for build in &mut root_prog.builds {
            if build.source_file.is_none() {
                build.source_file = Some(display_name.to_string());
            }
        }
        for chain in &mut root_prog.chains {
            if chain.source_file.is_none() {
                chain.source_file = Some(display_name.to_string());
            }
        }
        for interj in &mut root_prog.interjections {
            if interj.source_file.is_none() {
                interj.source_file = Some(display_name.to_string());
            }
        }
        return Ok(root_prog);
    }
    let root_key = normalize_path(Path::new(display_name));
    let mut stack = vec![(root_key.clone(), display_name.to_string())];
    let mut loaded = HashSet::new();
    let mut merged = Program {
        includes: Vec::new(),
        consts: Vec::new(),
        tags: Vec::new(),
        pure_defs: Vec::new(),
        enums: Vec::new(),
        records: Vec::new(),
        actors: Vec::new(),
        phases: Vec::new(),
        clocks: Vec::new(),
        builds: Vec::new(),
        chains: Vec::new(),
        interjections: Vec::new(),
        regions: Vec::new(),
        states: Vec::new(),
        nav_edges: Vec::new(),
        actions: Vec::new(),
        nodes: Vec::new(),
        properties: Vec::new(),
        zone_contract: None,
        slices: Vec::new(),
    };
    resolve_includes_rec(
        root_prog,
        base_dir,
        display_name,
        &mut stack,
        &mut loaded,
        &mut merged,
    )?;
    loaded.insert(root_key);
    Ok(merged)
}
