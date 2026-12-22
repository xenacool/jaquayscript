//! Dafny-style Rust host-integration codegen, deterministic SaveState support, NavMap manifest
//! export, and exhaustive reachable-state NavMap contract verification for JaquayScript.

pub use jaquay_runtime as runtime_core;

use jaquay_ir::{CompiledProgram, IrExpr, IrType, Value};
use jaquay_runtime::{DEFAULT_MAX_STATES, Exploration};
use serde_json::{Map, Value as Json};
use std::fmt::Write;

/// NavMap manifest format tag.
pub const NAVMAP_MANIFEST_FORMAT: &str = "jaquay-navmap/v1";

macro_rules! w {
    ($out:expr) => { writeln!($out).unwrap() };
    ($out:expr, $($arg:tt)*) => { writeln!($out, $($arg)*).unwrap() };
}

fn rust_ident(name: &str) -> String {
    name.replace('.', "_")
}

/// Converts a JaquayScript tag identifier (`BetrayedGuildArmed`, `HTTPReady`, `armed_guard`)
/// into a deterministic Rust `snake_case` suffix for `is_<tag>()`.
pub fn tag_snake_name(name: &str) -> String {
    let chars: Vec<char> = name.chars().collect();
    let mut out = String::with_capacity(name.len() + 4);
    for (i, &c) in chars.iter().enumerate() {
        if c == '_' || c == '.' || c == '-' {
            if !out.ends_with('_') && !out.is_empty() {
                out.push('_');
            }
            continue;
        }
        if c.is_ascii_uppercase() {
            let prev_is_lower_or_digit =
                i > 0 && (chars[i - 1].is_ascii_lowercase() || chars[i - 1].is_ascii_digit());
            let prev_is_upper_next_lower = i > 0
                && chars[i - 1].is_ascii_uppercase()
                && i + 1 < chars.len()
                && chars[i + 1].is_ascii_lowercase();
            if (prev_is_lower_or_digit || prev_is_upper_next_lower)
                && !out.ends_with('_')
                && !out.is_empty()
            {
                out.push('_');
            }
            out.push(c.to_ascii_lowercase());
        } else {
            out.push(c);
        }
    }
    if out.is_empty() {
        "tag".to_string()
    } else {
        out
    }
}

fn tag_method_names(prog: &CompiledProgram) -> Vec<String> {
    let mut used = std::collections::HashSet::new();
    let mut out = Vec::with_capacity(prog.tags.len());
    for tag in &prog.tags {
        let base = format!("is_{}", tag_snake_name(&tag.name));
        let mut candidate = base.clone();
        let mut suffix = 2usize;
        while !used.insert(candidate.clone()) {
            candidate = format!("{base}_{suffix}");
            suffix += 1;
        }
        out.push(candidate);
    }
    out
}

/// Rust expression encoding a typed scalar map/list entry `expr` into its raw `u64` bits.
fn raw_from_typed(ty: &IrType, expr: &str) -> String {
    match ty {
        IrType::Bool => format!("if {expr} {{ 1u64 }} else {{ 0u64 }}"),
        IrType::IntRange { lo, .. } => format!("({expr}).wrapping_sub({lo}i64) as u64"),
        IrType::Region | IrType::Enum(_) => format!("{expr}.id() as u64"),
        IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. } => {
            "0u64".to_string()
        }
    }
}

/// Rust expression packing a `StateSnapshot` field back into a canonical `jaquay_ir::Value`.
fn snapshot_pack(prog: &CompiledProgram, field: &str, ty: &IrType) -> String {
    match ty {
        IrType::Bool => format!("Value::Bool(self.{field})"),
        IrType::IntRange { .. } => format!("Value::Int(self.{field})"),
        IrType::Region => format!("Value::Region(self.{field}.id())"),
        IrType::Enum(_) => format!("Value::Enum(self.{field}.id())"),
        IrType::Set(_) | IrType::RegionSet => format!("Value::Set(self.{field})"),
        IrType::Map { value, .. } => {
            let w = prog.map_entry_bits(value);
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let raw = raw_from_typed(value, "entry");
            if w == 0 {
                "Value::Map(0)".to_string()
            } else {
                let shift = if w == 1 {
                    "k as u32".to_string()
                } else {
                    format!("k as u32 * {w}")
                };
                format!(
                    "{{ let mut packed: u64 = 0; for (k, &entry) in self.{field}.iter().enumerate() {{ let raw: u64 = {raw}; packed |= (raw & {mask:#x}) << ({shift}); }} Value::Map(packed) }}"
                )
            }
        }
        IrType::List { elem, max_len } => {
            let raw = raw_from_typed(elem, "entry");
            format!(
                "{{ let mut elems = [0u16; jaquay_ir::MAX_LIST_LEN]; let len = self.{field}.len().min({max_len}usize); for (i, &entry) in self.{field}.iter().take(len).enumerate() {{ elems[i] = ({raw}) as u16; }} Value::List {{ len: len as u8, elems }} }}"
            )
        }
    }
}

fn rust_type(prog: &CompiledProgram, ty: &IrType) -> String {
    match ty {
        IrType::Bool => "bool".to_string(),
        IrType::IntRange { .. } => "i64".to_string(),
        IrType::Region => "Region".to_string(),
        IrType::Enum(eid) => prog.enums[*eid as usize].name.clone(),
        IrType::Set(_) | IrType::RegionSet => "BitSet256".to_string(),
        // Total map: one entry per key variant, indexed by `Key::id()`.
        IrType::Map { key, value } => format!(
            "[{}; {}]",
            rust_type(prog, value),
            prog.enums[*key as usize].variants.len()
        ),
        // Bounded sequence `list<T, N>` projected as a typed `Vec<T>`.
        IrType::List { elem, .. } => format!("Vec<{}>", rust_type(prog, elem)),
    }
}

/// Rust expression converting a scalar `jaquay_ir::Value` expression `v` into its typed view.
fn scalar_from_value(prog: &CompiledProgram, ty: &IrType, v: &str) -> String {
    match ty {
        IrType::Bool => format!("match {v} {{ Value::Bool(b) => b, _ => unreachable!() }}"),
        IrType::IntRange { .. } => format!("match {v} {{ Value::Int(n) => n, _ => unreachable!() }}"),
        IrType::Region => format!("match {v} {{ Value::Region(r) => Region::from_id(r).unwrap(), _ => unreachable!() }}"),
        IrType::Enum(eid) => format!(
            "match {v} {{ Value::Enum(e) => {}::from_id(e).unwrap(), _ => unreachable!() }}",
            prog.enums[*eid as usize].name
        ),
        IrType::Set(_) | IrType::RegionSet => format!("match {v} {{ Value::Set(m) => m, _ => unreachable!() }}"),
        IrType::Map { .. } | IrType::List { .. } => unreachable!("maps/lists are never nested"),
    }
}

/// Rust expression decoding a raw packed map/list entry `raw: u64` of type `ty`.
fn map_entry_from_raw(prog: &CompiledProgram, ty: &IrType, raw: &str) -> String {
    match ty {
        IrType::Bool => format!("{raw} != 0"),
        IrType::IntRange { lo, .. } => format!("({lo}i64).wrapping_add({raw} as i64)"),
        IrType::Region => format!("Region::from_id({raw} as u16).unwrap()"),
        IrType::Enum(eid) => format!("{}::from_id({raw} as u16).unwrap()", prog.enums[*eid as usize].name),
        IrType::Set(_) | IrType::RegionSet | IrType::Map { .. } | IrType::List { .. } => {
            raw.to_string()
        }
    }
}

fn snapshot_extract(prog: &CompiledProgram, id: u16, ty: &IrType) -> String {
    match ty {
        IrType::Map { value, .. } => {
            let w = prog.map_entry_bits(value);
            let mask = if w >= 64 { u64::MAX } else { (1u64 << w) - 1 };
            let raw = if w == 0 {
                "0u64".to_string()
            } else if w == 1 {
                format!("(m >> (k as u32)) & {mask:#x}")
            } else {
                format!("(m >> (k as u32 * {w})) & {mask:#x}")
            };
            let entry = map_entry_from_raw(prog, value, "raw");
            let k = if w == 0 { "_k" } else { "k" };
            format!(
                "match state.vars[{id}] {{ Value::Map(m) => std::array::from_fn(|{k}| {{ let raw: u64 = {raw}; {entry} }}), _ => unreachable!() }}"
            )
        }
        IrType::List { elem, .. } => {
            let entry = map_entry_from_raw(prog, elem, "(raw as u64)");
            format!(
                "match state.vars[{id}] {{ Value::List {{ len, elems }} => elems[..(len as usize)].iter().map(|&raw| {entry}).collect(), _ => unreachable!() }}"
            )
        }
        scalar => scalar_from_value(prog, scalar, &format!("state.vars[{id}]")),
    }
}

/// Rust expression converting a typed action argument `p` into a `jaquay_ir::Value`.
fn arg_to_value(ty: &IrType, p: &str) -> String {
    match ty {
        IrType::Bool => format!("Value::Bool({p})"),
        IrType::IntRange { .. } => format!("Value::Int({p})"),
        IrType::Region | IrType::Enum(_) => format!("Value::{}({p}.id())", if matches!(ty, IrType::Region) { "Region" } else { "Enum" }),
        IrType::Set(_) | IrType::RegionSet => format!("Value::Set({p})"),
        IrType::Map { .. } | IrType::List { .. } => {
            "compile_error!(\"map/list-typed action parameters are unsupported\")".to_string()
        }
    }
}

/// Generates a Dafny-style strongly typed Rust host integration module backed by
/// the exact verified `jaquay-ir` + `jaquay-kernel` operational semantics (I1).
///
/// The generated module depends only on `jaquay_ir`, `jaquay_runtime`, and `serde_json`.
pub fn generate_rust_module(prog: &CompiledProgram) -> String {
    let mut out = String::new();
    // Strip all host/CWD-dependent diagnostic `source_file` paths before embedding so codegen
    // output is 100% deterministic and never leaks machine-specific paths across tags, actors,
    // interjections, phases, passive checks, builds, or chains (Issue #35).
    let normalized = prog.without_source_files();
    let ir_json =
        serde_json::to_string(&normalized).expect("CompiledProgram serializes to JSON");

    w!(out, "// AUTO-GENERATED BY jaquay-codegen — DO NOT EDIT BY HAND.");
    w!(out, "// Shares exact operational semantics with jaquay-checker via jaquay-ir + jaquay-kernel (Invariant I1).\n");
    w!(out, "#[allow(unused_imports)]");
    w!(out, "pub use jaquay_ir::{{BitSet256, CompiledProgram, EffectArg, EmittedEffect, EmittedLine, RuntimeError, Value, WorldState}};");
    w!(out, "#[allow(unused_imports)]");
    w!(out, "pub use jaquay_runtime::{{BlockedHint, ChoicePresentation, DialoguePresenter, PresenterCheckKind, PresenterCheckStatus, PresenterPhase}};\n");

    // 1. Region enum
    w!(out, "#[allow(dead_code)]");
    w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]");
    w!(out, "pub enum Region {{");
    for r in &prog.regions {
        w!(out, "    {r},");
    }
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl Region {{");
    w!(out, "    pub const ALL: &'static [Region] = &[");
    for r in &prog.regions {
        w!(out, "        Region::{r},");
    }
    w!(out, "    ];");
    w!(out, "    pub fn id(self) -> u16 {{");
    w!(out, "        match self {{");
    for (i, r) in prog.regions.iter().enumerate() {
        w!(out, "            Region::{r} => {i},");
    }
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "    pub fn name(self) -> &'static str {{");
    w!(out, "        match self {{");
    for r in &prog.regions {
        w!(out, "            Region::{r} => \"{r}\",");
    }
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "    pub fn from_id(id: u16) -> Option<Self> {{");
    w!(out, "        match id {{");
    for (i, r) in prog.regions.iter().enumerate() {
        w!(out, "            {i} => Some(Region::{r}),");
    }
    w!(out, "            _ => None,");
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "}}\n");

    // 2. Domain enums
    for en in &prog.enums {
        w!(out, "#[allow(dead_code)]");
        w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]");
        w!(out, "pub enum {} {{", en.name);
        for v in &en.variants {
            w!(out, "    {v},");
        }
        w!(out, "}}\n");

        w!(out, "#[allow(dead_code)]");
        w!(out, "impl {} {{", en.name);
        w!(out, "    pub const ALL: &'static [{}] = &[", en.name);
        for v in &en.variants {
            w!(out, "        {}::{v},", en.name);
        }
        w!(out, "    ];");
        w!(out, "    pub fn id(self) -> u16 {{");
        w!(out, "        match self {{");
        for (i, v) in en.variants.iter().enumerate() {
            w!(out, "            {}::{v} => {i},", en.name);
        }
        w!(out, "        }}");
        w!(out, "    }}");
        w!(out, "    pub fn variant_name(self) -> &'static str {{");
        w!(out, "        match self {{");
        for v in &en.variants {
            w!(out, "            {}::{v} => \"{v}\",", en.name);
        }
        w!(out, "        }}");
        w!(out, "    }}");
        w!(out, "    pub fn from_id(id: u16) -> Option<Self> {{");
        w!(out, "        match id {{");
        for (i, v) in en.variants.iter().enumerate() {
            w!(out, "            {i} => Some({}::{v}),", en.name);
        }
        w!(out, "            _ => None,");
        w!(out, "        }}");
        w!(out, "    }}");
        w!(out, "}}\n");
    }

    // 3. Exhaustive DialogueNodeId enum
    w!(out, "#[allow(dead_code)]");
    w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]");
    w!(out, "pub enum DialogueNodeId {{");
    for n in &prog.nodes {
        w!(out, "    {},", n.title);
    }
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl DialogueNodeId {{");
    w!(out, "    pub fn id(self) -> u16 {{");
    w!(out, "        match self {{");
    for n in &prog.nodes {
        w!(out, "            DialogueNodeId::{} => {},", n.title, n.id);
    }
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "    pub fn from_id(id: u16) -> Option<Self> {{");
    w!(out, "        match id {{");
    for n in &prog.nodes {
        w!(out, "            {} => Some(DialogueNodeId::{}),", n.id, n.title);
    }
    w!(out, "            _ => None,");
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "}}\n");

    // 4. Exhaustive WorldAction enum: typed parameters, then (for host actions) a typed Outcome.
    w!(out, "#[allow(dead_code)]");
    w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]");
    w!(out, "pub enum WorldAction {{");
    for a in &prog.actions {
        let mut fields: Vec<String> = a.params.iter().map(|p| rust_type(prog, &p.ty)).collect();
        if let Some(eid) = a.outcome_enum {
            fields.push(prog.enums[eid as usize].name.clone());
        }
        if fields.is_empty() {
            w!(out, "    {},", a.name);
        } else {
            w!(out, "    {}({}),", a.name, fields.join(", "));
        }
    }
    w!(out, "}}\n");

    // 5. Exhaustive GameEvent enum (engine must match every emitted dialogue/action event!)
    w!(out, "#[allow(dead_code)]");
    w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]");
    w!(out, "pub enum GameEvent {{");
    for ev in &prog.events {
        w!(out, "    {ev},");
    }
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl GameEvent {{");
    if prog.events.is_empty() {
        w!(out, "    pub fn parse(_name: &str) -> Option<Self> {{");
        w!(out, "        None");
        w!(out, "    }}");
    } else {
        w!(out, "    pub fn parse(name: &str) -> Option<Self> {{");
        w!(out, "        match name {{");
        for ev in &prog.events {
            w!(out, "            \"{ev}\" => Some(GameEvent::{ev}),");
        }
        w!(out, "            _ => None,");
        w!(out, "        }}");
        w!(out, "    }}");
    }
    w!(out, "}}\n");

    // 6. Typed StateSnapshot struct + projection from the canonical WorldState
    if !prog.actors.is_empty() {
        w!(out, "#[allow(dead_code, non_snake_case)]");
    } else {
        w!(out, "#[allow(dead_code)]");
    }
    w!(out, "#[derive(Debug, Clone, PartialEq, Eq)]");
    w!(out, "pub struct StateSnapshot {{");
    for v in &prog.vars {
        w!(out, "    pub {}: {},", rust_ident(&v.name), rust_type(prog, &v.ty));
    }
    w!(out, "    pub in_dialogue: bool,");
    w!(out, "}}\n");

    if !prog.actors.is_empty() {
        w!(out, "#[allow(dead_code)]");
        w!(out, "impl StateSnapshot {{");
        w!(out, "    /// Current `ActorStatus` for `actor`.");
        w!(out, "    pub fn actor_status(&self, actor: Actor) -> ActorStatus {{");
        w!(out, "        match actor {{");
        for a in &prog.actors {
            let f = rust_ident(&prog.vars[a.status_var_id as usize].name);
            w!(out, "            Actor::{} => self.{f},", a.name);
        }
        w!(out, "        }}");
        w!(out, "    }}");
        w!(out, "    /// Returns `true` iff `actor`'s status is `ActorStatus::Alive`.");
        w!(out, "    pub fn is_alive(&self, actor: Actor) -> bool {{");
        w!(out, "        self.actor_status(actor) == ActorStatus::Alive");
        w!(out, "    }}");
        if let Some(pvid) = prog.party_var_id {
            let pf = rust_ident(&prog.vars[pvid as usize].name);
            w!(out, "    /// Returns `true` iff `actor` is in `party` and `Alive`.");
            w!(out, "    pub fn is_in_party(&self, actor: Actor) -> bool {{");
            w!(out, "        self.is_alive(actor) && self.{pf}.contains(actor.id() as u32)");
            w!(out, "    }}");
        }
        if !prog.regions.is_empty() {
            w!(out, "    /// Current `Region` of `actor` (or its `home` region if `stationary`).");
            w!(out, "    pub fn actor_loc(&self, actor: Actor) -> Region {{");
            w!(out, "        match actor {{");
            for a in &prog.actors {
                if let Some(lvid) = a.loc_var_id {
                    let lf = rust_ident(&prog.vars[lvid as usize].name);
                    w!(out, "            Actor::{} => self.{lf},", a.name);
                } else if let Some(hrid) = a.home {
                    let rname = &prog.regions[hrid as usize];
                    w!(out, "            Actor::{} => Region::{rname},", a.name);
                }
            }
            w!(out, "        }}");
            w!(out, "    }}");
        }
        w!(out, "    /// Returns `true` iff `present(actor)` holds in this state.");
        w!(out, "    pub fn is_present(&self, actor: Actor) -> bool {{");
        if let Some(lvid) = prog.loc_var_id {
            let loc_f = rust_ident(&prog.vars[lvid as usize].name);
            if prog.party_var_id.is_some() {
                w!(out, "        self.is_alive(actor) && (self.is_in_party(actor) || self.actor_loc(actor) == self.{loc_f})");
            } else {
                w!(out, "        self.is_alive(actor) && self.actor_loc(actor) == self.{loc_f}");
            }
        } else {
            w!(out, "        self.is_alive(actor)");
        }
        w!(out, "    }}");
        if prog.actors.iter().any(|a| a.disposition_var_id.is_some()) {
            w!(out, "    /// Current disposition score for `actor`, or `None` if undeclared.");
            w!(out, "    pub fn actor_disposition(&self, actor: Actor) -> Option<i64> {{");
            w!(out, "        match actor {{");
            for a in &prog.actors {
                if let Some(dvid) = a.disposition_var_id {
                    let df = rust_ident(&prog.vars[dvid as usize].name);
                    w!(out, "            Actor::{} => Some(self.{df}),", a.name);
                } else {
                    w!(out, "            Actor::{} => None,", a.name);
                }
            }
            w!(out, "        }}");
            w!(out, "    }}");
        }
        w!(out, "}}\n");
    }

    let tag_methods = tag_method_names(prog);
    let has_snapshot_tags = prog.tags.iter().any(|t| t.snapshot_compatible);
    if has_snapshot_tags {
        w!(out, "#[allow(dead_code)]");
        w!(out, "impl StateSnapshot {{");
        w!(out, "    fn to_eval_world_state(&self) -> WorldState {{");
        w!(out, "        WorldState {{");
        w!(out, "            vars: jaquay_ir::StateVars::from_vec(vec![");
        for v in &prog.vars {
            let f = rust_ident(&v.name);
            w!(out, "                {},", snapshot_pack(prog, &f, &v.ty));
        }
        w!(out, "            ]),");
        w!(out, "            visited_nodes: BitSet256::EMPTY,");
        w!(out, "            once_choices: BitSet256::EMPTY,");
        w!(out, "            dialogue: if self.in_dialogue {{");
        w!(out, "                Some(jaquay_ir::DialogueCursor {{");
        w!(out, "                    node_id: 0,");
        w!(out, "                    pc: 0,");
        w!(out, "                    detour_stack: 0,");
        w!(out, "                    entry_node: 0,");
        w!(out, "                    entry_vars: jaquay_ir::StateVars::empty(),");
        w!(out, "                    entry_measure: None,");
        w!(out, "                    saved_measures: Vec::new(),");
        w!(out, "                }})");
        w!(out, "            }} else {{");
        w!(out, "                None");
        w!(out, "            }},");
        w!(out, "            visit_counts: Vec::new(),");
        w!(out, "            check_locks: Vec::new(),");
        w!(out, "        }}");
        w!(out, "    }}\n");
        for (i, tag) in prog.tags.iter().enumerate() {
            if !tag.snapshot_compatible {
                continue;
            }
            let rendered = jaquay_ir::render_expr(prog, &tag.expr);
            w!(out, "    /// Named zero-state-cost predicate `{}` = `{}` (Invariant I1).", tag.name, rendered);
            w!(out, "    pub fn {}(&self) -> bool {{", tag_methods[i]);
            w!(out, "        let prog = compiled_program_ref();");
            w!(out, "        let ws = self.to_eval_world_state();");
            w!(out, "        jaquay_ir::eval_bool(&prog.tags[{i}].expr, jaquay_ir::EvalCtx::new(prog, &ws)).unwrap_or(false)");
            w!(out, "    }}\n");
        }
        w!(out, "}}\n");
    }

    w!(out, "/// Projects a canonical `WorldState` onto the typed `StateSnapshot` view.");
    w!(out, "/// Total `map<K, V>` variables become `[V; |K|]` arrays indexed by `K::id()`.");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn snapshot_of(state: &WorldState) -> StateSnapshot {{");
    w!(out, "    StateSnapshot {{");
    for v in &prog.vars {
        w!(out, "        {}: {},", rust_ident(&v.name), snapshot_extract(prog, v.id, &v.ty));
    }
    w!(out, "        in_dialogue: state.dialogue.is_some(),");
    w!(out, "    }}");
    w!(out, "}}\n");

    // 7. NavMapEngine trait for validating real game navmesh geometry
    w!(out, "/// Engine-side navmesh contract checked against JaquayScript's verified NavMap.");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub trait NavMapEngine {{");
    w!(out, "    /// Returns true iff the real engine navmesh allows walking directly `from -> to` in `state`.");
    w!(out, "    fn navmesh_edge_walkable(&self, state: &StateSnapshot, from: Region, to: Region) -> bool;");
    w!(out, "}}\n");

    // 8. GameHost trait: exhaustive, typed event/line sink for the real game
    w!(out, "/// Dafny-style host callback interface. `GameEvent` is an exhaustive enum, so a host's");
    w!(out, "/// `match` in `on_event` is checked for completeness by the Rust compiler whenever the");
    w!(out, "/// JaquayScript source adds or removes an `emit`.");
    w!(out, "///");
    w!(out, "/// Within one step, lines are delivered first (in emission order), then events (in emission order).");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub trait GameHost {{");
    w!(out, "    fn on_event(&mut self, event: GameEvent);");
    w!(out, "    fn on_line(&mut self, line: &EmittedLine);");
    w!(out, "    /// Optional hook receiving structured parameterized effects (`<<emit Name(args...)>>`).");
    w!(out, "    fn on_effect(&mut self, _effect: &EmittedEffect) {{}}");
    w!(out, "}}\n");

    // 9. StepSummary
    w!(out, "#[allow(dead_code)]");
    w!(out, "#[derive(Debug, Clone)]");
    w!(out, "pub struct StepSummary {{");
    w!(out, "    pub events: Vec<GameEvent>,");
    w!(out, "    pub effects: Vec<EmittedEffect>,");
    w!(out, "    pub lines: Vec<EmittedLine>,");
    w!(out, "    /// Sampled or chosen `(EnumName, VariantName)` witnesses from `sample`/`choose` statements.");
    w!(out, "    pub picks: Vec<(String, String)>,");
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl StepSummary {{");
    w!(out, "    /// Delivers this step's lines, events, and structured effects to `host`.");
    w!(out, "    pub fn dispatch<H: GameHost + ?Sized>(&self, host: &mut H) {{");
    w!(out, "        for line in &self.lines {{");
    w!(out, "            host.on_line(line);");
    w!(out, "        }}");
    w!(out, "        for &event in &self.events {{");
    w!(out, "            host.on_event(event);");
    w!(out, "        }}");
    w!(out, "        for effect in &self.effects {{");
    w!(out, "            host.on_effect(effect);");
    w!(out, "        }}");
    w!(out, "    }}");
    w!(out, "}}\n");

    w!(out, "const EMBEDDED_IR_JSON: &str = {ir_json:?};\n");

    w!(out, "/// The verified compiled program embedded in this module.");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn compiled_program() -> CompiledProgram {{");
    w!(out, "    serde_json::from_str(EMBEDDED_IR_JSON).expect(\"embedded compiled JaquayScript IR is valid\")");
    w!(out, "}}\n");

    if has_snapshot_tags {
        w!(out, "static COMPILED_PROGRAM_CACHE: std::sync::OnceLock<CompiledProgram> = std::sync::OnceLock::new();");
        w!(out, "#[allow(dead_code)]");
        w!(out, "fn compiled_program_ref() -> &'static CompiledProgram {{");
        w!(out, "    COMPILED_PROGRAM_CACHE.get_or_init(compiled_program)");
        w!(out, "}}\n");
    }

    // 10. GameRuntime
    w!(out, "#[allow(dead_code)]");
    if !prog.builds.is_empty() {
        w!(out, "#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]");
        w!(out, "pub enum BuildProfile {{");
        for b in &prog.builds {
            w!(out, "    {},", rust_ident(&b.name));
        }
        w!(out, "}}\n");
        w!(out, "impl BuildProfile {{");
        w!(out, "    pub fn index(self) -> usize {{");
        w!(out, "        match self {{");
        for (idx, b) in prog.builds.iter().enumerate() {
            w!(out, "            BuildProfile::{} => {idx},", rust_ident(&b.name));
        }
        w!(out, "        }}");
        w!(out, "    }}");
        w!(out, "}}\n");
    }

    w!(out, "pub struct GameRuntime {{");
    w!(out, "    program: CompiledProgram,");
    w!(out, "    state: WorldState,");
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl GameRuntime {{");
    w!(out, "    pub fn new() -> Self {{");
    w!(out, "        let program = compiled_program();");
    w!(out, "        let state = program.initial_state();");
    w!(out, "        Self {{ program, state }}");
    w!(out, "    }}\n");

    if !prog.builds.is_empty() {
        w!(out, "    pub fn with_build(profile: BuildProfile) -> Self {{");
        w!(out, "        let program = compiled_program();");
        w!(out, "        let state = program.build_initial_states(profile.index()).into_iter().next().unwrap_or_else(|| program.initial_state());");
        w!(out, "        Self {{ program, state }}");
        w!(out, "    }}\n");
    }

    w!(out, "    pub fn program(&self) -> &CompiledProgram {{");
    w!(out, "        &self.program");
    w!(out, "    }}\n");

    w!(out, "    pub fn world_state(&self) -> &WorldState {{");
    w!(out, "        &self.state");
    w!(out, "    }}\n");

    w!(out, "    pub fn snapshot(&self) -> StateSnapshot {{");
    w!(out, "        snapshot_of(&self.state)");
    w!(out, "    }}\n");

    for (i, tag) in prog.tags.iter().enumerate() {
        let rendered = jaquay_ir::render_expr(prog, &tag.expr);
        w!(out, "    /// Named zero-state-cost predicate `{}` = `{}` evaluated on live `WorldState` (Invariant I1).", tag.name, rendered);
        w!(out, "    pub fn {}(&self) -> bool {{", tag_methods[i]);
        w!(out, "        jaquay_ir::eval_bool(&self.program.tags[{i}].expr, jaquay_ir::EvalCtx::new(&self.program, &self.state)).unwrap_or(false)");
        w!(out, "    }}\n");
    }

    // SaveState
    w!(out, "    /// Deterministic, checksummed SaveState JSON (identical states give identical bytes).");
    w!(out, "    pub fn save_json(&self) -> String {{");
    w!(out, "        jaquay_rt::save_state_json(&self.program, &self.state)");
    w!(out, "    }}\n");

    w!(out, "    /// Fail-closed load: rejects corrupted/tampered saves (wrong program, variable count,");
    w!(out, "    /// int range, region/enum ids, non-canonical detour stack, violated invariants, bad checksum).");
    w!(out, "    /// On `Err` the current state is left untouched.");
    w!(out, "    pub fn load_json(&mut self, json: &str) -> Result<(), RuntimeError> {{");
    w!(out, "        let state = jaquay_rt::load_state_json(&self.program, json)?;");
    w!(out, "        self.state = state;");
    w!(out, "        Ok(())");
    w!(out, "    }}\n");

    w!(out, "    /// Strictest load: additionally requires the saved state to be reachable from the initial");
    w!(out, "    /// state under the verified semantics (fail-closed if exploration exceeds `max_states`).");
    w!(out, "    pub fn load_json_reachable(&mut self, json: &str, max_states: usize) -> Result<(), RuntimeError> {{");
    w!(out, "        let state = jaquay_rt::load_state_json(&self.program, json)?;");
    w!(out, "        if !jaquay_rt::is_reachable_state(&self.program, &state, max_states)? {{");
    w!(out, "            return Err(RuntimeError::UnreachableState);");
    w!(out, "        }}");
    w!(out, "        self.state = state;");
    w!(out, "        Ok(())");
    w!(out, "    }}\n");

    w!(out, "    pub fn from_save_json(json: &str) -> Result<Self, RuntimeError> {{");
    w!(out, "        let mut rt = Self::new();");
    w!(out, "        rt.load_json(json)?;");
    w!(out, "        Ok(rt)");
    w!(out, "    }}\n");

    w!(out, "    pub fn open_nav_edges(&self) -> Vec<(Region, Region)> {{");
    w!(out, "        let adj = jaquay_ir::open_nav_adjacency(&self.program, &self.state).unwrap_or_default();");
    w!(out, "        let mut edges = Vec::new();");
    w!(out, "        for &from in Region::ALL {{");
    w!(out, "            for &to in Region::ALL {{");
    w!(out, "                if adj[from.id() as usize].contains(to.id() as u32) {{");
    w!(out, "                    edges.push((from, to));");
    w!(out, "                }}");
    w!(out, "            }}");
    w!(out, "        }}");
    w!(out, "        edges");
    w!(out, "    }}\n");

    w!(out, "    /// Validates that the real game engine's navmesh matches JaquayScript's verified NavMap");
    w!(out, "    /// in the CURRENT state, in both directions (no blocked required paths AND no unintended bypasses).");
    w!(out, "    pub fn verify_navmap_contract(&self, engine: &dyn NavMapEngine) -> Result<(), Vec<String>> {{");
    w!(out, "        let snap = self.snapshot();");
    w!(out, "        let adj = jaquay_ir::open_nav_adjacency(&self.program, &self.state).unwrap_or_default();");
    w!(out, "        let mut mismatches = Vec::new();");
    w!(out, "        for &from in Region::ALL {{");
    w!(out, "            for &to in Region::ALL {{");
    w!(out, "                if from == to {{ continue; }}");
    w!(out, "                let spec_open = adj[from.id() as usize].contains(to.id() as u32);");
    w!(out, "                let engine_open = engine.navmesh_edge_walkable(&snap, from, to);");
    w!(out, "                if spec_open && !engine_open {{");
    w!(out, "                    mismatches.push(format!(\"NavMap mismatch: spec expects {{from:?}} -> {{to:?}} OPEN, but engine navmesh is blocked\"));");
    w!(out, "                }} else if !spec_open && engine_open {{");
    w!(out, "                    mismatches.push(format!(\"NavMap bypass: spec expects {{from:?}} -> {{to:?}} CLOSED, but engine navmesh allows walking through!\"));");
    w!(out, "                }}");
    w!(out, "            }}");
    w!(out, "        }}");
    w!(out, "        if mismatches.is_empty() {{ Ok(()) }} else {{ Err(mismatches) }}");
    w!(out, "    }}\n");

    w!(out, "    /// Exhaustively validates the engine navmesh against the verified NavMap in EVERY reachable");
    w!(out, "    /// world state (fail-closed on exploration truncation).");
    w!(out, "    pub fn verify_navmap_all_reachable(&self, engine: &dyn NavMapEngine) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "        verify_navmap_in(&self.program, engine, jaquay_rt::DEFAULT_MAX_STATES)");
    w!(out, "    }}\n");

    w!(out, "    /// Validates the engine navmesh via sound dependency-projected Gate Abstraction");
    w!(out, "    /// (falling back transparently to explicit reachable BFS when nav guards are non-local");
    w!(out, "    /// or exceed `DEFAULT_MAX_GATE_CONFIGS`).");
    w!(out, "    pub fn verify_navmap_gate_abstracted(&self, engine: &dyn NavMapEngine) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "        verify_navmap_gate_in(&self.program, engine, jaquay_rt::DEFAULT_MAX_STATES, jaquay_rt::DEFAULT_MAX_GATE_CONFIGS, &[])");
    w!(out, "    }}\n");

    w!(out, "    pub fn move_to(&mut self, to: Region) -> Result<StepSummary, RuntimeError> {{");
    w!(out, "        let enabled = jaquay_ir::step_all_enabled(&self.program, &self.state);");
    w!(out, "        let step = enabled.into_iter().find(|s| matches!(s.label, jaquay_ir::TransitionLabel::Move {{ to: t, .. }} if t == to.id()))");
    w!(out, "            .ok_or_else(|| RuntimeError::MoveBlocked {{ to: to.id(), region: format!(\"{{to:?}}\") }})?;");
    w!(out, "        if let Some(v) = step.violation {{ return Err(RuntimeError::Violation(v)); }}");
    w!(out, "        self.state = step.next_state;");
    w!(out, "        Ok(StepSummary {{ events: vec![], effects: vec![], lines: vec![], picks: vec![] }})");
    w!(out, "    }}\n");

    w!(out, "    fn decode_action(action: WorldAction) -> (u16, Vec<Value>, Option<&'static str>) {{");
    if prog.actions.is_empty() {
        w!(out, "        match action {{}}");
    } else {
        w!(out, "        match action {{");
        for a in &prog.actions {
            let mut binds: Vec<String> = (0..a.params.len()).map(|i| format!("p{i}")).collect();
            let args: Vec<String> = a
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| arg_to_value(&p.ty, &format!("p{i}")))
                .collect();
            let outcome = if a.outcome_enum.is_some() {
                binds.push("o".into());
                "Some(o.variant_name())"
            } else {
                "None"
            };
            let pat = if binds.is_empty() {
                format!("WorldAction::{}", a.name)
            } else {
                format!("WorldAction::{}({})", a.name, binds.join(", "))
            };
            let args_vec = if args.is_empty() { "Vec::new()".to_string() } else { format!("vec![{}]", args.join(", ")) };
            w!(out, "            {pat} => ({}, {args_vec}, {outcome}),", a.id);
        }
        w!(out, "        }}");
    }
    w!(out, "    }}\n");

    w!(out, "    fn format_step_picks(&self, label: &jaquay_ir::TransitionLabel) -> Vec<(String, String)> {{");
    w!(out, "        match label {{");
    w!(out, "            jaquay_ir::TransitionLabel::Action {{ picks, .. }} => picks.iter().map(|&(eid, vid)| {{");
    w!(out, "                let en = &self.program.enums[eid as usize];");
    w!(out, "                (en.name.clone(), en.variants[vid as usize].clone())");
    w!(out, "            }}).collect(),");
    w!(out, "            _ => Vec::new(),");
    w!(out, "        }}");
    w!(out, "    }}\n");

    w!(out, "    fn apply_action_step(&mut self, step: jaquay_ir::StepOutput) -> Result<StepSummary, RuntimeError> {{");
    w!(out, "        if let Some(v) = step.violation {{ return Err(RuntimeError::Violation(v)); }}");
    w!(out, "        let picks = self.format_step_picks(&step.label);");
    w!(out, "        self.state = step.next_state;");
    w!(out, "        let events = step.emitted_events.iter().filter_map(|e| GameEvent::parse(e)).collect();");
    w!(out, "        Ok(StepSummary {{ events, effects: step.emitted_effects, lines: step.dialogue_lines, picks }})");
    w!(out, "    }}\n");

    w!(out, "    pub fn perform(&mut self, action: WorldAction) -> Result<StepSummary, RuntimeError> {{");
    if prog.actions.is_empty() {
        w!(out, "        match action {{}}");
    } else {
        w!(out, "        let (aid, args, outcome) = Self::decode_action(action);");
        w!(out, "        let step = jaquay_ir::execute_specific_action_with_args(&self.program, &self.state, aid, &args, outcome)?;");
        w!(out, "        self.apply_action_step(step)");
    }
    w!(out, "    }}\n");

    w!(out, "    /// Performs `action`, uniformly sampling one verified enabled branch (e.g. sampling without");
    w!(out, "    /// replacement from `sample ... from pool`) using deterministic SplitMix64 `rng_state`.");
    w!(out, "    pub fn perform_sampled(&mut self, action: WorldAction, rng_state: &mut u64) -> Result<StepSummary, RuntimeError> {{");
    if prog.actions.is_empty() {
        w!(out, "        let _ = rng_state; match action {{}}");
    } else {
        w!(out, "        let (aid, args, outcome) = Self::decode_action(action);");
        w!(out, "        let step = jaquay_ir::execute_specific_action_sampled(&self.program, &self.state, aid, &args, outcome, rng_state)?;");
        w!(out, "        self.apply_action_step(step)");
    }
    w!(out, "    }}\n");

    w!(out, "    /// Performs `action` with explicit `(enum_id, variant_id)` witness picks; fails closed if");
    w!(out, "    /// any requested element is no longer available (e.g. already drawn without replacement).");
    w!(out, "    pub fn perform_with_picks(&mut self, action: WorldAction, expected_picks: &[(u16, u16)]) -> Result<StepSummary, RuntimeError> {{");
    if prog.actions.is_empty() {
        w!(out, "        let _ = expected_picks; match action {{}}");
    } else {
        w!(out, "        let (aid, args, outcome) = Self::decode_action(action);");
        w!(out, "        let step = jaquay_ir::execute_specific_action_with_picks(&self.program, &self.state, aid, &args, outcome, expected_picks)?;");
        w!(out, "        self.apply_action_step(step)");
    }
    w!(out, "    }}\n");

    w!(out, "    /// Performs `action` selecting a single sampled/chosen enum variant by name; fails closed if");
    w!(out, "    /// unknown or already removed from the pool.");
    w!(out, "    pub fn perform_with_pick_name(&mut self, action: WorldAction, variant_name: &str) -> Result<StepSummary, RuntimeError> {{");
    if prog.actions.is_empty() {
        w!(out, "        let _ = variant_name; match action {{}}");
    } else {
        w!(out, "        let mut found = None;");
        w!(out, "        for en in &self.program.enums {{");
        w!(out, "            if let Some(vid) = en.variants.iter().position(|v| v == variant_name) {{");
        w!(out, "                found = Some((en.id, vid as u16));");
        w!(out, "                break;");
        w!(out, "            }}");
        w!(out, "        }}");
        w!(out, "        let pair = found.ok_or_else(|| RuntimeError::UnknownVariant {{ variant: variant_name.to_string() }})?;");
        w!(out, "        self.perform_with_picks(action, &[pair])");
    }
    w!(out, "    }}\n");

    w!(out, "    /// Explains why `action` cannot currently execute, or returns `None` if enabled.");
    w!(out, "    pub fn explain_blocked_action(&self, action: WorldAction) -> Option<jaquay_ir::BlockReason> {{");
    if prog.actions.is_empty() {
        w!(out, "        match action {{}}");
    } else {
        w!(out, "        let (aid, args, _outcome) = Self::decode_action(action);");
        w!(out, "        jaquay_ir::explain_blocked_action(&self.program, &self.state, aid, &args)");
    }
    w!(out, "    }}\n");

    w!(out, "    /// Explains why dialogue `node` cannot currently be entered, or returns `None` if enabled.");
    w!(out, "    pub fn explain_blocked_dialogue(&self, node: DialogueNodeId) -> Option<jaquay_ir::BlockReason> {{");
    w!(out, "        jaquay_ir::explain_blocked_dialogue(&self.program, &self.state, node.id())");
    w!(out, "    }}\n");

    w!(out, "    pub fn talk(&mut self, node: DialogueNodeId) -> Result<StepSummary, RuntimeError> {{");
    w!(out, "        if let Some(reason) = self.explain_blocked_dialogue(node) {{");
    w!(out, "            return Err(RuntimeError::DialogueBlocked {{ node: format!(\"{{node:?}}\"), reason }});");
    w!(out, "        }}");
    w!(out, "        let enabled = jaquay_ir::step_all_enabled(&self.program, &self.state);");
    w!(out, "        let step = enabled.into_iter().find(|s| matches!(s.label, jaquay_ir::TransitionLabel::EnterDialogue {{ node_id, .. }} if node_id == node.id()))");
    w!(out, "            .ok_or_else(|| RuntimeError::DialogueBlocked {{ node: format!(\"{{node:?}}\"), reason: jaquay_ir::BlockReason::UnknownDialogue {{ node_id: node.id() }} }})?;");
    w!(out, "        if let Some(v) = step.violation {{ return Err(RuntimeError::Violation(v)); }}");
    w!(out, "        self.state = step.next_state;");
    w!(out, "        let events = step.emitted_events.iter().filter_map(|e| GameEvent::parse(e)).collect();");
    w!(out, "        Ok(StepSummary {{ events, effects: step.emitted_effects, lines: step.dialogue_lines, picks: vec![] }})");
    w!(out, "    }}\n");

    w!(out, "    pub fn available_choices(&self) -> Vec<(u16, String)> {{");
    w!(out, "        jaquay_ir::step_all_enabled(&self.program, &self.state)");
    w!(out, "            .into_iter()");
    w!(out, "            .filter_map(|s| match s.label {{");
    w!(out, "                jaquay_ir::TransitionLabel::ChooseDialogue {{ choice_idx, label, .. }} => Some((choice_idx, label)),");
    w!(out, "                _ => None,");
    w!(out, "            }})");
    w!(out, "            .collect()");
    w!(out, "    }}\n");

    w!(out, "    pub fn choose(&mut self, choice_idx: u16) -> Result<StepSummary, RuntimeError> {{");
    w!(out, "        self.choose_with_outcomes(choice_idx, &[])");
    w!(out, "    }}\n");

    w!(out, "    /// Selects `choice_idx` matching host-rolled inline check outcomes (e.g. `&[\"PickLock::Pass\"]`).");
    w!(out, "    pub fn choose_with_outcomes(&mut self, choice_idx: u16, expected_outcomes: &[&str]) -> Result<StepSummary, RuntimeError> {{");
    w!(out, "        let enabled = jaquay_ir::step_all_enabled(&self.program, &self.state);");
    w!(out, "        let step = enabled.into_iter().find(|s| match &s.label {{");
    w!(out, "            jaquay_ir::TransitionLabel::ChooseDialogue {{ choice_idx: idx, outcomes, .. }} => {{");
    w!(out, "                *idx == choice_idx && (expected_outcomes.is_empty() || expected_outcomes.iter().all(|e| outcomes.iter().any(|a| a == e)))");
    w!(out, "            }}");
    w!(out, "            _ => false,");
    w!(out, "        }}).ok_or(RuntimeError::ChoiceNotEnabled {{ choice_idx }})?;");
    w!(out, "        if let Some(v) = step.violation {{ return Err(RuntimeError::Violation(v)); }}");
    w!(out, "        self.state = step.next_state;");
    w!(out, "        let events = step.emitted_events.iter().filter_map(|e| GameEvent::parse(e)).collect();");
    w!(out, "        Ok(StepSummary {{ events, effects: step.emitted_effects, lines: step.dialogue_lines, picks: vec![] }})");
    w!(out, "    }}\n");

    w!(out, "    /// Creates a line-by-line `DialoguePresenter` cloned from this runtime's verified state.");
    w!(out, "    pub fn to_presenter(&self) -> DialoguePresenter {{");
    w!(out, "        DialoguePresenter::new(self.program.clone(), self.state.clone())");
    w!(out, "    }}\n");

    w!(out, "    /// Consumes this runtime into a line-by-line `DialoguePresenter`.");
    w!(out, "    pub fn into_presenter(self) -> DialoguePresenter {{");
    w!(out, "        DialoguePresenter::new(self.program, self.state)");
    w!(out, "    }}\n");

    w!(out, "    /// Synchronizes canonical `WorldState` back from a `DialoguePresenter`.");
    w!(out, "    pub fn sync_from_presenter(&mut self, presenter: &DialoguePresenter) {{");
    w!(out, "        self.state = presenter.world_state().clone();");
    w!(out, "    }}\n");

    for (name, sig, call) in [
        ("move_to_with_host", "to: Region", "self.move_to(to)"),
        ("perform_with_host", "action: WorldAction", "self.perform(action)"),
        ("perform_sampled_with_host", "action: WorldAction, rng_state: &mut u64", "self.perform_sampled(action, rng_state)"),
        ("perform_with_pick_name_with_host", "action: WorldAction, variant_name: &str", "self.perform_with_pick_name(action, variant_name)"),
        ("talk_with_host", "node: DialogueNodeId", "self.talk(node)"),
        ("choose_with_host", "choice_idx: u16", "self.choose(choice_idx)"),
    ] {
        w!(out, "    /// Like `{}`, then dispatches the step's lines and events to `host`.", call.trim_start_matches("self.").split('(').next().unwrap());
        w!(out, "    pub fn {name}<H: GameHost + ?Sized>(&mut self, {sig}, host: &mut H) -> Result<StepSummary, RuntimeError> {{");
        w!(out, "        let summary = {call}?;");
        w!(out, "        summary.dispatch(host);");
        w!(out, "        Ok(summary)");
        w!(out, "    }}\n");
    }
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "impl Default for GameRuntime {{");
    w!(out, "    fn default() -> Self {{");
    w!(out, "        Self::new()");
    w!(out, "    }}");
    w!(out, "}}\n");

    // 11. Exhaustive NavMap verification across every reachable state
    w!(out, "fn verify_navmap_in(program: &CompiledProgram, engine: &dyn NavMapEngine, max_states: usize) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    jaquay_rt::verify_navmap_reachable_with(program, max_states, &mut |state, from, to| {{");
    w!(out, "        let snap = snapshot_of(state);");
    w!(out, "        match (Region::from_id(from), Region::from_id(to)) {{");
    w!(out, "            (Some(f), Some(t)) => engine.navmesh_edge_walkable(&snap, f, t),");
    w!(out, "            _ => false,");
    w!(out, "        }}");
    w!(out, "    }})");
    w!(out, "}}\n");

    w!(out, "/// Explores EVERY reachable world state (shared `jaquay-ir` semantics) and validates the real");
    w!(out, "/// engine navmesh against the verified NavMap in each one. Fails closed on truncation.");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn verify_navmap_all_reachable(engine: &dyn NavMapEngine) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    verify_navmap_in(&compiled_program(), engine, jaquay_rt::DEFAULT_MAX_STATES)");
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn verify_navmap_all_reachable_bounded(engine: &dyn NavMapEngine, max_states: usize) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    verify_navmap_in(&compiled_program(), engine, max_states)");
    w!(out, "}}\n");

    w!(out, "fn verify_navmap_gate_in(program: &CompiledProgram, engine: &dyn NavMapEngine, max_states: usize, max_gate_configs: usize, extra_dep_vars: &[u16]) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    jaquay_rt::verify_navmap_gate_abstracted_with(program, max_states, max_gate_configs, extra_dep_vars, &mut |state, from, to| {{");
    w!(out, "        let snap = snapshot_of(state);");
    w!(out, "        match (Region::from_id(from), Region::from_id(to)) {{");
    w!(out, "            (Some(f), Some(t)) => engine.navmesh_edge_walkable(&snap, f, t),");
    w!(out, "            _ => false,");
    w!(out, "        }}");
    w!(out, "    }})");
    w!(out, "}}\n");

    w!(out, "/// Validates the real engine navmesh via sound dependency-projected Gate Abstraction");
    w!(out, "/// (universal over-approximation over all projected nav-guard variable combinations,");
    w!(out, "/// with transparent fallback to explicit reachable BFS).");
    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn verify_navmap_gate_abstracted(engine: &dyn NavMapEngine) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    verify_navmap_gate_in(&compiled_program(), engine, jaquay_rt::DEFAULT_MAX_STATES, jaquay_rt::DEFAULT_MAX_GATE_CONFIGS, &[])");
    w!(out, "}}\n");

    w!(out, "#[allow(dead_code)]");
    w!(out, "pub fn verify_navmap_gate_abstracted_with_deps(engine: &dyn NavMapEngine, extra_dep_vars: &[u16], max_states: usize, max_gate_configs: usize) -> Result<jaquay_rt::NavMapCoverage, Vec<String>> {{");
    w!(out, "    verify_navmap_gate_in(&compiled_program(), engine, max_states, max_gate_configs, extra_dep_vars)");
    w!(out, "}}\n");

    // 12. Shared runtime core (`jaquay-runtime` crate)
    w!(out, "/// Shared `jaquay-runtime` core: SaveState, exploration, NavMap verification.");
    w!(out, "#[allow(unused_imports)]");
    w!(out, "pub use jaquay_runtime as jaquay_rt;");

    out
}

// -------------------------------------------------------------------------------------------------
// Expression rendering (for manifests and designer-facing diagnostics)
// -------------------------------------------------------------------------------------------------

pub use jaquay_ir::{
    render_expr, render_expr_with_locals, render_expr_with_params, render_requires_clause,
};

fn collect_vars(e: &IrExpr, acc: &mut Vec<u16>) {
    e.visit_preorder(|node| {
        if let IrExpr::Var(id) | IrExpr::PrimedVar(id) | IrExpr::OldVar(id) = node
            && !acc.contains(id)
        {
            acc.push(*id);
        }
    });
}

// -------------------------------------------------------------------------------------------------
// NavMap JSON manifest
// -------------------------------------------------------------------------------------------------

/// Structured NavMap manifest (regions, directed edges with rendered guards, and an exhaustive
/// reachable-state analysis of when each edge is open). Keys are emitted in sorted order, so the
/// output is deterministic.
pub fn navmap_manifest(prog: &CompiledProgram, max_states: usize) -> Json {
    let ex = Exploration::explore(prog, max_states);
    let world_states = ex.world_states();
    let mut warnings = Vec::new();

    let mut region_reached = vec![false; prog.regions.len()];
    for st in &world_states {
        if let Some(r) = jaquay_ir::current_region(prog, st)
            && let Some(slot) = region_reached.get_mut(r as usize)
        {
            *slot = true;
        }
    }

    let regions: Vec<Json> = prog
        .regions
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let mut m = Map::new();
            m.insert("id".into(), Json::from(i));
            m.insert("name".into(), Json::String(name.clone()));
            let nodes: Vec<Json> = prog
                .nodes
                .iter()
                .filter(|n| n.location == Some(i as u16))
                .map(|n| Json::String(n.title.clone()))
                .collect();
            m.insert("dialogue_nodes".into(), Json::Array(nodes));
            let reachable = if prog.loc_var_id.is_none() {
                Json::Null
            } else if ex.is_truncated() && !region_reached[i] {
                Json::String("unknown".into())
            } else {
                Json::Bool(region_reached[i])
            };
            if reachable == Json::Bool(false) {
                warnings.push(format!("region '{name}' is never reachable"));
            }
            m.insert("reachable".into(), reachable);
            Json::Object(m)
        })
        .collect();

    let edges: Vec<Json> = prog
        .nav_edges
        .iter()
        .enumerate()
        .map(|(i, e)| {
            let (from, to) = (&prog.regions[e.from as usize], &prog.regions[e.to as usize]);
            let mut open = 0usize;
            let mut traversable = 0usize;
            for st in &world_states {
                if jaquay_ir::eval_bool(&e.guard, jaquay_ir::EvalCtx::new(prog, st)).unwrap_or(false) {
                    open += 1;
                    if jaquay_ir::current_region(prog, st) == Some(e.from) {
                        traversable += 1;
                    }
                }
            }
            let closed = world_states.len() - open;
            let is_static = e.guard == IrExpr::Const(Value::Bool(true));
            let status = if is_static {
                "static"
            } else if ex.is_truncated() {
                "unknown"
            } else if open == 0 {
                "never_open"
            } else if closed == 0 {
                "always_open"
            } else {
                "gated"
            };
            if status == "never_open" {
                warnings.push(format!("edge #{i} {from} -> {to} is never open in any reachable state (dead geometry)"));
            } else if !ex.is_truncated() && traversable == 0 && prog.loc_var_id.is_some() {
                warnings.push(format!("edge #{i} {from} -> {to} is never traversable (never open while the player stands in {from})"));
            }
            let mut vars = Vec::new();
            collect_vars(&e.guard, &mut vars);
            let mut m = Map::new();
            m.insert("index".into(), Json::from(i));
            m.insert("from".into(), Json::String(from.clone()));
            m.insert("to".into(), Json::String(to.clone()));
            m.insert("from_id".into(), Json::from(e.from));
            m.insert("to_id".into(), Json::from(e.to));
            m.insert("guard".into(), Json::String(render_expr(prog, &e.guard)));
            m.insert(
                "depends_on".into(),
                Json::Array(vars.iter().map(|v| Json::String(prog.vars[*v as usize].name.clone())).collect()),
            );
            m.insert("status".into(), Json::String(status.into()));
            m.insert("open_states".into(), Json::from(open));
            m.insert("closed_states".into(), Json::from(closed));
            m.insert("traversable_states".into(), Json::from(traversable));
            Json::Object(m)
        })
        .collect();

    let mut analysis = Map::new();
    analysis.insert("max_states".into(), Json::from(max_states));
    analysis.insert("states_explored".into(), Json::from(ex.state_count()));
    analysis.insert("world_states".into(), Json::from(world_states.len()));
    analysis.insert("transitions".into(), Json::from(ex.transitions()));
    analysis.insert("runtime_violations".into(), Json::from(ex.violation_count()));
    analysis.insert("truncated".into(), Json::Bool(ex.is_truncated()));
    let visited_union = ex.visited_union();
    let unreachable_nodes: Vec<Json> = prog
        .nodes
        .iter()
        .filter(|n| !visited_union.contains(n.id as u32))
        .map(|n| Json::String(n.title.clone()))
        .collect();
    if !ex.is_truncated() {
        for n in &unreachable_nodes {
            warnings.push(format!("dialogue node {n} is never reachable (dead content)"));
        }
    }
    analysis.insert("unreachable_dialogue_nodes".into(), Json::Array(unreachable_nodes));
    if ex.is_truncated() {
        warnings.push(format!("exploration truncated at {max_states} states: reachability data is partial"));
    }

    let mut root = Map::new();
    root.insert("format".into(), Json::String(NAVMAP_MANIFEST_FORMAT.into()));
    root.insert("program".into(), Json::String(runtime_core::program_fingerprint(prog)));
    root.insert(
        "loc_var".into(),
        prog.loc_var_id
            .map(|v| Json::String(prog.vars[v as usize].name.clone()))
            .unwrap_or(Json::Null),
    );
    let init = prog.initial_state();
    root.insert(
        "initial_region".into(),
        jaquay_ir::current_region(prog, &init)
            .map(|r| Json::String(prog.regions[r as usize].clone()))
            .unwrap_or(Json::Null),
    );
    root.insert("regions".into(), Json::Array(regions));
    root.insert("edges".into(), Json::Array(edges));
    root.insert("analysis".into(), Json::Object(analysis));
    root.insert("warnings".into(), Json::Array(warnings.into_iter().map(Json::String).collect()));
    Json::Object(root)
}

/// Pretty-printed deterministic NavMap JSON manifest (default exploration cap).
pub fn export_navmap_manifest(prog: &CompiledProgram) -> String {
    serde_json::to_string_pretty(&navmap_manifest(prog, DEFAULT_MAX_STATES)).expect("manifest serializes")
}

#[cfg(test)]
mod tests {
    use super::*;
    use jaquay_ir::compile_program;
    use jaquay_lang::parse_program;

    fn dungeon() -> CompiledProgram {
        let src = include_str!("../../../examples/mini_jaquays/dungeon.jaq");
        compile_program(&parse_program(src).unwrap()).unwrap()
    }

    #[test]
    fn save_roundtrip_is_deterministic_and_validated() {
        let prog = dungeon();
        let init = prog.initial_state();
        let a = runtime_core::save_state_json(&prog, &init);
        let b = runtime_core::save_state_json(&prog, &init);
        assert_eq!(a, b);
        let loaded = runtime_core::load_state_json(&prog, &a).unwrap();
        assert_eq!(loaded, init);
        let tampered = a.replace("\"gold\": 5", "\"gold\": 6");
        assert!(
            runtime_core::load_state_json(&prog, &tampered)
                .unwrap_err()
                .to_string()
                .contains("checksum")
        );
        let resealed = runtime_core::reseal_save_json(&tampered).unwrap();
        assert!(runtime_core::load_state_json(&prog, &resealed).is_ok());
        let out_of_range =
            runtime_core::reseal_save_json(&a.replace("\"gold\": 5", "\"gold\": 101")).unwrap();
        assert!(
            runtime_core::load_state_json(&prog, &out_of_range)
                .unwrap_err()
                .to_string()
                .contains("outside int[0..100]")
        );
    }

    #[test]
    fn every_reachable_state_roundtrips_through_save() {
        let prog = dungeon();
        let ex = Exploration::explore(&prog, DEFAULT_MAX_STATES);
        assert!(!ex.is_truncated());
        ex.for_each_state(|_, st| {
            let json = runtime_core::save_state_json(&prog, st);
            assert_eq!(&runtime_core::load_state_json(&prog, &json).unwrap(), st);
        });
    }

    #[test]
    fn manifest_renders_guards_and_statuses() {
        let prog = dungeon();
        let m = navmap_manifest(&prog, DEFAULT_MAX_STATES);
        let edges = m["edges"].as_array().unwrap();
        let vault = edges
            .iter()
            .find(|e| e["from"] == "Courtyard" && e["to"] == "Vault")
            .unwrap();
        assert_eq!(vault["guard"], "lever_pulled && !guard_alive && (Key in inv)");
        assert_eq!(vault["status"], "gated");
        assert_eq!(export_navmap_manifest(&prog), export_navmap_manifest(&prog));
    }

    #[test]
    fn generated_module_uses_jaquay_runtime_without_inlining() {
        let src = generate_rust_module(&dungeon());
        assert!(src.contains("pub use jaquay_runtime as jaquay_rt;"));
        assert!(!src.contains("pub mod jaquay_rt {"));
        assert!(
            src.lines().count() < 800,
            "generated module should be a thin typed wrapper, got {} lines",
            src.lines().count()
        );
    }

    #[test]
    fn save_state_validates_records_and_rejects_tampered_lists() {
        let src = r#"
        record Hero { hp: int[0..5] }
        state {
            hero: Hero = { hp: 3 };
            log: list<int[0..3], 2> = [1];
        }
        action Push() {
            requires len(log) < 2;
            modifies log;
            log = append(log, 2);
        }
        "#;
        let ast = jaquay_lang::parse_program(src).expect("parse");
        let prog = jaquay_ir::compile_program(&ast).expect("compile");
        let st = prog.initial_state();
        let json_str = runtime_core::save_state_json(&prog, &st);
        let reloaded = runtime_core::load_state_json(&prog, &json_str).expect("roundtrip");
        assert_eq!(st, reloaded);

        // Even after resealing the checksum, an over-capacity list MUST be rejected!
        let mut parsed_over: serde_json::Value = serde_json::from_str(&json_str).unwrap();
        parsed_over["vars"]["log"] = serde_json::json!([0, 1, 2]);
        let over_cap =
            runtime_core::reseal_save_json(&serde_json::to_string(&parsed_over).unwrap()).unwrap();
        assert!(
            runtime_core::load_state_json(&prog, &over_cap)
                .unwrap_err()
                .to_string()
                .contains("exceeds declared capacity 2")
        );

        // Even after resealing the checksum, an out-of-range element MUST be rejected!
        let mut parsed_oob: serde_json::Value = serde_json::from_str(&json_str).unwrap();
        parsed_oob["vars"]["log"] = serde_json::json!([99]);
        let oob =
            runtime_core::reseal_save_json(&serde_json::to_string(&parsed_oob).unwrap()).unwrap();
        assert!(
            runtime_core::load_state_json(&prog, &oob)
                .unwrap_err()
                .to_string()
                .contains("outside int[0..3]")
        );

        // Codegen must sanitize scalarized record field names (`hero.hp` -> `hero_hp`).
        let generated = generate_rust_module(&prog);
        assert!(generated.contains("pub hero_hp: i64,"));
        assert!(generated.contains("pub log: Vec<i64>,"));
    }

    #[test]
    fn tag_snake_name_and_codegen_emit_helpers_with_invariant_i1() {
        assert_eq!(tag_snake_name("BetrayedGuildArmed"), "betrayed_guild_armed");
        assert_eq!(tag_snake_name("HTTPReady"), "http_ready");
        assert_eq!(tag_snake_name("already_snake"), "already_snake");
        assert_eq!(tag_snake_name("has2Keys"), "has2_keys");

        let src = r#"
enum Slot { A, B }
region Hall;
state {
    loc: region = Hall;
    betrayed_guild: bool = false;
    has_blade: bool = false;
    scores: map<Slot, int[-2..3]> = { A: -1, B: 2 };
    trail: list<Slot, 2> = [A];
}
tag BetrayedGuildArmed = betrayed_guild && has_blade && scores[A] < 0 && len(trail) == 1;
tag betrayed_guild_armed = !betrayed_guild;
tag MetSage = visited(Sage);

title: Sage
location: Hall
---
Sage: Hello.
===
"#;
        let ast = jaquay_lang::parse_program(src).expect("parse");
        let prog = jaquay_ir::compile_program(&ast).expect("compile");
        let generated = generate_rust_module(&prog);

        // Snapshot-compatible tags appear on BOTH StateSnapshot and GameRuntime (disambiguated on collision).
        assert_eq!(
            generated.matches("pub fn is_betrayed_guild_armed(&self) -> bool").count(),
            2,
            "expected StateSnapshot + GameRuntime methods"
        );
        assert_eq!(
            generated.matches("pub fn is_betrayed_guild_armed_2(&self) -> bool").count(),
            2,
            "expected disambiguated StateSnapshot + GameRuntime methods"
        );
        // `visited(Sage)` tag is NOT snapshot-compatible -> emitted ONLY on GameRuntime!
        assert_eq!(
            generated.matches("pub fn is_met_sage(&self) -> bool").count(),
            1,
            "visited() tag must be emitted only on GameRuntime"
        );
        assert!(generated.contains("COMPILED_PROGRAM_CACHE"));
        assert!(generated.contains("jaquay_ir::eval_bool"));
    }
}
