//! Formatting, initialization, domain-sizing, and diagnostic-stripping methods on `CompiledProgram`.

use crate::ir_values::*;
use crate::ir_stmts::*;
use crate::ir_program::*;
use crate::bitset::BitSet256;


impl CompiledProgram {
    /// Returns a clone with all host/invocation-dependent diagnostic `source_file` paths cleared
    /// (`None`) across tags, actors, interjections, phases, passive checks, builds, and chains.
    ///
    /// Used by `jaquay-codegen` when serializing `EMBEDDED_IR_JSON` so generated Rust modules
    /// never leak machine-specific or CWD-relative paths.
    pub fn without_source_files(&self) -> Self {
        let mut out = self.clone();
        for t in &mut out.tags {
            t.source_file = None;
        }
        for a in &mut out.actors {
            a.source_file = None;
        }
        for ij in &mut out.interjections {
            ij.source_file = None;
        }
        for ph in &mut out.phases {
            ph.source_file = None;
        }
        for clk in &mut out.clocks {
            clk.source_file = None;
        }
        for p in &mut out.passive_checks {
            p.source_file = None;
        }
        for b in &mut out.builds {
            b.source_file = None;
        }
        for c in &mut out.chains {
            c.source_file = None;
        }
        out
    }

    /// Returns a canonicalized clone stripped of all diagnostic file paths (`source_file`) and
    /// source line numbers (`line`) so `program_fingerprint` depends solely on operational IR
    /// semantics (invariant to relative vs. absolute paths, cross-machine checkouts, and
    /// comment/whitespace line shifts).
    pub fn canonical_for_fingerprint(&self) -> Self {
        let mut out = self.without_source_files();
        for t in &mut out.tags {
            t.line = 0;
        }
        for a in &mut out.actors {
            a.line = 0;
        }
        for ij in &mut out.interjections {
            ij.line = 0;
        }
        for ph in &mut out.phases {
            ph.line = 0;
        }
        for clk in &mut out.clocks {
            clk.line = 0;
        }
        for p in &mut out.passive_checks {
            p.line = 0;
        }
        for b in &mut out.builds {
            b.line = 0;
        }
        for c in &mut out.chains {
            c.line = 0;
        }
        for act in &mut out.actions {
            for r in &mut act.requires {
                r.line = 0;
            }
        }
        for node in &mut out.nodes {
            for r in &mut node.requires {
                r.line = 0;
            }
        }
        out
    }

    fn base_initial_var_combos(&self) -> Vec<Vec<Value>> {
        if self.vars.iter().all(|v| v.init_choices.len() <= 1) && self.init_groups.is_empty() {
            return vec![self.vars.iter().map(|v| v.init).collect()];
        }
        let mut combos: Vec<Vec<Value>> = vec![Vec::with_capacity(self.vars.len())];
        for v in &self.vars {
            let choices: &[Value] = if v.init_choices.is_empty() {
                std::slice::from_ref(&v.init)
            } else {
                &v.init_choices
            };
            let mut next = Vec::with_capacity(combos.len() * choices.len());
            for prefix in &combos {
                for &c in choices {
                    let mut row = prefix.clone();
                    row.push(c);
                    next.push(row);
                }
            }
            combos = next;
        }
        for group in &self.init_groups {
            if group.is_empty() {
                continue;
            }
            let mut next = Vec::with_capacity(combos.len() * group.len());
            for row in &combos {
                for choice in group {
                    let mut r = row.clone();
                    for &(vid, val) in choice {
                        r[vid as usize] = val;
                    }
                    next.push(r);
                }
            }
            combos = next;
        }
        combos
    }

    fn world_state_from_vars(&self, vars: Vec<Value>) -> WorldState {
        WorldState {
            vars: StateVars::from_vec(vars),
            visited_nodes: BitSet256::EMPTY,
            once_choices: BitSet256::EMPTY,
            dialogue: None,
            visit_counts: vec![0; self.nodes.len()],
            check_locks: vec![CheckLockState::Open; self.inline_checks.len()],
        }
    }

    /// Returns the deduplicated initial states belonging to declared build profile `build_idx`.
    pub fn build_initial_states(&self, build_idx: usize) -> Vec<WorldState> {
        let Some(profile) = self.builds.get(build_idx) else {
            return Vec::new();
        };
        let mut out: Vec<WorldState> = Vec::new();
        for mut row in self.base_initial_var_combos() {
            for &(vid, val) in &profile.overrides {
                row[vid as usize] = val;
            }
            let st = self.world_state_from_vars(row);
            if !out.contains(&st) {
                out.push(st);
            }
        }
        out
    }

    pub fn initial_state(&self) -> WorldState {
        if !self.builds.is_empty()
            && let Some(first) = self.build_initial_states(0).into_iter().next()
        {
            return first;
        }
        WorldState {
            vars: self.vars.iter().map(|v| v.init).collect(),
            visited_nodes: BitSet256::EMPTY,
            once_choices: BitSet256::EMPTY,
            dialogue: None,
            visit_counts: vec![0; self.nodes.len()],
            check_locks: vec![CheckLockState::Open; self.inline_checks.len()],
        }
    }

    /// Returns all initial states in canonical order (`build` profiles and/or `one_of { ... }` expansion).
    pub fn initial_states(&self) -> Vec<WorldState> {
        if !self.builds.is_empty() {
            let mut out: Vec<WorldState> = Vec::new();
            for bi in 0..self.builds.len() {
                for st in self.build_initial_states(bi) {
                    if !out.contains(&st) {
                        out.push(st);
                    }
                }
            }
            return out;
        }
        self.base_initial_var_combos()
            .into_iter()
            .map(|vars| self.world_state_from_vars(vars))
            .collect()
    }

    /// Encodes a scalar list element into its compact `u16` domain offset; returns `None` if out of domain.
    pub fn list_encode_elem(&self, elem_ty: &IrType, v: Value) -> Option<u16> {
        let n = self.domain_size(elem_ty)?;
        let raw = encode_entry(elem_ty, v)?;
        if (raw as u128) >= n || raw > u16::MAX as u64 {
            return None;
        }
        Some(raw as u16)
    }

    /// Decodes a compact `u16` domain offset back into its typed scalar `Value`.
    #[inline]
    pub fn list_decode_elem(&self, elem_ty: &IrType, raw: u16) -> Value {
        decode_entry(elem_ty, raw as u64)
    }

    /// Number of distinct values of a scalar type (`None` for sets/maps).
    #[inline]
    pub fn domain_size(&self, ty: &IrType) -> Option<u128> {
        domain_size_with(ty, |eid| self.enums[eid as usize].variants.len(), self.regions.len())
    }

    /// Bit width of one packed map entry of type `value_ty`.
    #[inline]
    pub fn map_entry_bits(&self, value_ty: &IrType) -> u32 {
        bits_for_domain(self.domain_size(value_ty).unwrap_or(1))
    }

    /// Reads entry `key` of packed map `packed` whose values have type `value_ty`.
    #[inline]
    pub fn map_get(&self, value_ty: &IrType, packed: u64, key: u16) -> Value {
        if matches!(value_ty, IrType::Bool) {
            return Value::Bool(((packed >> (key as u32).min(63)) & 1) != 0);
        }
        let w = self.map_entry_bits(value_ty);
        let raw = (packed >> shift_for(key, w)) & entry_mask(w);
        decode_entry(value_ty, raw)
    }

    /// Writes entry `key`; returns `None` if `v` lies outside `value_ty`'s domain.
    pub fn map_set(&self, value_ty: &IrType, packed: u64, key: u16, v: Value) -> Option<u64> {
        let n = self.domain_size(value_ty)?;
        let raw = encode_entry(value_ty, v)?;
        if (raw as u128) >= n {
            return None;
        }
        let w = self.map_entry_bits(value_ty);
        let sh = shift_for(key, w);
        Some(jaquay_kernel::v1::apply_masked_update(
            packed,
            raw << sh,
            entry_mask(w) << sh,
        ))
    }

    /// All values of a finite parameter/`choose` domain type, in canonical order.
    pub fn param_domain(&self, ty: &IrType) -> Vec<Value> {
        match ty {
            IrType::Bool => vec![Value::Bool(false), Value::Bool(true)],
            IrType::Enum(eid) => (0..self.enums[*eid as usize].variants.len())
                .map(|v| Value::Enum(v as u16))
                .collect(),
            IrType::Region => (0..self.regions.len())
                .map(|r| Value::Region(r as u16))
                .collect(),
            IrType::IntRange { lo, hi } if (*hi as i128) - (*lo as i128) < 64 => {
                (*lo..=*hi).map(Value::Int).collect()
            }
            _ => Vec::new(),
        }
    }

    /// Zero-allocation membership test equivalent to `self.param_domain(ty).contains(&val)`.
    pub fn value_in_param_domain(&self, ty: &IrType, val: Value) -> bool {
        match (ty, val) {
            (IrType::Bool, Value::Bool(_)) => true,
            (IrType::Enum(eid), Value::Enum(v)) => {
                (v as usize) < self.enums[*eid as usize].variants.len()
            }
            (IrType::Region, Value::Region(r)) => (r as usize) < self.regions.len(),
            (IrType::IntRange { lo, hi }, Value::Int(n))
                if (*hi as i128) - (*lo as i128) < 64 =>
            {
                n >= *lo && n <= *hi
            }
            _ => false,
        }
    }

    /// Cartesian product of all parameter domains of `action_id` (lexicographic order).
    pub fn action_arg_tuples(&self, action_id: u16) -> Vec<Vec<Value>> {
        let mut tuples: Vec<Vec<Value>> = vec![Vec::new()];
        for p in &self.actions[action_id as usize].params {
            let dom = self.param_domain(&p.ty);
            let mut next = Vec::with_capacity(tuples.len() * dom.len());
            for t in &tuples {
                for v in &dom {
                    let mut t2 = t.clone();
                    t2.push(*v);
                    next.push(t2);
                }
            }
            tuples = next;
        }
        tuples
    }

    fn format_args(&self, tys: &[&IrType], vals: &[Value]) -> String {
        vals.iter()
            .enumerate()
            .map(|(i, v)| match tys.get(i) {
                Some(ty) => self.format_value(ty, *v),
                None => self.format_untyped_value(*v),
            })
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// Formats a label without `choose` picks (used for fairness selector matching).
    pub fn format_label_core(&self, label: &TransitionLabel) -> String {
        match label {
            TransitionLabel::Action {
                action_id,
                branch,
                args,
                ..
            } => {
                let act = &self.actions[*action_id as usize];
                let mut s = act.name.clone();
                if !args.is_empty() {
                    let tys: Vec<&IrType> = act.params.iter().map(|p| &p.ty).collect();
                    s = format!("{s}({})", self.format_args(&tys, args));
                }
                if let Some(b) = branch {
                    s = format!("{s}::{b}");
                }
                s
            }
            other => self.format_label(other),
        }
    }

    pub fn format_label(&self, label: &TransitionLabel) -> String {
        match label {
            TransitionLabel::Move { from, to } => {
                format!(
                    "Move({}->{})",
                    self.regions[*from as usize], self.regions[*to as usize]
                )
            }
            TransitionLabel::Action {
                picks, ..
            } => {
                let core = self.format_label_core(label);
                if picks.is_empty() {
                    core
                } else {
                    let picked: Vec<String> = picks
                        .iter()
                        .map(|(eid, vid)| {
                            if *eid == u16::MAX {
                                self.format_value(&IrType::Region, Value::Region(*vid))
                            } else {
                                self.format_value(&IrType::Enum(*eid), Value::Enum(*vid))
                            }
                        })
                        .collect();
                    format!("{core} [choose {}]", picked.join(", "))
                }
            }
            TransitionLabel::EnterDialogue {
                node_id, outcomes, ..
            } => {
                let base = format!("Talk({})", self.nodes[*node_id as usize].title);
                if outcomes.is_empty() {
                    base
                } else {
                    format!("{base} [{}]", outcomes.join(", "))
                }
            }
            TransitionLabel::ChooseDialogue {
                node_id,
                choice_idx: _,
                label,
                outcomes,
                ..
            } => {
                let base = format!(
                    "Choose({}: \"{}\")",
                    self.nodes[*node_id as usize].title, label
                );
                if outcomes.is_empty() {
                    base
                } else {
                    format!("{base} [{}]", outcomes.join(", "))
                }
            }
        }
    }

    pub fn format_state(&self, state: &WorldState) -> String {
        let mut parts = Vec::new();
        for (i, v) in self.vars.iter().enumerate() {
            let val_s = self.format_value(&v.ty, state.vars[i]);
            parts.push(format!("{}={}", v.name, val_s));
        }
        if let Some(d) = &state.dialogue {
            parts.push(format!(
                "dialogue={}@pc{}",
                self.nodes[d.node_id as usize].title, d.pc
            ));
        }
        for (i, n) in self.nodes.iter().enumerate() {
            if n.counts_visits {
                let c = state.visit_counts.get(i).copied().unwrap_or(0);
                parts.push(format!("visit_count({})={c}", n.title));
            }
        }
        for (i, chk) in self.inline_checks.iter().enumerate() {
            match state.check_locks.get(i).cloned().unwrap_or(CheckLockState::Open) {
                CheckLockState::Open => {}
                CheckLockState::Passed => parts.push(format!("check({})=passed", chk.name)),
                CheckLockState::LockedPermanent => parts.push(format!("check({})=locked", chk.name)),
                CheckLockState::LockedAtWatermark(wm) => {
                    parts.push(format!("check({})=locked@{wm}", chk.name))
                }
                CheckLockState::LockedWithTriggers {
                    watermark,
                    bool_mask,
                    ..
                } => {
                    parts.push(format!(
                        "check({})=locked@{watermark}(mask={bool_mask:#x})",
                        chk.name
                    ))
                }
            }
        }
        parts.join(", ")
    }

    /// Best-effort rendering of a value without static type info (enum ids shown by
    /// searching for a unique variant index is impossible, so ids are shown raw).
    pub fn format_untyped_value(&self, val: Value) -> String {
        match val {
            Value::Bool(b) => b.to_string(),
            Value::Int(n) => n.to_string(),
            Value::Region(r) => self
                .regions
                .get(r as usize)
                .cloned()
                .unwrap_or_else(|| format!("region#{r}")),
            Value::Enum(e) => format!("variant#{e}"),
            Value::Set(m) => format!("set#{m:#x}"),
            Value::Map(m) => format!("map#{m:#x}"),
            Value::List { len, elems } => {
                let items: Vec<String> = elems[..(len as usize).min(MAX_LIST_LEN)]
                    .iter()
                    .map(|x| x.to_string())
                    .collect();
                format!("[{}]", items.join(", "))
            }
        }
    }

    pub fn format_value(&self, ty: &IrType, val: Value) -> String {
        match (ty, val) {
            (_, Value::Bool(b)) => b.to_string(),
            (_, Value::Int(n)) => n.to_string(),
            (IrType::Region, Value::Region(r)) => self.regions[r as usize].clone(),
            (IrType::Enum(eid), Value::Enum(vid)) => {
                self.enums[*eid as usize].variants[vid as usize].clone()
            }
            (IrType::RegionSet, Value::Set(mask)) => {
                let mut items = Vec::new();
                for (idx, r) in self.regions.iter().enumerate() {
                    if mask.contains(idx as u32) {
                        items.push(r.as_str());
                    }
                }
                format!("{{{}}}", items.join(", "))
            }
            (IrType::Set(eid), Value::Set(mask)) => {
                let en = &self.enums[*eid as usize];
                let items: Vec<&str> = en
                    .variants
                    .iter()
                    .enumerate()
                    .filter(|(idx, _)| mask.contains(*idx as u32))
                    .map(|(_, name)| name.as_str())
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            (IrType::Map { key, value }, Value::Map(packed)) => {
                let en = &self.enums[*key as usize];
                let items: Vec<String> = en
                    .variants
                    .iter()
                    .enumerate()
                    .map(|(k, name)| {
                        let v = self.map_get(value, packed, k as u16);
                        format!("{name}: {}", self.format_value(value, v))
                    })
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            (IrType::List { elem, .. }, Value::List { len, elems }) => {
                let n = (len as usize).min(MAX_LIST_LEN);
                let items: Vec<String> = elems[..n]
                    .iter()
                    .map(|&raw| {
                        let v = self.list_decode_elem(elem, raw);
                        self.format_value(elem, v)
                    })
                    .collect();
                format!("[{}]", items.join(", "))
            }
            _ => format!("{val:?}"),
        }
    }
}

