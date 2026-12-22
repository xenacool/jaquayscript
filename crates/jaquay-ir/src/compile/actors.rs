//! First-class mortal actor entity registration, predicate lowering, and mutation lowering
//! (Issue #25).
//!
//! Lowers `actor <Name> { ... }` declarations into scalarized `IrVar`s (`Name.status`, optional
//! `Name.loc`, optional `Name.disposition`) plus an auto-synthesized `Actor` enum, `ActorStatus`
//! enum (`Alive`, `Dead`, `Hostile`, `Captured`), and an optional shared `party: set<Actor>`
//! variable when companions are present.

use super::*;
use crate::bitset::{BitSet256, MAX_BITSET_BITS};
use crate::{ir_program::*, ir_stmts::*, ir_values::*};
use jaquay_lang::*;

const ACTOR_STATUS_VARIANTS: [&str; 4] = ["Alive", "Dead", "Hostile", "Captured"];

/// Registers synthetic `ActorStatus` and `Actor` enums when `prog.actors` is non-empty.
/// Called right after user enums and regions are registered, BEFORE `const` / `record` / `state`
/// resolution so user states, `pure def`s, actions, and properties can use `Actor` and `ActorStatus`.
pub(super) fn register_actor_enums(sym: &mut SymTab, actors: &[ActorDecl]) -> Result<(), CompileError> {
    if actors.is_empty() {
        return Ok(());
    }
    if actors.len() > MAX_BITSET_BITS {
        return Err(CompileError::Check(format!(
            "at most {MAX_BITSET_BITS} actors are supported by BitSet256"
        )));
    }

    // 1. Register `ActorStatus` enum
    if sym.enum_by_name.contains_key("ActorStatus") {
        return Err(CompileError::Check(
            "cannot declare `enum ActorStatus` alongside `actor` declarations (`ActorStatus` is built-in)".into(),
        ));
    }
    let status_eid = sym.enums.len() as u16;
    for (vi, &vname) in ACTOR_STATUS_VARIANTS.iter().enumerate() {
        if sym.variants.insert(vname.to_string(), (status_eid, vi as u16)).is_some() {
            return Err(CompileError::Check(format!(
                "enum variant '{vname}' conflicts with built-in `ActorStatus::{vname}`"
            )));
        }
    }
    sym.enum_by_name.insert("ActorStatus".to_string(), status_eid);
    sym.enums.push(IrEnum {
        id: status_eid,
        name: "ActorStatus".to_string(),
        variants: ACTOR_STATUS_VARIANTS.iter().map(|s| (*s).to_string()).collect(),
        symmetric: false,
    });
    sym.actor_status_enum_id = Some(status_eid);

    // 2. Register `Actor` enum with one variant per declared actor
    if sym.enum_by_name.contains_key("Actor") {
        return Err(CompileError::Check(
            "cannot declare `enum Actor` alongside `actor` declarations (`Actor` is built-in)".into(),
        ));
    }
    let actor_eid = sym.enums.len() as u16;
    let mut actor_variants = Vec::with_capacity(actors.len());
    for (vi, a) in actors.iter().enumerate() {
        if sym.region_by_name.contains_key(&a.name) {
            return Err(CompileError::Check(format!(
                "actor '{}' conflicts with a declared region of the same name",
                a.name
            )));
        }
        if sym.variants.insert(a.name.clone(), (actor_eid, vi as u16)).is_some() {
            return Err(CompileError::Check(format!(
                "duplicate actor or enum variant name '{}'",
                a.name
            )));
        }
        actor_variants.push(a.name.clone());
    }
    sym.enum_by_name.insert("Actor".to_string(), actor_eid);
    sym.enums.push(IrEnum {
        id: actor_eid,
        name: "Actor".to_string(),
        variants: actor_variants,
        symmetric: false,
    });
    sym.actor_enum_id = Some(actor_eid);
    Ok(())
}

/// Allocates scalarized per-actor state variables (`Name.status`, optional `Name.loc`, optional
/// `Name.disposition`) and the shared `party: set<Actor>` variable (if any actor is a companion).
/// Called AFTER user `state { ... }` variables so `loc_var_id` always binds to the player's `loc`.
pub(super) fn register_actor_vars(sym: &mut SymTab, actors: &[ActorDecl]) -> Result<(), CompileError> {
    if actors.is_empty() {
        return Ok(());
    }
    let status_eid = sym.actor_status_enum_id.expect("actor_status_enum_id registered");
    let actor_eid = sym.actor_enum_id.expect("actor_enum_id registered");
    let status_ty = IrType::Enum(status_eid);

    let has_companions = actors.iter().any(|a| a.companion || a.in_party);
    let mut init_party = BitSet256::EMPTY;

    for (idx, a) in actors.iter().enumerate() {
        let aid = idx as u16;
        if sym.var_by_name.contains_key(&a.name) || sym.record_vars.contains_key(&a.name) {
            return Err(CompileError::Check(format!(
                "actor '{}' conflicts with state variable of the same name",
                a.name
            )));
        }
        // Validate `home`
        let home = match &a.home {
            Some(rname) => {
                let &rid = sym.region_by_name.get(rname).ok_or_else(|| {
                    CompileError::Check(format!(
                        "actor '{}': unknown home region '{rname}'",
                        a.name
                    ))
                })?;
                Some(rid)
            }
            None => {
                if !sym.regions.is_empty() {
                    return Err(CompileError::Check(format!(
                        "actor '{}': `home: <Region>` is required when regions are declared",
                        a.name
                    )));
                }
                None
            }
        };

        // Evaluate initial `status` (defaults to `Alive`)
        let init_status = match &a.status {
            Some(expr) => eval_const_init(sym, &format!("{}.status", a.name), &status_ty, expr)?,
            None => Value::Enum(ACTOR_STATUS_ALIVE),
        };
        if a.in_party && init_status != Value::Enum(ACTOR_STATUS_ALIVE) {
            return Err(CompileError::Check(format!(
                "actor '{}': cannot initialize `in_party: true` when initial `status` is not `Alive` (Invariant I-Actor2)",
                a.name
            )));
        }
        if a.in_party {
            init_party.set(aid as u32);
        }

        // Allocate `{Name}.status`
        let status_var_id = push_actor_var(
            sym,
            format!("{}.status", a.name),
            status_ty.clone(),
            init_status,
        )?;

        // Allocate `{Name}.loc` unless `stationary: true` or no regions exist
        let loc_var_id = if let Some(home_rid) = home {
            if a.stationary {
                None
            } else {
                Some(push_actor_var(
                    sym,
                    format!("{}.loc", a.name),
                    IrType::Region,
                    Value::Region(home_rid),
                )?)
            }
        } else {
            None
        };

        // Allocate `{Name}.disposition` if declared
        let disposition_var_id = match (&a.disposition_ty, &a.disposition_init) {
            (Some(dty_ast), Some(dinit_ast)) => {
                let dty = resolve_type(sym, dty_ast, &format!("actor '{}'.disposition", a.name))?;
                if !matches!(dty, IrType::IntRange { .. }) {
                    return Err(CompileError::Check(format!(
                        "actor '{}': `disposition` must have bounded `int[lo..hi]` type",
                        a.name
                    )));
                }
                let dinit = eval_const_init(sym, &format!("{}.disposition", a.name), &dty, dinit_ast)?;
                Some(push_actor_var(
                    sym,
                    format!("{}.disposition", a.name),
                    dty,
                    dinit,
                )?)
            }
            (None, None) => None,
            _ => {
                return Err(CompileError::Check(format!(
                    "actor '{}': incomplete `disposition` declaration",
                    a.name
                )));
            }
        };

        sym.actor_by_name.insert(a.name.clone(), aid);
        sym.actors.push(IrActor {
            id: aid,
            name: a.name.clone(),
            home,
            status_var_id,
            loc_var_id,
            disposition_var_id,
            companion: a.companion || a.in_party,
            killable: a.killable,
            stationary: a.stationary,
            line: a.line,
            source_file: a.source_file.clone(),
        });
    }

    if has_companions {
        if sym.var_by_name.contains_key("party") || sym.record_vars.contains_key("party") {
            return Err(CompileError::Check(
                "state variable 'party' conflicts with built-in companion `party: set<Actor>`".into(),
            ));
        }
        let pvid = push_actor_var(
            sym,
            "party".to_string(),
            IrType::Set(actor_eid),
            Value::Set(init_party),
        )?;
        sym.party_var_id = Some(pvid);
    }

    Ok(())
}

fn push_actor_var(
    sym: &mut SymTab,
    name: String,
    ty: IrType,
    init: Value,
) -> Result<u16, CompileError> {
    if sym.vars.len() >= MAX_BITSET_BITS {
        return Err(CompileError::Check(format!(
            "at most {MAX_BITSET_BITS} state variables (including scalarized actor/record fields) are supported by the BitSet256 frame mask"
        )));
    }
    let vid = sym.vars.len() as u16;
    if sym.var_by_name.insert(name.clone(), vid).is_some() {
        return Err(CompileError::Check(format!(
            "duplicate state variable '{name}'"
        )));
    }
    sym.vars.push(IrVar {
        id: vid,
        name,
        ty,
        init,
        init_choices: Vec::new(),
    });
    Ok(vid)
}

/// Lowers `base.field` when `base` is a static actor name (`Vespera`, `Vespera'`,
/// `old(Vespera)`) or a dynamic expression of type `Actor`. Returns `Ok(None)` if `base` is
/// not an actor expression (so caller falls back to record field access).
pub(super) fn try_lower_actor_field_access(
    sym: &SymTab,
    base: &Expr,
    field: &str,
    ctx: ExprCtx<'_>,
) -> Result<Option<(IrExpr, IrType)>, CompileError> {
    if sym.actors.is_empty() {
        return Ok(None);
    }
    let actor_eid = sym.actor_enum_id.expect("actor_enum_id");

    // 1. Static `Vespera' . field` or `old(Vespera) . field`
    match base {
        Expr::PrimedIdent(name) => {
            if let Some(&aid) = sym.actor_by_name.get(name) {
                if !ctx.allow_primed {
                    return Err(CompileError::Check(format!(
                        "primed actor '{name}'' is only allowed in transition_invariant or ensures"
                    )));
                }
                return Ok(Some(static_actor_field_expr(sym, aid, field, VarRefKind::Primed)?));
            }
            return Ok(None);
        }
        Expr::OldIdent(name) => {
            if let Some(&aid) = sym.actor_by_name.get(name) {
                if !ctx.allow_old {
                    return Err(CompileError::Check(format!(
                        "old({name}) is only allowed inside ensures contracts"
                    )));
                }
                return Ok(Some(static_actor_field_expr(sym, aid, field, VarRefKind::Old)?));
            }
            return Ok(None);
        }
        Expr::Ident(name) => {
            // Check shadowing by local/quant/let/record first
            let is_bound = ctx.quant_env.iter().any(|(q, _)| q == name)
                || ctx.let_env.iter().any(|(n, _, _)| n == name)
                || ctx.locals.iter().any(|(n, _)| n == name)
                || ctx.record_lets.iter().any(|(n, _, _)| n == name)
                || sym.record_vars.contains_key(name);
            if !is_bound
                && let Some(&aid) = sym.actor_by_name.get(name)
            {
                return Ok(Some(static_actor_field_expr(sym, aid, field, VarRefKind::Curr)?));
            }
        }
        _ => {}
    }

    // 2. If it's a record expression, don't touch it
    if is_record_expr(sym, base, ctx) {
        return Ok(None);
    }

    // 3. Dynamic expression of type `Actor` (e.g. quantifier var `a` or action param `a: Actor`)
    let (ir_base, base_ty) = lower_expr(sym, base, ctx)?;
    if base_ty != IrType::Enum(actor_eid) {
        return Ok(None);
    }
    Ok(Some(dynamic_actor_field_expr(sym, ir_base, field)?))
}

#[derive(Clone, Copy)]
enum VarRefKind {
    Curr,
    Primed,
    Old,
}

fn make_var_ref(vid: u16, kind: VarRefKind) -> IrExpr {
    match kind {
        VarRefKind::Curr => IrExpr::Var(vid),
        VarRefKind::Primed => IrExpr::PrimedVar(vid),
        VarRefKind::Old => IrExpr::OldVar(vid),
    }
}

fn static_actor_field_expr(
    sym: &SymTab,
    aid: u16,
    field: &str,
    kind: VarRefKind,
) -> Result<(IrExpr, IrType), CompileError> {
    let a = &sym.actors[aid as usize];
    match field {
        "status" => Ok((
            make_var_ref(a.status_var_id, kind),
            sym.vars[a.status_var_id as usize].ty.clone(),
        )),
        "loc" => {
            if let Some(lv) = a.loc_var_id {
                Ok((make_var_ref(lv, kind), IrType::Region))
            } else if let Some(home_rid) = a.home {
                Ok((IrExpr::Const(Value::Region(home_rid)), IrType::Region))
            } else {
                Err(CompileError::Check(format!(
                    "actor '{}' has no location (no regions declared)",
                    a.name
                )))
            }
        }
        "home" => {
            let Some(home_rid) = a.home else {
                return Err(CompileError::Check(format!(
                    "actor '{}' has no `home` region",
                    a.name
                )));
            };
            Ok((IrExpr::Const(Value::Region(home_rid)), IrType::Region))
        }
        "disposition" => {
            let Some(dv) = a.disposition_var_id else {
                return Err(CompileError::Check(format!(
                    "actor '{}' does not declare a `disposition` field",
                    a.name
                )));
            };
            Ok((make_var_ref(dv, kind), sym.vars[dv as usize].ty.clone()))
        }
        other => Err(CompileError::Check(format!(
            "actor '{}' has no field '{other}' (expected `status`, `loc`, `home`, or `disposition`)",
            a.name
        ))),
    }
}

fn dynamic_actor_field_expr(
    sym: &SymTab,
    actor_ir: IrExpr,
    field: &str,
) -> Result<(IrExpr, IrType), CompileError> {
    if let IrExpr::Const(Value::Enum(aid)) = actor_ir {
        return static_actor_field_expr(sym, aid, field, VarRefKind::Curr);
    }
    let mut arms = Vec::with_capacity(sym.actors.len());
    let mut out_ty: Option<IrType> = None;
    for a in &sym.actors {
        let (arm_ir, arm_ty) = static_actor_field_expr(sym, a.id, field, VarRefKind::Curr)?;
        out_ty = Some(match out_ty {
            None => arm_ty,
            Some(IrType::IntRange { lo: l1, hi: h1 }) => match arm_ty {
                IrType::IntRange { lo: l2, hi: h2 } => IrType::IntRange {
                    lo: l1.min(l2),
                    hi: h1.max(h2),
                },
                other => other,
            },
            Some(prev) => prev,
        });
        arms.push((Value::Enum(a.id), arm_ir));
    }
    Ok((
        IrExpr::Match {
            scrutinee: Box::new(actor_ir),
            arms,
            default: None,
        },
        out_ty.expect("non-empty actors"),
    ))
}

/// Lowers built-in actor predicates: `alive(A)`, `dead(A)`, `hostile(A)`, `captured(A)`,
/// `present(A)`, `in_party(A)`. Returns `Ok(None)` if `name` is not an actor built-in.
pub(super) fn try_lower_actor_builtin_call(
    sym: &SymTab,
    name: &str,
    args: &[Expr],
    ctx: ExprCtx<'_>,
) -> Result<Option<(IrExpr, IrType)>, CompileError> {
    let is_actor_builtin = matches!(
        name,
        "alive" | "dead" | "hostile" | "captured" | "present" | "in_party"
    );
    if !is_actor_builtin {
        return Ok(None);
    }
    let Some(actor_eid) = sym.actor_enum_id else {
        return Err(CompileError::Check(format!(
            "{name}(): no `actor` declarations exist in this program"
        )));
    };
    if args.len() != 1 {
        return Err(CompileError::Check(format!(
            "{name}(Actor) takes 1 argument"
        )));
    }
    let (actor_ir, aty) = lower_expr(sym, &args[0], ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{name}(): argument must have type `Actor`, got {aty:?}"
        )));
    }
    let res = match name {
        "alive" => actor_status_eq(sym, actor_ir, ACTOR_STATUS_ALIVE)?,
        "dead" => actor_status_eq(sym, actor_ir, ACTOR_STATUS_DEAD)?,
        "hostile" => actor_status_eq(sym, actor_ir, ACTOR_STATUS_HOSTILE)?,
        "captured" => actor_status_eq(sym, actor_ir, ACTOR_STATUS_CAPTURED)?,
        "in_party" => actor_in_party_expr(sym, actor_ir)?,
        "present" => actor_present_expr(sym, actor_ir)?,
        _ => unreachable!(),
    };
    Ok(Some((res, IrType::Bool)))
}

pub(super) fn actor_status_eq(
    sym: &SymTab,
    actor_ir: IrExpr,
    status_variant: u16,
) -> Result<IrExpr, CompileError> {
    let (status_ir, _) = dynamic_actor_field_expr(sym, actor_ir, "status")?;
    Ok(IrExpr::Binary(
        BinaryOp::Eq,
        Box::new(status_ir),
        Box::new(IrExpr::Const(Value::Enum(status_variant))),
    ))
}

fn actor_in_party_expr(sym: &SymTab, actor_ir: IrExpr) -> Result<IrExpr, CompileError> {
    let Some(pvid) = sym.party_var_id else {
        return Ok(IrExpr::Const(Value::Bool(false)));
    };
    if let IrExpr::Const(Value::Enum(aid)) = &actor_ir
        && !sym.actors[*aid as usize].companion
    {
        return Ok(IrExpr::Const(Value::Bool(false)));
    }
    let mem = IrExpr::Binary(
        BinaryOp::In,
        Box::new(actor_ir.clone()),
        Box::new(IrExpr::Var(pvid)),
    );
    let alive = actor_status_eq(sym, actor_ir, ACTOR_STATUS_ALIVE)?;
    Ok(IrExpr::Binary(BinaryOp::And, Box::new(mem), Box::new(alive)))
}

pub(super) fn actor_present_expr(sym: &SymTab, actor_ir: IrExpr) -> Result<IrExpr, CompileError> {
    let alive = actor_status_eq(sym, actor_ir.clone(), ACTOR_STATUS_ALIVE)?;
    let Some(loc_vid) = sym.loc_var else {
        return Ok(alive);
    };
    let (aloc_ir, _) = dynamic_actor_field_expr(sym, actor_ir.clone(), "loc")?;
    let at_same_loc = IrExpr::Binary(
        BinaryOp::Eq,
        Box::new(aloc_ir),
        Box::new(IrExpr::Var(loc_vid)),
    );
    let loc_or_party = match sym.party_var_id {
        Some(pvid) => {
            let can_be_in_party = match &actor_ir {
                IrExpr::Const(Value::Enum(aid)) => sym.actors[*aid as usize].companion,
                _ => true,
            };
            if can_be_in_party {
                let in_p = IrExpr::Binary(
                    BinaryOp::In,
                    Box::new(actor_ir),
                    Box::new(IrExpr::Var(pvid)),
                );
                IrExpr::Binary(BinaryOp::Or, Box::new(in_p), Box::new(at_same_loc))
            } else {
                at_same_loc
            }
        }
        None => at_same_loc,
    };
    Ok(IrExpr::Binary(
        BinaryOp::And,
        Box::new(alive),
        Box::new(loc_or_party),
    ))
}

fn companion_mask(sym: &SymTab) -> BitSet256 {
    let mut m = BitSet256::EMPTY;
    for a in &sym.actors {
        if a.companion {
            m.set(a.id as u32);
        }
    }
    m
}

fn party_remove_action_stmt(pvid: u16, actor_ir: IrExpr) -> IrActionStmt {
    IrActionStmt::Assign {
        var_id: pvid,
        op: AssignOp::Assign,
        expr: IrExpr::Binary(
            BinaryOp::Diff,
            Box::new(IrExpr::Var(pvid)),
            Box::new(singleton_actor_set(actor_ir)),
        ),
    }
}

fn party_add_action_stmt(pvid: u16, actor_ir: IrExpr) -> IrActionStmt {
    IrActionStmt::Assign {
        var_id: pvid,
        op: AssignOp::Assign,
        expr: IrExpr::Binary(
            BinaryOp::Union,
            Box::new(IrExpr::Var(pvid)),
            Box::new(singleton_actor_set(actor_ir)),
        ),
    }
}

fn singleton_actor_set(actor_ir: IrExpr) -> IrExpr {
    if let IrExpr::Const(Value::Enum(aid)) = actor_ir {
        IrExpr::Const(Value::Set(BitSet256::EMPTY.insert(aid as u32)))
    } else {
        IrExpr::SetOf(vec![actor_ir])
    }
}

/// Emits the automatic party cleanup after an actor's status is mutated (`if status != Alive { party = party diff {A} }`).
pub(super) fn maybe_emit_party_cleanup_action(
    sym: &SymTab,
    aid: u16,
    modifies_mask: BitSet256,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<(), CompileError> {
    let a = &sym.actors[aid as usize];
    if !a.companion {
        return Ok(());
    }
    let Some(pvid) = sym.party_var_id else {
        return Ok(());
    };
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: mutating companion '{}.status' may remove '{}' from `party`; list '{}' or `party` in `modifies` (Hard-Core Invariant I3)",
            a.name, a.name, a.name
        )));
    }
    let not_alive = IrExpr::Binary(
        BinaryOp::Ne,
        Box::new(IrExpr::Var(a.status_var_id)),
        Box::new(IrExpr::Const(Value::Enum(ACTOR_STATUS_ALIVE))),
    );
    out.push(IrActionStmt::If {
        cond: not_alive,
        then_body: vec![party_remove_action_stmt(pvid, IrExpr::Const(Value::Enum(aid)))],
        else_body: Vec::new(),
    });
    Ok(())
}

/// Emits automatic party cleanup inside a Yarn dialogue instruction stream.
pub(super) fn maybe_emit_party_cleanup_dialogue(
    sym: &SymTab,
    aid: u16,
    modifies_mask: BitSet256,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    let a = &sym.actors[aid as usize];
    if !a.companion {
        return Ok(());
    }
    let Some(pvid) = sym.party_var_id else {
        return Ok(());
    };
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: mutating companion '{}.status' may remove '{}' from `party`; list '{}' or `party` in `modifies:` (Hard-Core Invariant I3)",
            a.name, a.name, a.name
        )));
    }
    let not_alive = IrExpr::Binary(
        BinaryOp::Ne,
        Box::new(IrExpr::Var(a.status_var_id)),
        Box::new(IrExpr::Const(Value::Enum(ACTOR_STATUS_ALIVE))),
    );
    let jif_idx = out.len();
    out.push(DialogueInstr::JumpIfFalse {
        cond: not_alive,
        target_pc: 0,
    });
    out.push(DialogueInstr::Set {
        var_id: pvid,
        op: AssignOp::Assign,
        expr: IrExpr::Binary(
            BinaryOp::Diff,
            Box::new(IrExpr::Var(pvid)),
            Box::new(singleton_actor_set(IrExpr::Const(Value::Enum(aid)))),
        ),
    });
    let end_pc = out.len() as u16;
    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
        *target_pc = end_pc;
    }
    Ok(())
}

/// Emits a deterministic `if actor == 0 { ... } else if actor == 1 { ... } ...` dispatch chain
/// using standard `IrActionStmt::If` so every backend (`eval`, `bdd`, `slice`, `por`, `export_smv`,
/// and Lean oracle) handles dynamic actor writes natively without a new IR statement variant.
fn actor_dispatch_if(actor_ir: IrExpr, arms: Vec<(Value, Vec<IrActionStmt>)>) -> Vec<IrActionStmt> {
    let mut iter = arms.into_iter().rev();
    let Some((_, mut acc)) = iter.next() else {
        return Vec::new();
    };
    for (val, body) in iter {
        let cond = IrExpr::Binary(
            BinaryOp::Eq,
            Box::new(actor_ir.clone()),
            Box::new(IrExpr::Const(val)),
        );
        acc = vec![IrActionStmt::If {
            cond,
            then_body: body,
            else_body: acc,
        }];
    }
    acc
}

/// Lowers dynamic `local_actor.field op= expr;` inside an action body (when `var` is a local of
/// type `Actor` rather than a static record/actor name).
#[allow(clippy::too_many_arguments)]
pub(super) fn try_lower_dynamic_actor_field_assign(
    sym: &SymTab,
    var: &str,
    field: &str,
    op: AssignOp,
    expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<bool, CompileError> {
    let Some(actor_eid) = sym.actor_enum_id else {
        return Ok(false);
    };
    let Some(local_idx) = ctx
        .locals
        .iter()
        .rposition(|(n, ty)| n == var && *ty == IrType::Enum(actor_eid))
    else {
        return Ok(false);
    };

    let mut arms = Vec::with_capacity(sym.actors.len());
    for a in &sym.actors {
        let vid = match field {
            "status" => a.status_var_id,
            "loc" => a.loc_var_id.ok_or_else(|| {
                CompileError::Check(format!(
                    "{ctx_label}: cannot assign `{var}.loc` because actor '{}' is stationary or has no location",
                    a.name
                ))
            })?,
            "disposition" => a.disposition_var_id.ok_or_else(|| {
                CompileError::Check(format!(
                    "{ctx_label}: cannot assign `{var}.disposition` because actor '{}' does not declare `disposition`",
                    a.name
                ))
            })?,
            other => {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: actor has no mutable field '{other}'"
                )));
            }
        };
        if !modifies_mask.contains(vid as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: mutates '{}.{field}' via `{var}.{field}` without listing `Actor` or '{}' in `modifies` (Hard-Core Invariant I3)",
                a.name, a.name
            )));
        }
        let vty = sym.vars[vid as usize].ty.clone();
        let (ir_e, ety) = lower_expr_hint(sym, expr, ctx, Some(&vty))?;
        check_assign_types(&vty, op, &ety, &format!("{}.{field}", a.name), ctx_label)?;
        let mut arm_body = vec![IrActionStmt::Assign {
            var_id: vid,
            op,
            expr: ir_e,
        }];
        if field == "status" {
            maybe_emit_party_cleanup_action(sym, a.id, modifies_mask, ctx_label, &mut arm_body)?;
        }
        arms.push((Value::Enum(a.id), arm_body));
    }
    out.extend(actor_dispatch_if(IrExpr::Local(local_idx as u16), arms));
    Ok(true)
}

/// Lowers `kill(actor_expr)` in an action body.
pub(super) fn lower_kill_actor_action(
    sym: &SymTab,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<(), CompileError> {
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `kill(...)` requires at least one `actor` declaration"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `kill(...)` argument must have type `Actor`, got {aty:?}"
        )));
    }
    if let IrExpr::Const(Value::Enum(aid)) = actor_ir {
        let a = &sym.actors[aid as usize];
        if !modifies_mask.contains(a.status_var_id as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: `kill({})` mutates '{}.status' without listing '{}' in `modifies` (Hard-Core Invariant I3)",
                a.name, a.name, a.name
            )));
        }
        out.push(IrActionStmt::Assign {
            var_id: a.status_var_id,
            op: AssignOp::Assign,
            expr: IrExpr::Const(Value::Enum(ACTOR_STATUS_DEAD)),
        });
        if a.companion
            && let Some(pvid) = sym.party_var_id
        {
            if !modifies_mask.contains(pvid as u32) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: `kill({})` removes '{}' from `party`; list '{}' or `party` in `modifies` (Hard-Core Invariant I3)",
                    a.name, a.name, a.name
                )));
            }
            out.push(party_remove_action_stmt(pvid, IrExpr::Const(Value::Enum(aid))));
        }
        return Ok(());
    }
    // Dynamic actor kill: dispatch over all actors via `IrActionStmt::Match`
    let mut arms = Vec::with_capacity(sym.actors.len());
    for a in &sym.actors {
        if !modifies_mask.contains(a.status_var_id as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: dynamic `kill(...)` may mutate '{}.status'; list `Actor` in `modifies` (Hard-Core Invariant I3)",
                a.name
            )));
        }
        let mut arm_body = vec![IrActionStmt::Assign {
            var_id: a.status_var_id,
            op: AssignOp::Assign,
            expr: IrExpr::Const(Value::Enum(ACTOR_STATUS_DEAD)),
        }];
        if a.companion
            && let Some(pvid) = sym.party_var_id
        {
            if !modifies_mask.contains(pvid as u32) {
                return Err(CompileError::Check(format!(
                    "{ctx_label}: dynamic `kill(...)` may update `party`; list `Actor` or `party` in `modifies` (Hard-Core Invariant I3)"
                )));
            }
            arm_body.push(party_remove_action_stmt(pvid, IrExpr::Const(Value::Enum(a.id))));
        }
        arms.push((Value::Enum(a.id), arm_body));
    }
    out.extend(actor_dispatch_if(actor_ir, arms));
    Ok(())
}

/// Lowers `move_actor(actor_expr, region_expr)` in an action body.
pub(super) fn lower_move_actor_action(
    sym: &SymTab,
    actor_expr: &Expr,
    target_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<(), CompileError> {
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `move_actor(...)` requires at least one `actor` declaration"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `move_actor` first argument must have type `Actor`, got {aty:?}"
        )));
    }
    let (target_ir, tty) = lower_expr(sym, target_expr, ctx)?;
    if tty != IrType::Region {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `move_actor` second argument must have type `Region`, got {tty:?}"
        )));
    }
    if let IrExpr::Const(Value::Enum(aid)) = actor_ir {
        let a = &sym.actors[aid as usize];
        let lv = a.loc_var_id.ok_or_else(|| {
            CompileError::Check(format!(
                "{ctx_label}: cannot `move_actor({}, ...)` because actor '{}' is declared `stationary: true` or has no regions",
                a.name, a.name
            ))
        })?;
        if !modifies_mask.contains(lv as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: `move_actor({}, ...)` mutates '{}.loc' without listing '{}' in `modifies` (Hard-Core Invariant I3)",
                a.name, a.name, a.name
            )));
        }
        out.push(IrActionStmt::Assign {
            var_id: lv,
            op: AssignOp::Assign,
            expr: target_ir,
        });
        return Ok(());
    }
    let mut arms = Vec::with_capacity(sym.actors.len());
    for a in &sym.actors {
        let lv = a.loc_var_id.ok_or_else(|| {
            CompileError::Check(format!(
                "{ctx_label}: dynamic `move_actor(...)` cannot move stationary actor '{}'",
                a.name
            ))
        })?;
        if !modifies_mask.contains(lv as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: dynamic `move_actor(...)` may mutate '{}.loc'; list `Actor` in `modifies` (Hard-Core Invariant I3)",
                a.name
            )));
        }
        arms.push((
            Value::Enum(a.id),
            vec![IrActionStmt::Assign {
                var_id: lv,
                op: AssignOp::Assign,
                expr: target_ir.clone(),
            }],
        ));
    }
    out.extend(actor_dispatch_if(actor_ir, arms));
    Ok(())
}

/// Lowers `recruit(actor_expr)` in an action body (enforcing I-Actor2: only alive companions enter `party`).
pub(super) fn lower_recruit_actor_action(
    sym: &SymTab,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<(), CompileError> {
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `recruit(...)` requires at least one `actor` declaration"
        ))
    })?;
    let pvid = sym.party_var_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `recruit(...)` requires at least one actor declared `companion: true`"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `recruit(...)` argument must have type `Actor`, got {aty:?}"
        )));
    }
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `recruit(...)` mutates `party`; list `party` or the companion actor in `modifies` (Hard-Core Invariant I3)"
        )));
    }
    if let IrExpr::Const(Value::Enum(aid)) = &actor_ir {
        let a = &sym.actors[*aid as usize];
        if !a.companion {
            return Err(CompileError::Check(format!(
                "{ctx_label}: cannot `recruit({})` because '{}' is not declared `companion: true`",
                a.name, a.name
            )));
        }
        let cond = actor_status_eq(sym, actor_ir.clone(), ACTOR_STATUS_ALIVE)?;
        out.push(IrActionStmt::If {
            cond,
            then_body: vec![party_add_action_stmt(pvid, actor_ir)],
            else_body: Vec::new(),
        });
        return Ok(());
    }
    let alive = actor_status_eq(sym, actor_ir.clone(), ACTOR_STATUS_ALIVE)?;
    let is_comp = IrExpr::Binary(
        BinaryOp::In,
        Box::new(actor_ir.clone()),
        Box::new(IrExpr::Const(Value::Set(companion_mask(sym)))),
    );
    out.push(IrActionStmt::If {
        cond: IrExpr::Binary(BinaryOp::And, Box::new(alive), Box::new(is_comp)),
        then_body: vec![party_add_action_stmt(pvid, actor_ir)],
        else_body: Vec::new(),
    });
    Ok(())
}

/// Lowers `dismiss(actor_expr)` in an action body.
pub(super) fn lower_dismiss_actor_action(
    sym: &SymTab,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<IrActionStmt>,
) -> Result<(), CompileError> {
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `dismiss(...)` requires at least one `actor` declaration"
        ))
    })?;
    let pvid = sym.party_var_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `dismiss(...)` requires at least one actor declared `companion: true`"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `dismiss(...)` argument must have type `Actor`, got {aty:?}"
        )));
    }
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `dismiss(...)` mutates `party`; list `party` or the companion actor in `modifies` (Hard-Core Invariant I3)"
        )));
    }
    out.push(party_remove_action_stmt(pvid, actor_ir));
    Ok(())
}

/// Lowers `<<kill A>>` in a Yarn dialogue node.
pub(super) fn lower_kill_actor_dialogue(
    sym: &SymTab,
    node_id: u16,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate actor state via `<<kill ...>>`"
        )));
    }
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<kill ...>>` requires at least one `actor` declaration"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<kill ...>>` argument must have type `Actor`, got {aty:?}"
        )));
    }
    let IrExpr::Const(Value::Enum(aid)) = actor_ir else {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<kill ...>>` in dialogue expects a named actor"
        )));
    };
    let a = &sym.actors[aid as usize];
    if !modifies_mask.contains(a.status_var_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<kill {}>>` mutates '{}.status' without listing '{}' in `modifies:` (Hard-Core Invariant I3)",
            a.name, a.name, a.name
        )));
    }
    out.push(DialogueInstr::Set {
        var_id: a.status_var_id,
        op: AssignOp::Assign,
        expr: IrExpr::Const(Value::Enum(ACTOR_STATUS_DEAD)),
    });
    if a.companion
        && let Some(pvid) = sym.party_var_id
    {
        if !modifies_mask.contains(pvid as u32) {
            return Err(CompileError::Check(format!(
                "{ctx_label}: `<<kill {}>>` removes '{}' from `party`; list '{}' or `party` in `modifies:` (Hard-Core Invariant I3)",
                a.name, a.name, a.name
            )));
        }
        out.push(DialogueInstr::Set {
            var_id: pvid,
            op: AssignOp::Assign,
            expr: IrExpr::Binary(
                BinaryOp::Diff,
                Box::new(IrExpr::Var(pvid)),
                Box::new(singleton_actor_set(IrExpr::Const(Value::Enum(aid)))),
            ),
        });
    }
    Ok(())
}

/// Lowers `<<move_actor A R>>` in a Yarn dialogue node.
#[allow(clippy::too_many_arguments)]
pub(super) fn lower_move_actor_dialogue(
    sym: &SymTab,
    node_id: u16,
    actor_expr: &Expr,
    target_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate actor state via `<<move_actor ...>>`"
        )));
    }
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<move_actor ...>>` requires at least one `actor` declaration"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<move_actor>>` first argument must have type `Actor`, got {aty:?}"
        )));
    }
    let (target_ir, tty) = lower_expr(sym, target_expr, ctx)?;
    if tty != IrType::Region {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<move_actor>>` second argument must have type `Region`, got {tty:?}"
        )));
    }
    let IrExpr::Const(Value::Enum(aid)) = actor_ir else {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<move_actor>>` in dialogue expects a named actor"
        )));
    };
    let a = &sym.actors[aid as usize];
    let lv = a.loc_var_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: cannot `<<move_actor {} ...>>` because actor '{}' is declared `stationary: true` or has no regions",
            a.name, a.name
        ))
    })?;
    if !modifies_mask.contains(lv as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<move_actor {} ...>>` mutates '{}.loc' without listing '{}' in `modifies:` (Hard-Core Invariant I3)",
            a.name, a.name, a.name
        )));
    }
    out.push(DialogueInstr::Set {
        var_id: lv,
        op: AssignOp::Assign,
        expr: target_ir,
    });
    Ok(())
}

/// Lowers `<<recruit A>>` in a Yarn dialogue node.
pub(super) fn lower_recruit_actor_dialogue(
    sym: &SymTab,
    node_id: u16,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate `party` via `<<recruit ...>>`"
        )));
    }
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<recruit ...>>` requires at least one `actor` declaration"
        ))
    })?;
    let pvid = sym.party_var_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<recruit ...>>` requires at least one actor declared `companion: true`"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<recruit ...>>` argument must have type `Actor`, got {aty:?}"
        )));
    }
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<recruit ...>>` mutates `party`; list `party` or the companion actor in `modifies:` (Hard-Core Invariant I3)"
        )));
    }
    if let IrExpr::Const(Value::Enum(aid)) = &actor_ir
        && !sym.actors[*aid as usize].companion
    {
        return Err(CompileError::Check(format!(
            "{ctx_label}: cannot `<<recruit {}>>` because '{}' is not declared `companion: true`",
            sym.actors[*aid as usize].name, sym.actors[*aid as usize].name
        )));
    }
    let alive = actor_status_eq(sym, actor_ir.clone(), ACTOR_STATUS_ALIVE)?;
    let jif_idx = out.len();
    out.push(DialogueInstr::JumpIfFalse {
        cond: alive,
        target_pc: 0,
    });
    out.push(DialogueInstr::Set {
        var_id: pvid,
        op: AssignOp::Assign,
        expr: IrExpr::Binary(
            BinaryOp::Union,
            Box::new(IrExpr::Var(pvid)),
            Box::new(singleton_actor_set(actor_ir)),
        ),
    });
    let end_pc = out.len() as u16;
    if let DialogueInstr::JumpIfFalse { target_pc, .. } = &mut out[jif_idx] {
        *target_pc = end_pc;
    }
    Ok(())
}

/// Lowers `<<dismiss A>>` in a Yarn dialogue node.
pub(super) fn lower_dismiss_actor_dialogue(
    sym: &SymTab,
    node_id: u16,
    actor_expr: &Expr,
    modifies_mask: BitSet256,
    ctx: ExprCtx<'_>,
    ctx_label: &str,
    out: &mut Vec<DialogueInstr>,
) -> Result<(), CompileError> {
    if sym.ambient_nodes.contains(node_id as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: ambient read-only dialogue node cannot mutate `party` via `<<dismiss ...>>`"
        )));
    }
    let actor_eid = sym.actor_enum_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<dismiss ...>>` requires at least one `actor` declaration"
        ))
    })?;
    let pvid = sym.party_var_id.ok_or_else(|| {
        CompileError::Check(format!(
            "{ctx_label}: `<<dismiss ...>>` requires at least one actor declared `companion: true`"
        ))
    })?;
    let (actor_ir, aty) = lower_expr(sym, actor_expr, ctx)?;
    if aty != IrType::Enum(actor_eid) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<dismiss ...>>` argument must have type `Actor`, got {aty:?}"
        )));
    }
    if !modifies_mask.contains(pvid as u32) {
        return Err(CompileError::Check(format!(
            "{ctx_label}: `<<dismiss ...>>` mutates `party`; list `party` or the companion actor in `modifies:` (Hard-Core Invariant I3)"
        )));
    }
    out.push(DialogueInstr::Set {
        var_id: pvid,
        op: AssignOp::Assign,
        expr: IrExpr::Binary(
            BinaryOp::Diff,
            Box::new(IrExpr::Var(pvid)),
            Box::new(singleton_actor_set(actor_ir)),
        ),
    });
    Ok(())
}
