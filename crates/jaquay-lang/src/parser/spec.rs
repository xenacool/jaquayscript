//! Top-level specification declaration, type, action, CTL, and LTL parsers.

use super::expr::parse_expr;
use super::lexer::{ParseError, TokKind, TokStream};
use crate::ast::*;

use super::spec_sub::*;

pub(super) fn parse_spec_declarations(
    ts: &mut TokStream,
    program: &mut Program,
) -> Result<(), ParseError> {
    while !ts.at_eof() {
        if ts.eat_kw("include") {
            let line = ts.line();
            let path = match ts.peek().kind.clone() {
                TokKind::Str(s) => {
                    ts.bump();
                    s
                }
                other => {
                    return Err(ParseError::Syntax {
                        line,
                        message: format!(
                            "expected relative path string literal after `include`, found {other:?}"
                        ),
                    });
                }
            };
            ts.expect(&TokKind::Semi)?;
            program.includes.push(IncludeDecl { path, line });
        } else if ts.eat_kw("const") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Eq)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.consts.push(ConstDecl { name, expr });
        } else if ts.eat_kw("tag") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Eq)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.tags.push(TagDecl {
                name,
                expr,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("pure") {
            ts.expect_kw("def")?;
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LParen)?;
            let mut params = Vec::new();
            while !ts.eat(&TokKind::RParen) {
                let pname = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                let pty = parse_type(ts)?;
                params.push(ParamDecl {
                    name: pname,
                    ty: pty,
                });
                if !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RParen)?;
                    break;
                }
            }
            ts.expect(&TokKind::Arrow)?;
            let ret_ty = parse_type(ts)?;
            let body = if ts.eat(&TokKind::Eq) {
                let e = parse_expr(ts)?;
                ts.expect(&TokKind::Semi)?;
                e
            } else {
                ts.expect(&TokKind::LBrace)?;
                let e = parse_expr(ts)?;
                ts.expect(&TokKind::RBrace)?;
                ts.eat(&TokKind::Semi);
                e
            };
            program.pure_defs.push(PureDefDecl {
                name,
                params,
                ret_ty,
                body,
            });
        } else if ts.eat_kw("zone") {
            let line = ts.line();
            if program.zone_contract.is_some() {
                return Err(ParseError::Syntax {
                    line,
                    message: "duplicate `zone` contract block in file".into(),
                });
            }
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut imports = Vec::new();
            let mut exports = Vec::new();
            let mut assumes_on_entry = None;
            let mut exit_when = None;
            let mut guarantees_on_exit = None;
            let mut transitions_to = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                if ts.eat_kw("imports") {
                    ts.expect(&TokKind::LBrace)?;
                    while !ts.eat(&TokKind::RBrace) {
                        imports.push(ts.expect_ident()?);
                        ts.eat(&TokKind::Comma);
                    }
                    ts.eat(&TokKind::Semi);
                } else if ts.eat_kw("exports") {
                    ts.expect(&TokKind::LBrace)?;
                    while !ts.eat(&TokKind::RBrace) {
                        exports.push(ts.expect_ident()?);
                        ts.eat(&TokKind::Comma);
                    }
                    ts.eat(&TokKind::Semi);
                } else if ts.eat_kw("assumes_on_entry") {
                    ts.expect(&TokKind::Colon)?;
                    assumes_on_entry = Some(parse_expr(ts)?);
                    ts.expect(&TokKind::Semi)?;
                } else if ts.eat_kw("exit_when") {
                    ts.expect(&TokKind::Colon)?;
                    exit_when = Some(parse_expr(ts)?);
                    ts.expect(&TokKind::Semi)?;
                } else if ts.eat_kw("guarantees_on_exit") {
                    ts.expect(&TokKind::Colon)?;
                    guarantees_on_exit = Some(parse_expr(ts)?);
                    ts.expect(&TokKind::Semi)?;
                } else if ts.eat_kw("transitions_to") {
                    ts.expect(&TokKind::Colon)?;
                    loop {
                        transitions_to.push(ts.expect_ident()?);
                        if !ts.eat(&TokKind::Comma) {
                            break;
                        }
                    }
                    ts.expect(&TokKind::Semi)?;
                } else {
                    return Err(ParseError::Syntax {
                        line: ts.line(),
                        message: format!(
                            "unexpected token {:?} inside `zone {name}` block",
                            ts.peek().kind
                        ),
                    });
                }
            }
            ts.eat(&TokKind::Semi);
            program.zone_contract = Some(ZoneContractDecl {
                name,
                imports,
                exports,
                assumes_on_entry,
                exit_when,
                guarantees_on_exit,
                transitions_to,
            });
        } else if ts.eat_kw("symmetric") {
            ts.expect_kw("enum")?;
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut variants = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                variants.push(ts.expect_ident()?);
                ts.eat(&TokKind::Comma);
            }
            ts.eat(&TokKind::Semi);
            program.enums.push(EnumDecl {
                name,
                variants,
                symmetric: true,
            });
        } else if ts.eat_kw("phase") {
            let line = ts.line();
            let mut monotonic = !ts.eat_kw("non_monotonic");
            let var_name = ts.expect_ident()?;
            let mut variants = Vec::new();
            let mut thresholds = Vec::new();
            if ts.eat(&TokKind::LBrace) {
                while !ts.eat(&TokKind::RBrace) {
                    variants.push(ts.expect_ident()?);
                    ts.eat(&TokKind::Comma);
                }
            } else if ts.eat_kw("thresholds") {
                ts.expect(&TokKind::LParen)?;
                while !ts.eat(&TokKind::RParen) {
                    thresholds.push(parse_expr(ts)?);
                    if !ts.eat(&TokKind::Comma) {
                        ts.expect(&TokKind::RParen)?;
                        break;
                    }
                }
            }
            if ts.eat_kw("non_monotonic") {
                monotonic = false;
            }
            ts.eat(&TokKind::Semi);
            program.phases.push(PhaseDecl {
                var_name,
                variants,
                thresholds,
                monotonic,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("clock") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut min_day: Option<Expr> = None;
            let mut max_day: Option<Expr> = None;
            let mut slots_per_day: Option<Expr> = None;
            let mut init_day: Option<Expr> = None;
            let mut init_slot: Option<Expr> = None;
            let mut fatigue_limit: Option<Expr> = None;
            while !ts.eat(&TokKind::RBrace) {
                let field_line = ts.line();
                let field = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                match field.as_str() {
                    "days" => {
                        if min_day.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `days` field in clock '{name}'"),
                            });
                        }
                        min_day = Some(parse_expr(ts)?);
                        ts.expect(&TokKind::DotDot)?;
                        max_day = Some(parse_expr(ts)?);
                    }
                    "slots_per_day" => {
                        if slots_per_day.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `slots_per_day` field in clock '{name}'"),
                            });
                        }
                        slots_per_day = Some(parse_expr(ts)?);
                    }
                    "init_day" => {
                        if init_day.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `init_day` field in clock '{name}'"),
                            });
                        }
                        init_day = Some(parse_expr(ts)?);
                    }
                    "init_slot" => {
                        if init_slot.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `init_slot` field in clock '{name}'"),
                            });
                        }
                        init_slot = Some(parse_expr(ts)?);
                    }
                    "fatigue_limit" => {
                        if fatigue_limit.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `fatigue_limit` field in clock '{name}'"),
                            });
                        }
                        fatigue_limit = Some(parse_expr(ts)?);
                    }
                    other => {
                        return Err(ParseError::Syntax {
                            line: field_line,
                            message: format!(
                                "unknown field '{other}' in clock '{name}' (expected days, slots_per_day, init_day, init_slot, or fatigue_limit)"
                            ),
                        });
                    }
                }
                if !ts.eat(&TokKind::Semi) {
                    ts.eat(&TokKind::Comma);
                }
            }
            ts.eat(&TokKind::Semi);
            let min_day = min_day.ok_or_else(|| ParseError::Syntax {
                line,
                message: format!("clock '{name}' requires `days: <lo>..<hi>;`"),
            })?;
            let max_day = max_day.unwrap();
            let slots_per_day = slots_per_day.ok_or_else(|| ParseError::Syntax {
                line,
                message: format!("clock '{name}' requires `slots_per_day: <K>;`"),
            })?;
            program.clocks.push(ClockDecl {
                name,
                min_day,
                max_day,
                slots_per_day,
                init_day,
                init_slot,
                fatigue_limit,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("build") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut assignments = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                let var = ts.expect_ident()?;
                let target = if ts.eat(&TokKind::LBracket) {
                    let key = parse_expr(ts)?;
                    ts.expect(&TokKind::RBracket)?;
                    BuildAssignTarget::Index { var, key }
                } else if ts.eat(&TokKind::Dot) {
                    let field = ts.expect_ident()?;
                    BuildAssignTarget::Field { var, field }
                } else {
                    BuildAssignTarget::Var(var)
                };
                ts.expect(&TokKind::Eq)?;
                let value = parse_expr(ts)?;
                assignments.push(BuildAssignDecl { target, value });
                if !ts.eat(&TokKind::Comma) {
                    ts.eat(&TokKind::Semi);
                }
            }
            ts.eat(&TokKind::Semi);
            program.builds.push(BuildDecl {
                name,
                assignments,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("chain") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let mut stages = vec![parse_expr(ts)?];
            while ts.eat(&TokKind::Arrow) {
                stages.push(parse_expr(ts)?);
            }
            if stages.len() < 2 {
                return Err(ParseError::Syntax {
                    line,
                    message: format!(
                        "`chain {name}` requires at least two ordered stages separated by `->`"
                    ),
                });
            }
            ts.expect(&TokKind::Semi)?;
            program.chains.push(ChainDecl {
                name,
                stages,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("actor") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut home = None;
            let mut status = None;
            let mut disposition_ty = None;
            let mut disposition_init = None;
            let mut companion = false;
            let mut in_party = false;
            let mut killable = true;
            let mut stationary = false;
            while !ts.eat(&TokKind::RBrace) {
                let field_line = ts.line();
                let key = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                match key.as_str() {
                    "home" => {
                        if home.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `home` field in actor '{name}'"),
                            });
                        }
                        home = Some(ts.expect_ident()?);
                    }
                    "status" => {
                        if status.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `status` field in actor '{name}'"),
                            });
                        }
                        status = Some(parse_expr(ts)?);
                    }
                    "disposition" => {
                        if disposition_ty.is_some() {
                            return Err(ParseError::Syntax {
                                line: field_line,
                                message: format!("duplicate `disposition` field in actor '{name}'"),
                            });
                        }
                        let ty = parse_type(ts)?;
                        ts.expect(&TokKind::Eq)?;
                        let init = parse_expr(ts)?;
                        disposition_ty = Some(ty);
                        disposition_init = Some(init);
                    }
                    "companion" => {
                        companion = parse_bool_lit(ts, field_line, "companion")?;
                    }
                    "in_party" => {
                        in_party = parse_bool_lit(ts, field_line, "in_party")?;
                    }
                    "killable" => {
                        killable = parse_bool_lit(ts, field_line, "killable")?;
                    }
                    "stationary" => {
                        stationary = parse_bool_lit(ts, field_line, "stationary")?;
                    }
                    other => {
                        return Err(ParseError::Syntax {
                            line: field_line,
                            message: format!(
                                "unknown field '{other}' in actor '{name}' (expected home, status, disposition, companion, in_party, killable, or stationary)"
                            ),
                        });
                    }
                }
                if !ts.eat(&TokKind::Semi) && !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RBrace)?;
                    break;
                }
            }
            ts.eat(&TokKind::Semi);
            program.actors.push(ActorDecl {
                name,
                home,
                status,
                disposition_ty,
                disposition_init,
                companion: companion || in_party,
                in_party,
                killable,
                stationary,
                line,
                source_file: None,
            });
        } else if ts.eat_kw("record") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut fields = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                let fname = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                let fty = parse_type(ts)?;
                fields.push(RecordFieldDecl {
                    name: fname,
                    ty: fty,
                });
                if !ts.eat(&TokKind::Comma) && !ts.eat(&TokKind::Semi) {
                    ts.expect(&TokKind::RBrace)?;
                    break;
                }
            }
            ts.eat(&TokKind::Semi);
            program.records.push(RecordDecl { name, fields });
        } else if ts.eat_kw("enum") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut variants = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                variants.push(ts.expect_ident()?);
                ts.eat(&TokKind::Comma);
            }
            ts.eat(&TokKind::Semi);
            program.enums.push(EnumDecl {
                name,
                variants,
                symmetric: false,
            });
        } else if ts.eat_kw("region") {
            loop {
                program.regions.push(ts.expect_ident()?);
                if !ts.eat(&TokKind::Comma) {
                    break;
                }
            }
            ts.expect(&TokKind::Semi)?;
        } else if ts.eat_kw("state") {
            ts.expect(&TokKind::LBrace)?;
            while !ts.eat(&TokKind::RBrace) {
                let name = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                let ty = parse_type(ts)?;
                ts.expect(&TokKind::Eq)?;
                let (init, init_choices) = if ts.eat_kw("one_of") {
                    let line = ts.line();
                    ts.expect(&TokKind::LBrace)?;
                    let mut choices = Vec::new();
                    while !ts.eat(&TokKind::RBrace) {
                        choices.push(parse_expr(ts)?);
                        if !ts.eat(&TokKind::Comma) {
                            ts.expect(&TokKind::RBrace)?;
                            break;
                        }
                    }
                    if choices.is_empty() {
                        return Err(ParseError::Syntax {
                            line,
                            message: "`one_of { ... }` requires at least one initial value".into(),
                        });
                    }
                    let first = choices[0].clone();
                    (first, choices)
                } else {
                    (parse_expr(ts)?, Vec::new())
                };
                ts.expect(&TokKind::Semi)?;
                program.states.push(StateVarDecl {
                    name,
                    ty,
                    init,
                    init_choices,
                });
            }
        } else if ts.eat_kw("navmap") {
            ts.expect(&TokKind::LBrace)?;
            while !ts.eat(&TokKind::RBrace) {
                ts.expect_kw("edge")?;
                let from = ts.expect_ident()?;
                let bidirectional = if ts.eat(&TokKind::BiArrow) {
                    true
                } else if ts.eat(&TokKind::Arrow) {
                    false
                } else {
                    return Err(ParseError::Syntax {
                        line: ts.line(),
                        message: "expected '->' or '<->' in navmap edge".into(),
                    });
                };
                let to = ts.expect_ident()?;
                let guard = if ts.eat_kw("when") {
                    parse_expr(ts)?
                } else {
                    Expr::Bool(true)
                };
                ts.expect(&TokKind::Semi)?;
                program.nav_edges.push(NavEdgeDecl {
                    from,
                    to,
                    bidirectional,
                    guard,
                });
            }
        } else if ts.is_kw("host") || ts.is_kw("action") {
            program.actions.push(parse_action(ts)?);
        } else if ts.eat_kw("invariant") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::Invariant { name, expr });
        } else if ts.eat_kw("transition_invariant") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::TransitionInvariant { name, expr });
        } else if ts.eat_kw("deadlock_free") {
            let name = ts.expect_ident()?;
            let unless = if ts.eat_kw("unless") {
                Some(parse_expr(ts)?)
            } else {
                None
            };
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::DeadlockFree { name, unless });
        } else if ts.eat_kw("reachable") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            // Accept optional `EF` prefix for readability (`reachable X: EF p;` or `reachable X: p;`)
            ts.eat_kw("EF");
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::Reachable { name, expr });
        } else if ts.eat_kw("no_softlock") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let formula = parse_ctl(ts)?;
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::NoSoftlock { name, formula });
        } else if ts.eat_kw("ctl") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let formula = parse_ctl(ts)?;
            ts.expect(&TokKind::Semi)?;
            program
                .properties
                .push(PropertyDecl::Ctl { name, formula });
        } else if ts.eat_kw("temporal") {
            program.properties.push(parse_temporal(ts)?);
        } else if ts.eat_kw("meaningful_choice") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let branch_a = parse_expr(ts)?;
            ts.expect_kw("vs")?;
            let branch_b = parse_expr(ts)?;
            ts.expect_kw("at")?;
            let convergence = parse_expr(ts)?;
            let strict = if ts.eat_kw("strictly_differ_on") {
                true
            } else {
                ts.expect_kw("differ_on")?;
                false
            };
            let observables = parse_observable_tuple(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::MeaningfulChoice {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                strict,
            });
        } else if ts.eat_kw("reaction_coverage") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            ts.expect_kw("at")?;
            let convergence = parse_expr(ts)?;
            ts.expect_kw("over")?;
            let observables = parse_observable_tuple(ts)?;
            ts.expect_kw("min_distinct")?;
            let line = ts.line();
            let raw_min = ts.expect_int()?;
            if raw_min < 1 {
                return Err(ParseError::Syntax {
                    line,
                    message: "`reaction_coverage` `min_distinct` must be >= 1".into(),
                });
            }
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::ReactionCoverage {
                name,
                convergence,
                observables,
                min_distinct: raw_min as usize,
            });
        } else if ts.eat_kw("prob_min") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let (target, op, num, den) = parse_prob_property_body(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::ProbMin {
                name,
                target,
                op,
                num,
                den,
            });
        } else if ts.eat_kw("prob_max") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let (target, op, num, den) = parse_prob_property_body(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::ProbMax {
                name,
                target,
                op,
                num,
                den,
            });
        } else if ts.eat_kw("choice_impact") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let branch_a = parse_expr(ts)?;
            ts.expect_kw("vs")?;
            let branch_b = parse_expr(ts)?;
            ts.expect_kw("at")?;
            let convergence = parse_expr(ts)?;
            ts.expect_kw("over")?;
            let observables = parse_observable_tuple(ts)?;
            ts.expect_kw("min_tv")?;
            let (min_tv_num, min_tv_den) = parse_rational_prob(ts)?;
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::ChoiceImpact {
                name,
                branch_a,
                branch_b,
                convergence,
                observables,
                min_tv_num,
                min_tv_den,
            });
        } else if ts.eat_kw("failsafe_completable") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let mut goal: Option<Expr> = None;
            let mut unless: Option<Expr> = None;
            let mut actors: Vec<String> = Vec::new();
            let mut adversary_statuses: Vec<String> = Vec::new();
            let mut strike = FailsafeStrikeMode::Anywhere;
            let mut max_kills = FailsafeKillBudget::Bounded(1);
            while !ts.eat(&TokKind::Semi) {
                if ts.eat_kw("goal") {
                    if goal.is_some() {
                        return Err(ParseError::Syntax {
                            line: ts.line(),
                            message: format!("duplicate `goal` clause in failsafe_completable '{name}'"),
                        });
                    }
                    goal = Some(parse_expr(ts)?);
                } else if ts.eat_kw("unless") {
                    if unless.is_some() {
                        return Err(ParseError::Syntax {
                            line: ts.line(),
                            message: format!("duplicate `unless` clause in failsafe_completable '{name}'"),
                        });
                    }
                    unless = Some(parse_expr(ts)?);
                } else if ts.eat_kw("actors") {
                    ts.expect(&TokKind::LParen)?;
                    while !ts.eat(&TokKind::RParen) {
                        actors.push(ts.expect_ident()?);
                        if !ts.eat(&TokKind::Comma) {
                            ts.expect(&TokKind::RParen)?;
                            break;
                        }
                    }
                } else if ts.eat_kw("adversary") {
                    ts.expect(&TokKind::LParen)?;
                    while !ts.eat(&TokKind::RParen) {
                        adversary_statuses.push(ts.expect_ident()?);
                        if !ts.eat(&TokKind::Comma) {
                            ts.expect(&TokKind::RParen)?;
                            break;
                        }
                    }
                } else if ts.eat_kw("strike") {
                    let paren = ts.eat(&TokKind::LParen);
                    let mode_line = ts.line();
                    let mode_kw = ts.expect_ident()?;
                    strike = match mode_kw.as_str() {
                        "anywhere" => FailsafeStrikeMode::Anywhere,
                        "when_present" => FailsafeStrikeMode::WhenPresent,
                        other => {
                            return Err(ParseError::Syntax {
                                line: mode_line,
                                message: format!(
                                    "failsafe_completable '{name}': unknown strike mode '{other}' (expected `anywhere` or `when_present`)"
                                ),
                            });
                        }
                    };
                    if paren {
                        ts.expect(&TokKind::RParen)?;
                    }
                } else if ts.eat_kw("max_kills") {
                    let paren = ts.eat(&TokKind::LParen);
                    let mk_line = ts.line();
                    if ts.eat_kw("all") {
                        max_kills = FailsafeKillBudget::All;
                    } else {
                        let k = ts.expect_int()?;
                        if k < 1 || k > u16::MAX as i64 {
                            return Err(ParseError::Syntax {
                                line: mk_line,
                                message: format!(
                                    "failsafe_completable '{name}': `max_kills` must be >= 1 or `all`, got {k}"
                                ),
                            });
                        }
                        max_kills = FailsafeKillBudget::Bounded(k as u16);
                    }
                    if paren {
                        ts.expect(&TokKind::RParen)?;
                    }
                } else {
                    return Err(ParseError::Syntax {
                        line: ts.line(),
                        message: format!(
                            "unexpected token {:?} in failsafe_completable '{name}' (expected `goal`, `unless`, `actors`, `adversary`, `strike`, `max_kills`, or `;`)",
                            ts.peek().kind
                        ),
                    });
                }
            }
            let goal = goal.ok_or_else(|| ParseError::Syntax {
                line,
                message: format!("failsafe_completable '{name}' requires a `goal (<expr>)` clause"),
            })?;
            program.properties.push(PropertyDecl::FailsafeCompletable {
                name,
                goal,
                unless,
                actors,
                adversary_statuses,
                strike,
                max_kills,
            });
        } else if ts.eat_kw("missable_after") {
            let after = if ts.eat(&TokKind::LParen) {
                let e = parse_expr(ts)?;
                ts.expect(&TokKind::RParen)?;
                e
            } else {
                parse_expr(ts)?
            };
            let strict_closure = ts.eat_kw("strict");
            let name = ts.expect_ident()?;
            let (target_node, target_expr) = if ts.eat(&TokKind::Colon) {
                (None, Some(parse_expr(ts)?))
            } else {
                (Some(name.clone()), None)
            };
            let unless = if ts.eat_kw("unless") {
                if ts.eat(&TokKind::LParen) {
                    let e = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Some(e)
                } else {
                    Some(parse_expr(ts)?)
                }
            } else {
                None
            };
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::MissableAfter {
                name,
                after,
                target_node,
                target_expr,
                unless,
                strict_closure,
            });
        } else if ts.eat_kw("rest_safe") {
            let line = ts.line();
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let _ = ts.eat_kw("clock");
            let clock = ts.expect_ident()?;
            let mut unless = None;
            let mut recover = None;
            while !ts.eat(&TokKind::Semi) {
                if ts.eat_kw("unless") {
                    let e = if ts.eat(&TokKind::LParen) {
                        let inner = parse_expr(ts)?;
                        ts.expect(&TokKind::RParen)?;
                        inner
                    } else {
                        parse_expr(ts)?
                    };
                    unless = Some(e);
                } else if ts.eat_kw("recover") {
                    let e = if ts.eat(&TokKind::LParen) {
                        let inner = parse_expr(ts)?;
                        ts.expect(&TokKind::RParen)?;
                        inner
                    } else {
                        parse_expr(ts)?
                    };
                    recover = Some(e);
                } else {
                    return Err(ParseError::Syntax {
                        line: ts.line(),
                        message: format!(
                            "unexpected token {:?} in rest_safe '{name}' (expected `unless`, `recover`, or `;`)",
                            ts.peek().kind
                        ),
                    });
                }
            }
            let _ = line;
            program.properties.push(PropertyDecl::RestSafe {
                name,
                clock,
                unless,
                recover,
            });
        } else if ts.eat_kw("deadline_feasible") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::Colon)?;
            let _ = ts.eat_kw("target");
            let target = if ts.eat(&TokKind::LParen) {
                let e = parse_expr(ts)?;
                ts.expect(&TokKind::RParen)?;
                e
            } else {
                parse_expr(ts)?
            };
            ts.expect_kw("before")?;
            let clock = ts.expect_ident()?;
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::DeadlineFeasible {
                name,
                target,
                clock,
            });
        } else if ts.eat_kw("co_reachable") {
            let name = if matches!(ts.peek().kind, TokKind::LParen) {
                format!("co_reachable_{}", program.properties.len() + 1)
            } else {
                let n = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                n
            };
            let paren = ts.eat(&TokKind::LParen);
            let expr_a = parse_expr(ts)?;
            ts.expect(&TokKind::Comma)?;
            let expr_b = parse_expr(ts)?;
            if paren {
                ts.expect(&TokKind::RParen)?;
            }
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::CoReachable {
                name,
                expr_a,
                expr_b,
            });
        } else if ts.eat_kw("mutually_exclusive") {
            let name = if matches!(ts.peek().kind, TokKind::LParen) {
                format!("mutually_exclusive_{}", program.properties.len() + 1)
            } else {
                let n = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                n
            };
            let paren = ts.eat(&TokKind::LParen);
            let expr_a = parse_expr(ts)?;
            ts.expect(&TokKind::Comma)?;
            let expr_b = parse_expr(ts)?;
            if paren {
                ts.expect(&TokKind::RParen)?;
            }
            ts.expect(&TokKind::Semi)?;
            program.properties.push(PropertyDecl::MutuallyExclusive {
                name,
                expr_a,
                expr_b,
            });
        } else if ts.eat_kw("slice") {
            let name = ts.expect_ident()?;
            ts.expect(&TokKind::LBrace)?;
            let mut abstract_vars = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                if ts.eat_kw("abstract") {
                    loop {
                        abstract_vars.push(ts.expect_ident()?);
                        if !ts.eat(&TokKind::Comma) {
                            break;
                        }
                        if matches!(ts.peek().kind, TokKind::Semi | TokKind::RBrace) {
                            break;
                        }
                    }
                    ts.expect(&TokKind::Semi)?;
                } else {
                    return Err(ParseError::Syntax {
                        line: ts.line(),
                        message: format!(
                            "unexpected token {:?} inside `slice {name}` block (expected `abstract`)",
                            ts.peek().kind
                        ),
                    });
                }
            }
            ts.eat(&TokKind::Semi);
            program.slices.push(SliceDecl {
                name,
                abstract_vars,
            });
        } else {
            return Err(ParseError::Syntax {
                line: ts.line(),
                message: format!("unexpected top-level token {:?}", ts.peek().kind),
            });
        }
    }

    Ok(())
}
