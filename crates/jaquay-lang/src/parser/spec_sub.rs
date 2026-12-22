//! Sub-parsers for types, actions, statements, CTL/LTL properties, and action selectors.

use super::expr::*;
use super::lexer::*;
use crate::ast::*;
use crate::ParseError;


pub(super) fn parse_observable_tuple(ts: &mut TokStream) -> Result<Vec<Expr>, ParseError> {
    let line = ts.line();
    let mut out = Vec::new();
    if ts.eat(&TokKind::LParen) {
        while !ts.eat(&TokKind::RParen) {
            out.push(parse_expr(ts)?);
            if !ts.eat(&TokKind::Comma) {
                ts.expect(&TokKind::RParen)?;
                break;
            }
        }
    } else {
        out.push(parse_expr(ts)?);
    }
    if out.is_empty() {
        return Err(ParseError::Syntax {
            line,
            message: "expected at least one observable expression".into(),
        });
    }
    Ok(out)
}

pub(super) fn parse_type(ts: &mut TokStream) -> Result<TypeExpr, ParseError> {
    if ts.eat_kw("bool") {
        Ok(TypeExpr::Bool)
    } else if ts.eat_kw("region") {
        Ok(TypeExpr::Region)
    } else if ts.eat_kw("int") {
        if ts.eat(&TokKind::LBracket) {
            let lo_expr = parse_expr(ts)?;
            ts.expect(&TokKind::DotDot)?;
            let hi_expr = parse_expr(ts)?;
            ts.expect(&TokKind::RBracket)?;
            match (as_lit_int(&lo_expr), as_lit_int(&hi_expr)) {
                (Some(lo), Some(hi)) => Ok(TypeExpr::IntRange { lo, hi }),
                _ => Ok(TypeExpr::IntRangeExpr {
                    lo: Box::new(lo_expr),
                    hi: Box::new(hi_expr),
                }),
            }
        } else {
            Ok(TypeExpr::Int)
        }
    } else if ts.eat_kw("set") {
        ts.expect(&TokKind::Lt)?;
        let elem = ts.expect_ident()?;
        ts.expect_close_angle()?;
        Ok(TypeExpr::Set(elem))
    } else if ts.eat_kw("map") {
        ts.expect(&TokKind::Lt)?;
        let key = ts.expect_ident()?;
        ts.expect(&TokKind::Comma)?;
        let value = parse_type(ts)?;
        ts.expect_close_angle()?;
        Ok(TypeExpr::Map {
            key,
            value: Box::new(value),
        })
    } else if ts.eat_kw("list") {
        ts.expect(&TokKind::Lt)?;
        let elem = parse_type(ts)?;
        ts.expect(&TokKind::Comma)?;
        let max_len = parse_add(ts)?;
        ts.expect_close_angle()?;
        Ok(TypeExpr::List {
            elem: Box::new(elem),
            max_len: Box::new(max_len),
        })
    } else {
        let name = ts.expect_ident()?;
        Ok(TypeExpr::Enum(name))
    }
}

pub(super) fn parse_action(ts: &mut TokStream) -> Result<ActionDecl, ParseError> {
    let is_host = ts.eat_kw("host");
    ts.expect_kw("action")?;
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
    let outcome_enum = if ts.eat(&TokKind::Arrow) {
        Some(ts.expect_ident()?)
    } else {
        None
    };
    ts.expect(&TokKind::LBrace)?;
    let mut requires = Vec::new();
    let mut ensures = None;
    let mut modifies = Vec::new();
    let mut branch_weights = Vec::new();
    let mut body = Vec::new();

    while !ts.eat(&TokKind::RBrace) {
        if ts.is_kw("requires") {
            let clause_line = ts.line();
            ts.bump();
            let clause = parse_requires_clause(ts, clause_line)?;
            ts.expect(&TokKind::Semi)?;
            requires.push(clause);
        } else if ts.eat_kw("ensures") {
            let e = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            ensures = Some(match ensures {
                Some(prev) => Expr::Binary(BinaryOp::And, Box::new(prev), Box::new(e)),
                None => e,
            });
        } else if ts.eat_kw("modifies") {
            loop {
                let mut m = ts.expect_ident()?;
                if ts.eat(&TokKind::Dot) {
                    m.push('.');
                    m.push_str(&ts.expect_ident()?);
                }
                modifies.push(m);
                if !ts.eat(&TokKind::Comma) {
                    break;
                }
            }
            ts.expect(&TokKind::Semi)?;
        } else {
            body.push(parse_action_stmt(ts, &mut branch_weights)?);
        }
    }

    Ok(ActionDecl {
        name,
        is_host,
        params,
        outcome_enum,
        requires,
        ensures,
        modifies,
        branch_weights,
        body,
    })
}

pub(super) fn parse_action_block(
    ts: &mut TokStream,
    branch_weights: &mut Vec<(String, u64)>,
) -> Result<Vec<ActionStmt>, ParseError> {
    ts.expect(&TokKind::LBrace)?;
    let mut stmts = Vec::new();
    while !ts.eat(&TokKind::RBrace) {
        stmts.push(parse_action_stmt(ts, branch_weights)?);
    }
    Ok(stmts)
}

pub(super) fn extract_rational_expr(expr: &Expr, line: usize) -> Result<(u64, u64), ParseError> {
    let (num, den) = match expr {
        Expr::Int(n) => (*n, 1),
        Expr::Binary(BinaryOp::Div, l, r) => match (as_lit_int(l), as_lit_int(r)) {
            (Some(n), Some(d)) => (n, d),
            _ => {
                return Err(ParseError::Syntax {
                    line,
                    message: "expected rational constant `p/q` as probability threshold".into(),
                });
            }
        },
        _ => {
            return Err(ParseError::Syntax {
                line,
                message: "expected rational constant `p/q` as probability threshold".into(),
            });
        }
    };
    if num < 0 || den <= 0 || num > den {
        return Err(ParseError::Syntax {
            line,
            message: format!(
                "probability threshold must be a rational in [0, 1] (`p/q` with 0 <= p <= q, q > 0), got {num}/{den}"
            ),
        });
    }
    Ok((num as u64, den as u64))
}

pub(super) fn parse_prob_property_body(
    ts: &mut TokStream,
) -> Result<(Expr, ProbBoundOp, u64, u64), ParseError> {
    let line = ts.line();
    let expr = parse_expr(ts)?;
    if ts.eat_kw("at_least") || ts.eat(&TokKind::Ge) {
        let (num, den) = parse_rational_prob(ts)?;
        return Ok((expr, ProbBoundOp::Ge, num, den));
    }
    if ts.eat_kw("at_most") || ts.eat(&TokKind::Le) {
        let (num, den) = parse_rational_prob(ts)?;
        return Ok((expr, ProbBoundOp::Le, num, den));
    }
    // If `parse_expr` greedily absorbed `target >= p/q` or `target <= p/q`, peel it cleanly.
    if let Expr::Binary(op @ (BinaryOp::Ge | BinaryOp::Le), lhs, rhs) = expr {
        let bound_op = if op == BinaryOp::Ge {
            ProbBoundOp::Ge
        } else {
            ProbBoundOp::Le
        };
        let (num, den) = extract_rational_expr(&rhs, line)?;
        return Ok((*lhs, bound_op, num, den));
    }
    Err(ParseError::Syntax {
        line: ts.line(),
        message: "expected `>= p/q`, `<= p/q`, `at_least p/q`, or `at_most p/q` in probability property".into(),
    })
}

pub(super) fn parse_rational_prob(ts: &mut TokStream) -> Result<(u64, u64), ParseError> {
    let line = ts.line();
    let num = ts.expect_int()?;
    let den = if ts.eat(&TokKind::Slash) {
        ts.expect_int()?
    } else {
        1
    };
    if num < 0 || den <= 0 || num > den {
        return Err(ParseError::Syntax {
            line,
            message: format!(
                "probability threshold must be a rational in [0, 1] (`p/q` with 0 <= p <= q, q > 0), got {num}/{den}"
            ),
        });
    }
    Ok((num as u64, den as u64))
}

pub(super) fn as_lit_int(expr: &Expr) -> Option<i64> {
    match expr {
        Expr::Int(n) => Some(*n),
        Expr::Unary(UnaryOp::Neg, inner) => match inner.as_ref() {
            Expr::Int(n) => n.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn parse_action_stmt(
    ts: &mut TokStream,
    branch_weights: &mut Vec<(String, u64)>,
) -> Result<ActionStmt, ParseError> {
    if ts.eat_kw("if") {
        let cond = parse_expr(ts)?;
        let then_body = parse_action_block(ts, branch_weights)?;
        let else_body = if ts.eat_kw("else") {
            if ts.is_kw("if") {
                vec![parse_action_stmt(ts, branch_weights)?]
            } else {
                parse_action_block(ts, branch_weights)?
            }
        } else {
            Vec::new()
        };
        Ok(ActionStmt::If {
            cond,
            then_body,
            else_body,
        })
    } else if ts.eat_kw("nondet") {
        ts.expect(&TokKind::LBrace)?;
        let mut branches = Vec::new();
        while !ts.eat(&TokKind::RBrace) {
            let label = ts.expect_ident()?;
            if ts.eat_kw("weight") {
                let line = ts.line();
                let w = ts.expect_int()?;
                if w <= 0 {
                    return Err(ParseError::Syntax {
                        line,
                        message: format!(
                            "chance branch weight must be a positive integer, got {w}"
                        ),
                    });
                }
                branch_weights.push((label.clone(), w as u64));
            }
            ts.expect(&TokKind::FatArrow)?;
            let stmts = parse_action_block(ts, branch_weights)?;
            ts.eat(&TokKind::Comma);
            branches.push((label, stmts));
        }
        Ok(ActionStmt::Nondet { branches })
    } else if ts.eat_kw("match") {
        if ts.is_kw("outcome") && ts.peek_at(1).kind == TokKind::LBrace {
            ts.bump();
            ts.expect(&TokKind::LBrace)?;
            let mut arms = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                let variant = ts.expect_ident()?;
                if ts.eat_kw("weight") {
                    let line = ts.line();
                    let w = ts.expect_int()?;
                    if w <= 0 {
                        return Err(ParseError::Syntax {
                            line,
                            message: format!(
                                "chance outcome weight must be a positive integer, got {w}"
                            ),
                        });
                    }
                    branch_weights.push((variant.clone(), w as u64));
                }
                ts.expect(&TokKind::FatArrow)?;
                let stmts = parse_action_block(ts, branch_weights)?;
                ts.eat(&TokKind::Comma);
                arms.push((variant, stmts));
            }
            Ok(ActionStmt::MatchOutcome { arms })
        } else {
            let scrutinees = parse_match_scrutinees(ts)?;
            let exhaustive_reachable = ts.eat_kw("exhaustive_reachable");
            ts.expect(&TokKind::LBrace)?;
            let arity = scrutinees.len();
            let mut arms = Vec::new();
            let mut default_body = None;
            while !ts.eat(&TokKind::RBrace) {
                let line = ts.line();
                if default_body.is_some() {
                    return Err(ParseError::Syntax {
                        line,
                        message: "match arm after catch-all `_` is unreachable".into(),
                    });
                }
                let pat = parse_match_tuple_pattern(ts, arity)?;
                ts.expect(&TokKind::FatArrow)?;
                let stmts = parse_action_block(ts, branch_weights)?;
                ts.eat(&TokKind::Comma);
                match pat {
                    None => default_body = Some(stmts),
                    Some(pats) => arms.push((pats, stmts)),
                }
            }
            Ok(ActionStmt::Match {
                scrutinees,
                exhaustive_reachable,
                arms,
                default_body,
            })
        }
    } else if ts.eat_kw("choose") {
        let var = ts.expect_ident()?;
        ts.expect_kw("in")?;
        let domain = parse_set_ops(ts)?;
        let cond = if ts.eat_kw("where") {
            Some(parse_expr(ts)?)
        } else {
            None
        };
        let body = parse_action_block(ts, branch_weights)?;
        let else_body = if ts.eat_kw("else") {
            Some(parse_action_block(ts, branch_weights)?)
        } else {
            None
        };
        Ok(ActionStmt::Choose {
            var,
            domain,
            cond,
            body,
            else_body,
        })
    } else if ts.eat_kw("sample") {
        let var = ts.expect_ident()?;
        ts.expect_kw("from")?;
        let pool = ts.expect_ident()?;
        let cond = if ts.eat_kw("where") {
            Some(parse_expr(ts)?)
        } else {
            None
        };
        let body = parse_action_block(ts, branch_weights)?;
        let else_body = if ts.eat_kw("else") {
            Some(parse_action_block(ts, branch_weights)?)
        } else {
            None
        };
        Ok(ActionStmt::Sample {
            var,
            pool,
            cond,
            body,
            else_body,
        })
    } else if ts.eat_kw("emit") {
        let (name, args) = parse_emit_call(ts)?;
        ts.expect(&TokKind::Semi)?;
        Ok(ActionStmt::Emit { name, args })
    } else if ts.eat_kw("assert") {
        let e = parse_expr(ts)?;
        ts.expect(&TokKind::Semi)?;
        Ok(ActionStmt::Assert(e))
    } else if ts.eat_kw("assume") {
        let e = parse_expr(ts)?;
        ts.expect(&TokKind::Semi)?;
        Ok(ActionStmt::Assume(e))
    } else if ts.eat_kw("do") {
        let name = ts.expect_ident()?;
        let mut args = Vec::new();
        if ts.eat(&TokKind::LParen) {
            while !ts.eat(&TokKind::RParen) {
                args.push(parse_expr(ts)?);
                if !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RParen)?;
                    break;
                }
            }
        }
        ts.expect(&TokKind::Semi)?;
        Ok(ActionStmt::DoAction { name, args })
    } else {
        let stmt_line = ts.line();
        let var = ts.expect_ident()?;
        if ts.eat(&TokKind::LParen) {
            let mut args = Vec::new();
            while !ts.eat(&TokKind::RParen) {
                args.push(parse_expr(ts)?);
                if !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RParen)?;
                    break;
                }
            }
            ts.expect(&TokKind::Semi)?;
            return match (var.as_str(), args.len()) {
                ("kill", 1) => Ok(ActionStmt::KillActor(args.into_iter().next().unwrap())),
                ("move_actor", 2) => {
                    let mut it = args.into_iter();
                    Ok(ActionStmt::MoveActor {
                        actor: it.next().unwrap(),
                        target: it.next().unwrap(),
                    })
                }
                ("recruit", 1) => Ok(ActionStmt::RecruitActor(args.into_iter().next().unwrap())),
                ("dismiss", 1) => Ok(ActionStmt::DismissActor(args.into_iter().next().unwrap())),
                ("tick" | "rest", 1 | 2) => {
                    let mut it = args.into_iter();
                    let clk_expr = it.next().unwrap();
                    let clock = match clk_expr {
                        Expr::Ident(c) => c,
                        other => {
                            return Err(ParseError::Syntax {
                                line: stmt_line,
                                message: format!(
                                    "`{var}(Clock [, delta])` expects a clock identifier as first argument, got {other:?}"
                                ),
                            });
                        }
                    };
                    let delta = it.next();
                    if var == "tick" {
                        Ok(ActionStmt::TickClock { clock, delta })
                    } else {
                        Ok(ActionStmt::RestClock { clock, delta })
                    }
                }
                ("tick" | "rest", n) => Err(ParseError::Syntax {
                    line: stmt_line,
                    message: format!("`{var}(Clock [, delta])` expects 1 or 2 arguments, got {n}"),
                }),
                ("kill" | "recruit" | "dismiss", n) => Err(ParseError::Syntax {
                    line: stmt_line,
                    message: format!("`{var}(actor)` expects 1 argument, got {n}"),
                }),
                ("move_actor", n) => Err(ParseError::Syntax {
                    line: stmt_line,
                    message: format!("`move_actor(actor, region)` expects 2 arguments, got {n}"),
                }),
                _ => Err(ParseError::Syntax {
                    line: stmt_line,
                    message: format!(
                        "unknown action statement `{var}(...)` (use `do {var}(...);` for actions, or `kill`/`move_actor`/`recruit`/`dismiss` for actors)"
                    ),
                }),
            };
        }
        if ts.eat(&TokKind::LBracket) {
            let key = parse_expr(ts)?;
            ts.expect(&TokKind::RBracket)?;
            let op = parse_assign_op(ts)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            return Ok(ActionStmt::AssignIndex { var, key, op, expr });
        }
        if ts.eat(&TokKind::Dot) {
            let field = ts.expect_ident()?;
            let op = parse_assign_op(ts)?;
            let expr = parse_expr(ts)?;
            ts.expect(&TokKind::Semi)?;
            return Ok(ActionStmt::AssignField {
                var,
                field,
                op,
                expr,
            });
        }
        let op = parse_assign_op(ts)?;
        let expr = parse_expr(ts)?;
        ts.expect(&TokKind::Semi)?;
        Ok(ActionStmt::Assign { var, op, expr })
    }
}

pub(super) fn parse_bool_lit(ts: &mut TokStream, line: usize, field: &str) -> Result<bool, ParseError> {
    if ts.eat_kw("true") {
        Ok(true)
    } else if ts.eat_kw("false") {
        Ok(false)
    } else {
        Err(ParseError::Syntax {
            line,
            message: format!("actor field `{field}` expects `true` or `false`"),
        })
    }
}

pub(super) fn parse_emit_call(ts: &mut TokStream) -> Result<(String, Vec<EmitArg>), ParseError> {
    let name = ts.expect_ident()?;
    let mut args = Vec::new();
    if ts.eat(&TokKind::LParen) {
        while !ts.eat(&TokKind::RParen) {
            if let TokKind::Str(s) = ts.peek().kind.clone() {
                ts.bump();
                args.push(EmitArg::Str(s));
            } else {
                args.push(EmitArg::Expr(parse_expr(ts)?));
            }
            if !ts.eat(&TokKind::Comma) {
                ts.expect(&TokKind::RParen)?;
                break;
            }
        }
    }
    Ok((name, args))
}

pub(super) fn parse_assign_op(ts: &mut TokStream) -> Result<AssignOp, ParseError> {
    if ts.eat(&TokKind::Eq) {
        Ok(AssignOp::Assign)
    } else if ts.eat(&TokKind::PlusEq) {
        Ok(AssignOp::AddAssign)
    } else if ts.eat(&TokKind::MinusEq) {
        Ok(AssignOp::SubAssign)
    } else if ts.eat(&TokKind::SatPlusEq) {
        Ok(AssignOp::SatAddAssign)
    } else if ts.eat(&TokKind::SatMinusEq) {
        Ok(AssignOp::SatSubAssign)
    } else {
        Err(ParseError::Syntax {
            line: ts.line(),
            message: format!("expected assignment operator, found {:?}", ts.peek().kind),
        })
    }
}

pub(super) fn parse_ctl(ts: &mut TokStream) -> Result<CtlFormula, ParseError> {
    parse_ctl_implies(ts)
}

fn parse_ctl_implies(ts: &mut TokStream) -> Result<CtlFormula, ParseError> {
    let mut lhs = parse_ctl_or(ts)?;
    while ts.eat(&TokKind::FatArrow) {
        let rhs = parse_ctl_or(ts)?;
        lhs = CtlFormula::Implies(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ctl_or(ts: &mut TokStream) -> Result<CtlFormula, ParseError> {
    let mut lhs = parse_ctl_and(ts)?;
    while ts.eat(&TokKind::OrOr) {
        let rhs = parse_ctl_and(ts)?;
        lhs = CtlFormula::Or(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ctl_and(ts: &mut TokStream) -> Result<CtlFormula, ParseError> {
    let mut lhs = parse_ctl_unary(ts)?;
    while ts.eat(&TokKind::AndAnd) {
        let rhs = parse_ctl_unary(ts)?;
        lhs = CtlFormula::And(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ctl_unary(ts: &mut TokStream) -> Result<CtlFormula, ParseError> {
    if ts.eat_kw("EX") {
        Ok(CtlFormula::EX(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat_kw("AX") {
        Ok(CtlFormula::AX(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat_kw("AG") {
        Ok(CtlFormula::AG(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat_kw("AF") {
        Ok(CtlFormula::AF(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat_kw("EG") {
        Ok(CtlFormula::EG(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat_kw("EF") {
        Ok(CtlFormula::EF(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.is_kw("E") && ts.peek_at(1).kind == TokKind::LBracket {
        ts.bump();
        ts.bump();
        let p = parse_ctl(ts)?;
        if ts.eat_kw("U") {
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::EU(Box::new(p), Box::new(q)))
        } else if ts.eat_kw("W") {
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::EW(Box::new(p), Box::new(q)))
        } else {
            ts.expect_kw("R")?;
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::ER(Box::new(p), Box::new(q)))
        }
    } else if ts.is_kw("A") && ts.peek_at(1).kind == TokKind::LBracket {
        ts.bump();
        ts.bump();
        let p = parse_ctl(ts)?;
        if ts.eat_kw("U") {
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::AU(Box::new(p), Box::new(q)))
        } else if ts.eat_kw("W") {
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::AW(Box::new(p), Box::new(q)))
        } else {
            ts.expect_kw("R")?;
            let q = parse_ctl(ts)?;
            ts.expect(&TokKind::RBracket)?;
            Ok(CtlFormula::AR(Box::new(p), Box::new(q)))
        }
    } else if ts.eat(&TokKind::Bang) {
        Ok(CtlFormula::Not(Box::new(parse_ctl_unary(ts)?)))
    } else if ts.eat(&TokKind::LParen) {
        let inner = parse_ctl(ts)?;
        ts.expect(&TokKind::RParen)?;
        Ok(inner)
    } else {
        // Parse an atomic state expression stopping before CTL keywords/connectors
        let expr = parse_expr_atom_for_ctl(ts)?;
        Ok(CtlFormula::Atom(expr))
    }
}

fn parse_expr_atom_for_ctl(ts: &mut TokStream) -> Result<Expr, ParseError> {
    // Parse comparison-level expression (so top-level `=>`, `&&`, `||` stay in CTL grammar)
    parse_cmp(ts)
}

pub(super) fn parse_temporal(ts: &mut TokStream) -> Result<PropertyDecl, ParseError> {
    let name = ts.expect_ident()?;
    ts.expect(&TokKind::Colon)?;
    let mut fairness = Vec::new();
    while ts.is_kw("weak_fair") || ts.is_kw("strong_fair") {
        let kind = if ts.eat_kw("weak_fair") {
            FairnessKind::Weak
        } else {
            ts.expect_kw("strong_fair")?;
            FairnessKind::Strong
        };
        ts.expect(&TokKind::LParen)?;
        let selector = parse_action_selector(ts)?;
        ts.expect(&TokKind::RParen)?;
        fairness.push(FairnessClause {
            kind,
            action_selector: selector,
        });
        if !ts.eat(&TokKind::AndAnd) {
            break;
        }
    }
    if !fairness.is_empty() {
        ts.expect(&TokKind::FatArrow)?;
    }
    let formula = parse_ltl(ts)?;
    ts.expect(&TokKind::Semi)?;
    // Preserve compact flat `LtlProp` variants when the formula is one of the 5 simple state-predicate patterns.
    let prop = match formula {
        LtlFormula::Always(inner) if is_pure_state_ltl(&inner) => {
            LtlProp::Always(ltl_to_state_expr(*inner))
        }
        LtlFormula::Eventually(inner) if is_pure_state_ltl(&inner) => {
            LtlProp::Eventually(ltl_to_state_expr(*inner))
        }
        LtlFormula::LeadsTo(a, b) if is_pure_state_ltl(&a) && is_pure_state_ltl(&b) => {
            LtlProp::LeadsTo(ltl_to_state_expr(*a), ltl_to_state_expr(*b))
        }
        LtlFormula::Until(a, b) if is_pure_state_ltl(&a) && is_pure_state_ltl(&b) => {
            LtlProp::Until(ltl_to_state_expr(*a), ltl_to_state_expr(*b))
        }
        LtlFormula::WeakUntil(a, b) if is_pure_state_ltl(&a) && is_pure_state_ltl(&b) => {
            LtlProp::WeakUntil(ltl_to_state_expr(*a), ltl_to_state_expr(*b))
        }
        other => LtlProp::Formula(other),
    };
    Ok(PropertyDecl::Temporal {
        name,
        fairness,
        prop,
    })
}

fn is_pure_state_ltl(f: &LtlFormula) -> bool {
    match f {
        LtlFormula::Atom(_) => true,
        LtlFormula::Not(a) => is_pure_state_ltl(a),
        LtlFormula::And(a, b)
        | LtlFormula::Or(a, b)
        | LtlFormula::Implies(a, b)
        | LtlFormula::Iff(a, b) => is_pure_state_ltl(a) && is_pure_state_ltl(b),
        _ => false,
    }
}

fn ltl_to_state_expr(f: LtlFormula) -> Expr {
    match f {
        LtlFormula::Atom(e) => e,
        LtlFormula::Not(a) => Expr::Unary(UnaryOp::Not, Box::new(ltl_to_state_expr(*a))),
        LtlFormula::And(a, b) => Expr::Binary(
            BinaryOp::And,
            Box::new(ltl_to_state_expr(*a)),
            Box::new(ltl_to_state_expr(*b)),
        ),
        LtlFormula::Or(a, b) => Expr::Binary(
            BinaryOp::Or,
            Box::new(ltl_to_state_expr(*a)),
            Box::new(ltl_to_state_expr(*b)),
        ),
        LtlFormula::Implies(a, b) => Expr::Binary(
            BinaryOp::Implies,
            Box::new(ltl_to_state_expr(*a)),
            Box::new(ltl_to_state_expr(*b)),
        ),
        LtlFormula::Iff(a, b) => Expr::Binary(
            BinaryOp::Iff,
            Box::new(ltl_to_state_expr(*a)),
            Box::new(ltl_to_state_expr(*b)),
        ),
        _ => unreachable!("checked by is_pure_state_ltl"),
    }
}

pub(super) fn parse_ltl(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    parse_ltl_leads_to(ts)
}

fn parse_ltl_leads_to(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let mut lhs = parse_ltl_iff(ts)?;
    while ts.eat(&TokKind::LeadsTo) {
        let rhs = parse_ltl_iff(ts)?;
        lhs = LtlFormula::LeadsTo(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ltl_iff(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let mut lhs = parse_ltl_implies(ts)?;
    while ts.eat(&TokKind::Iff) {
        let rhs = parse_ltl_implies(ts)?;
        lhs = LtlFormula::Iff(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ltl_implies(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let mut lhs = parse_ltl_or(ts)?;
    while ts.eat(&TokKind::FatArrow) {
        let rhs = parse_ltl_or(ts)?;
        lhs = LtlFormula::Implies(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ltl_or(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let mut lhs = parse_ltl_and(ts)?;
    while ts.eat(&TokKind::OrOr) {
        let rhs = parse_ltl_and(ts)?;
        lhs = LtlFormula::Or(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ltl_and(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let mut lhs = parse_ltl_temporal_bin(ts)?;
    while ts.eat(&TokKind::AndAnd) {
        let rhs = parse_ltl_temporal_bin(ts)?;
        lhs = LtlFormula::And(Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

fn parse_ltl_temporal_bin(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    let lhs = parse_ltl_unary(ts)?;
    if ts.eat_kw("until") || ts.eat_kw("U") {
        let rhs = parse_ltl_temporal_bin(ts)?;
        Ok(LtlFormula::Until(Box::new(lhs), Box::new(rhs)))
    } else if ts.eat_kw("weak_until") || ts.eat_kw("W") {
        let rhs = parse_ltl_temporal_bin(ts)?;
        Ok(LtlFormula::WeakUntil(Box::new(lhs), Box::new(rhs)))
    } else if ts.eat_kw("release") || ts.eat_kw("R") {
        let rhs = parse_ltl_temporal_bin(ts)?;
        Ok(LtlFormula::Release(Box::new(lhs), Box::new(rhs)))
    } else {
        Ok(lhs)
    }
}

fn parse_ltl_unary(ts: &mut TokStream) -> Result<LtlFormula, ParseError> {
    if ts.eat_kw("always") || ts.eat_kw("G") {
        Ok(LtlFormula::Always(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.peek().kind == TokKind::LBracket && ts.peek_at(1).kind == TokKind::RBracket {
        ts.bump();
        ts.bump();
        Ok(LtlFormula::Always(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.eat_kw("eventually") || ts.eat_kw("F") {
        Ok(LtlFormula::Eventually(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.peek().kind == TokKind::Lt && ts.peek_at(1).kind == TokKind::Gt {
        ts.bump();
        ts.bump();
        Ok(LtlFormula::Eventually(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.eat_kw("next") || ts.eat_kw("X") {
        Ok(LtlFormula::Next(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.eat(&TokKind::Bang) {
        Ok(LtlFormula::Not(Box::new(parse_ltl_unary(ts)?)))
    } else if ts.peek().kind == TokKind::LParen {
        if let Some(inner) = ts.speculate(|ts| {
            ts.bump();
            let inner = parse_ltl(ts).ok()?;
            if ts.eat(&TokKind::RParen)
                && !matches!(
                    ts.peek().kind,
                    TokKind::EqEq
                        | TokKind::Ne
                        | TokKind::Lt
                        | TokKind::Le
                        | TokKind::Gt
                        | TokKind::Ge
                        | TokKind::Plus
                        | TokKind::Minus
                        | TokKind::Star
                        | TokKind::Slash
                        | TokKind::Percent
                        | TokKind::SatPlus
                        | TokKind::SatMinus
                        | TokKind::NotIn
                        | TokKind::LBracket
                )
                && !ts.is_kw("in")
                && !ts.is_kw("subset")
                && !ts.is_kw("union")
                && !ts.is_kw("intersect")
                && !ts.is_kw("diff")
                && !ts.is_kw("with")
            {
                Some(inner)
            } else {
                None
            }
        }) {
            return Ok(inner);
        }
        let expr = parse_cmp(ts)?;
        Ok(LtlFormula::Atom(expr))
    } else {
        let expr = parse_cmp(ts)?;
        Ok(LtlFormula::Atom(expr))
    }
}

pub(super) fn parse_action_selector(ts: &mut TokStream) -> Result<String, ParseError> {
    let mut out = ts.expect_ident()?;
    if ts.eat(&TokKind::LParen) {
        let a = expect_selector_atom(ts)?;
        if ts.eat(&TokKind::Arrow) {
            let b = ts.expect_ident()?;
            ts.expect(&TokKind::RParen)?;
            return Ok(format!("{out}({a}->{b})"));
        }
        let mut args = vec![a];
        while ts.eat(&TokKind::Comma) {
            args.push(expect_selector_atom(ts)?);
        }
        ts.expect(&TokKind::RParen)?;
        out = format!("{out}({})", args.join(", "));
    }
    if ts.eat(&TokKind::ColonColon) {
        let variant = ts.expect_ident()?;
        out.push_str("::");
        out.push_str(&variant);
    }
    Ok(out)
}

fn expect_selector_atom(ts: &mut TokStream) -> Result<String, ParseError> {
    if matches!(ts.peek().kind, TokKind::Int(_) | TokKind::Minus) {
        Ok(ts.expect_int()?.to_string())
    } else {
        ts.expect_ident()
    }
}

// --- Expression Grammar (precedence climbing) ---

