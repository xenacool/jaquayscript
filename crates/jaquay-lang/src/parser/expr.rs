//! Expression, quantifier, match, and `requires` clause parsers.

use super::lexer::{ParseError, TokKind, TokStream, lex};
use crate::ast::*;

pub(super) fn parse_requires_clause(ts: &mut TokStream, line: usize) -> Result<RequiresClause, ParseError> {
    let expr = parse_expr(ts)?;
    let hint = if ts.eat_kw("else") {
        Some(ts.expect_str()?)
    } else {
        None
    };
    Ok(RequiresClause { expr, line, hint })
}

pub(super) fn parse_requires_clause_str(src: &str, line: usize) -> Result<RequiresClause, ParseError> {
    let toks = lex(src, line)?;
    let mut ts = TokStream::new(toks);
    let clause = parse_requires_clause(&mut ts, line)?;
    if !ts.at_eof() {
        return Err(ParseError::Syntax {
            line: ts.line(),
            message: format!(
                "unexpected trailing token {:?} in requires clause",
                ts.peek().kind
            ),
        });
    }
    Ok(clause)
}

/// Parse a standalone JaquayScript expression string.
pub fn parse_expr_str(src: &str, line: usize) -> Result<Expr, ParseError> {
    let toks = lex(src, line)?;
    let mut ts = TokStream::new(toks);
    let expr = parse_expr(&mut ts)?;
    if !ts.at_eof() {
        return Err(ParseError::Syntax {
            line: ts.line(),
            message: format!("unexpected trailing token {:?} in expression", ts.peek().kind),
        });
    }
    Ok(expr)
}

pub(super) fn parse_expr(ts: &mut TokStream) -> Result<Expr, ParseError> {
    if ts.eat_kw("forall") {
        return parse_quantifier(ts, QuantKind::Forall);
    }
    if ts.eat_kw("exists") {
        return parse_quantifier(ts, QuantKind::Exists);
    }
    if ts.eat_kw("count") {
        return parse_quantifier(ts, QuantKind::Count);
    }
    if ts.eat_kw("let") {
        let name = ts.expect_ident()?;
        ts.expect(&TokKind::Eq)?;
        let value = ts.with_stop_at_in(true, parse_expr)?;
        ts.expect_kw("in")?;
        let body = parse_expr(ts)?;
        return Ok(Expr::Let {
            name,
            value: Box::new(value),
            body: Box::new(body),
        });
    }
    if ts.eat_kw("if") {
        let cond = parse_expr(ts)?;
        ts.expect_kw("then")?;
        let then_br = parse_expr(ts)?;
        ts.expect_kw("else")?;
        let else_br = parse_expr(ts)?;
        return Ok(Expr::If {
            cond: Box::new(cond),
            then_br: Box::new(then_br),
            else_br: Box::new(else_br),
        });
    }
    parse_bp(ts, 1)
}

pub(super) fn parse_quant_domain(ts: &mut TokStream) -> Result<QuantDomain, ParseError> {
    let first = parse_bp(ts, 13)?;
    if ts.eat(&TokKind::DotDot) {
        let hi = parse_bp(ts, 15)?;
        Ok(QuantDomain::IntRange {
            lo: Box::new(first),
            hi: Box::new(hi),
        })
    } else {
        Ok(QuantDomain::Expr(Box::new(first)))
    }
}

fn parse_quantifier(ts: &mut TokStream, kind: QuantKind) -> Result<Expr, ParseError> {
    let var = ts.expect_ident()?;
    ts.expect_kw("in")?;
    let domain = parse_quant_domain(ts)?;
    ts.expect(&TokKind::ColonColon)?;
    let body = parse_expr(ts)?;
    Ok(Expr::Quantifier {
        kind,
        var,
        domain,
        body: Box::new(body),
    })
}

/// Maps the next token to `(left_binding_power, right_binding_power, BinaryOp)` for left-associative
/// binary operators across all 9 precedence tiers.
fn peek_infix_op(ts: &TokStream) -> Option<(u8, u8, BinaryOp)> {
    let (bp, op) = match &ts.peek().kind {
        TokKind::Iff => (1, BinaryOp::Iff),
        TokKind::FatArrow => (3, BinaryOp::Implies),
        TokKind::OrOr => (5, BinaryOp::Or),
        TokKind::Caret => (7, BinaryOp::Xor),
        TokKind::AndAnd => (9, BinaryOp::And),
        TokKind::EqEq => (11, BinaryOp::Eq),
        TokKind::Ne => (11, BinaryOp::Ne),
        TokKind::Le => (11, BinaryOp::Le),
        TokKind::Lt => (11, BinaryOp::Lt),
        TokKind::Ge => (11, BinaryOp::Ge),
        TokKind::Gt => (11, BinaryOp::Gt),
        TokKind::NotIn => (11, BinaryOp::NotIn),
        TokKind::Plus => (15, BinaryOp::Add),
        TokKind::Minus => (15, BinaryOp::Sub),
        TokKind::SatPlus => (15, BinaryOp::SatAdd),
        TokKind::SatMinus => (15, BinaryOp::SatSub),
        TokKind::Star => (17, BinaryOp::Mul),
        TokKind::Slash => (17, BinaryOp::Div),
        TokKind::Percent => (17, BinaryOp::Rem),
        TokKind::Ident(s) => match s.as_str() {
            "in" if !ts.stop_at_in() => (11, BinaryOp::In),
            "subset" => (11, BinaryOp::Subset),
            "union" => (13, BinaryOp::Union),
            "intersect" => (13, BinaryOp::Intersect),
            "diff" => (13, BinaryOp::Diff),
            _ => return None,
        },
        _ => return None,
    };
    Some((bp, bp + 1, op))
}

fn parse_bp(ts: &mut TokStream, min_bp: u8) -> Result<Expr, ParseError> {
    let mut lhs = if ts.eat(&TokKind::Bang) {
        Expr::Unary(UnaryOp::Not, Box::new(parse_bp(ts, 19)?))
    } else if ts.eat(&TokKind::Minus) {
        Expr::Unary(UnaryOp::Neg, Box::new(parse_bp(ts, 19)?))
    } else {
        let mut e = parse_atom(ts)?;
        loop {
            if ts.eat(&TokKind::Dot) {
                match ts.peek().kind.clone() {
                    TokKind::Ident(field) => {
                        ts.bump();
                        e = Expr::FieldAccess(Box::new(e), field);
                    }
                    TokKind::PrimedIdent(field) => {
                        ts.bump();
                        if let Expr::Ident(base) = e {
                            e = Expr::FieldAccess(Box::new(Expr::PrimedIdent(base)), field);
                        } else {
                            return Err(ParseError::Syntax {
                                line: ts.line(),
                                message: "prime `'` on field access is only valid on state variable `r.field'` or `r'.field`".into(),
                            });
                        }
                    }
                    other => {
                        return Err(ParseError::Syntax {
                            line: ts.line(),
                            message: format!("expected field name after `.`, found {other:?}"),
                        });
                    }
                }
            } else if ts.eat(&TokKind::LBracket) {
                let key = parse_expr(ts)?;
                ts.expect(&TokKind::RBracket)?;
                e = Expr::Index(Box::new(e), Box::new(key));
            } else if ts.eat_kw("with") {
                if ts.eat(&TokKind::LBrace) {
                    let mut updates = Vec::new();
                    while !ts.eat(&TokKind::RBrace) {
                        let field = ts.expect_ident()?;
                        ts.expect(&TokKind::Colon)?;
                        let val = parse_expr(ts)?;
                        updates.push((field, val));
                        if !ts.eat(&TokKind::Comma) {
                            ts.expect(&TokKind::RBrace)?;
                            break;
                        }
                    }
                    e = Expr::RecordUpdate {
                        base: Box::new(e),
                        updates,
                    };
                } else {
                    ts.expect(&TokKind::LBracket)?;
                    loop {
                        let key = parse_expr(ts)?;
                        ts.expect(&TokKind::ColonEq)?;
                        let value = parse_expr(ts)?;
                        e = Expr::MapUpdate {
                            map: Box::new(e),
                            key: Box::new(key),
                            value: Box::new(value),
                        };
                        if !ts.eat(&TokKind::Comma) {
                            break;
                        }
                    }
                    ts.expect(&TokKind::RBracket)?;
                }
            } else {
                break;
            }
        }
        e
    };

    while let Some((l_bp, r_bp, op)) = peek_infix_op(ts) {
        if l_bp < min_bp {
            break;
        }
        ts.bump();
        let rhs = parse_bp(ts, r_bp)?;
        lhs = Expr::Binary(op, Box::new(lhs), Box::new(rhs));
    }
    Ok(lhs)
}

pub(super) fn parse_cmp(ts: &mut TokStream) -> Result<Expr, ParseError> {
    parse_bp(ts, 11)
}

pub(super) fn parse_set_ops(ts: &mut TokStream) -> Result<Expr, ParseError> {
    parse_bp(ts, 13)
}

pub(super) fn parse_add(ts: &mut TokStream) -> Result<Expr, ParseError> {
    parse_bp(ts, 15)
}

pub(super) fn parse_match_pattern(ts: &mut TokStream) -> Result<MatchPattern, ParseError> {
    match ts.peek().kind.clone() {
        TokKind::Ident(s) => {
            ts.bump();
            if s == "_" {
                Ok(MatchPattern::Wildcard)
            } else {
                Ok(MatchPattern::Name(s))
            }
        }
        TokKind::Int(_) | TokKind::Minus => Ok(MatchPattern::Int(ts.expect_int()?)),
        other => Err(ParseError::Syntax {
            line: ts.line(),
            message: format!("expected match pattern, found {other:?}"),
        }),
    }
}

/// Parses either a catch-all `_` (returns `Ok(None)`) or a pattern matching `arity` scrutinees:
/// `(p1, ..., pk)` for `arity >= 2` (or parenthesized `(p1)` for `arity == 1`), or bare `p1` for `arity == 1`.
pub(super) fn parse_match_tuple_pattern(
    ts: &mut TokStream,
    arity: usize,
) -> Result<Option<Vec<MatchPattern>>, ParseError> {
    if arity == 1 {
        if ts.eat(&TokKind::LParen) {
            let p = parse_match_pattern(ts)?;
            ts.expect(&TokKind::RParen)?;
            return if matches!(p, MatchPattern::Wildcard) {
                Ok(None)
            } else {
                Ok(Some(vec![p]))
            };
        }
        let p = parse_match_pattern(ts)?;
        return if matches!(p, MatchPattern::Wildcard) {
            Ok(None)
        } else {
            Ok(Some(vec![p]))
        };
    }
    if matches!(&ts.peek().kind, TokKind::Ident(s) if s == "_") {
        ts.bump();
        return Ok(None);
    }
    let line = ts.line();
    ts.expect(&TokKind::LParen)?;
    let mut pats = Vec::with_capacity(arity);
    while !ts.eat(&TokKind::RParen) {
        pats.push(parse_match_pattern(ts)?);
        if !ts.eat(&TokKind::Comma) {
            ts.expect(&TokKind::RParen)?;
            break;
        }
    }
    if pats.len() != arity {
        return Err(ParseError::Syntax {
            line,
            message: format!(
                "match tuple pattern has {} slot(s), expected {arity}",
                pats.len()
            ),
        });
    }
    Ok(Some(pats))
}

/// Parses `e` or `(e1, e2, ...)` as a list of 1+ scrutinee expressions.
pub(super) fn parse_match_scrutinees(ts: &mut TokStream) -> Result<Vec<Expr>, ParseError> {
    if ts.peek().kind == TokKind::LParen
        && let Some(res) = ts.speculate(|ts| {
            ts.bump();
            let first_expr = parse_expr(ts).ok()?;
            if ts.eat(&TokKind::Comma) {
                let mut exprs = vec![first_expr];
                while !ts.eat(&TokKind::RParen) {
                    match parse_expr(ts) {
                        Ok(e) => exprs.push(e),
                        Err(err) => return Some(Err(err)),
                    }
                    if !ts.eat(&TokKind::Comma) {
                        if let Err(err) = ts.expect(&TokKind::RParen) {
                            return Some(Err(err));
                        }
                        break;
                    }
                }
                return Some(Ok(exprs));
            }
            if ts.eat(&TokKind::RParen)
                && (ts.peek().kind == TokKind::LBrace
                    || ts.is_kw("exhaustive_reachable")
                    || ts.at_eof())
            {
                return Some(Ok(vec![first_expr]));
            }
            None
        })
    {
        return res;
    }
    Ok(vec![parse_expr(ts)?])
}

fn parse_match_expr(ts: &mut TokStream) -> Result<Expr, ParseError> {
    let scrutinees = parse_match_scrutinees(ts)?;
    ts.expect(&TokKind::LBrace)?;
    if scrutinees.len() == 1 {
        let scrutinee = scrutinees.into_iter().next().unwrap();
        let mut arms = Vec::new();
        while !ts.eat(&TokKind::RBrace) {
            let pat = parse_match_pattern(ts)?;
            ts.expect(&TokKind::FatArrow)?;
            let body = parse_expr(ts)?;
            arms.push((pat, body));
            ts.eat(&TokKind::Comma);
        }
        return Ok(Expr::Match {
            scrutinee: Box::new(scrutinee),
            arms,
        });
    }
    let arity = scrutinees.len();
    let mut arms = Vec::new();
    let mut default = None;
    while !ts.eat(&TokKind::RBrace) {
        let line = ts.line();
        if default.is_some() {
            return Err(ParseError::Syntax {
                line,
                message: "match arm after catch-all `_` is unreachable".into(),
            });
        }
        let pat = parse_match_tuple_pattern(ts, arity)?;
        ts.expect(&TokKind::FatArrow)?;
        let body = parse_expr(ts)?;
        match pat {
            None => default = Some(Box::new(body)),
            Some(pats) => arms.push((pats, body)),
        }
        ts.eat(&TokKind::Comma);
    }
    Ok(Expr::MatchTuple {
        scrutinees,
        arms,
        default,
    })
}

fn parse_atom(ts: &mut TokStream) -> Result<Expr, ParseError> {
    if ts.eat(&TokKind::LParen) {
        let e = ts.with_stop_at_in(false, parse_expr)?;
        ts.expect(&TokKind::RParen)?;
        return Ok(e);
    }
    if ts.eat(&TokKind::LBracket) {
        let elems = ts.with_stop_at_in(false, |ts| {
            let mut elems = Vec::new();
            while !ts.eat(&TokKind::RBracket) {
                elems.push(parse_expr(ts)?);
                if !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RBracket)?;
                    break;
                }
            }
            Ok(elems)
        })?;
        return Ok(Expr::ListLit(elems));
    }
    if ts.eat(&TokKind::LBrace) {
        // Map literal `{ K: e, ... }` vs set literal `{ A, B }`
        let is_map = matches!(ts.peek().kind, TokKind::Ident(_))
            && ts.peek_at(1).kind == TokKind::Colon;
        if is_map {
            let mut entries = Vec::new();
            while !ts.eat(&TokKind::RBrace) {
                let key = ts.expect_ident()?;
                ts.expect(&TokKind::Colon)?;
                let val = parse_expr(ts)?;
                entries.push((key, val));
                if !ts.eat(&TokKind::Comma) {
                    ts.expect(&TokKind::RBrace)?;
                    break;
                }
            }
            return Ok(Expr::MapLit(entries));
        }
        let mut elems = Vec::new();
        while !ts.eat(&TokKind::RBrace) {
            elems.push(ts.expect_ident()?);
            ts.eat(&TokKind::Comma);
        }
        return Ok(Expr::SetLit(elems));
    }
    if ts.eat_kw("match") {
        return parse_match_expr(ts);
    }
    // Quantifiers usable as operands, e.g. `pulls == count l in Lever :: levers[l]`.
    for (kw, kind) in [
        ("forall", QuantKind::Forall),
        ("exists", QuantKind::Exists),
        ("count", QuantKind::Count),
    ] {
        if ts.is_kw(kw)
            && matches!(ts.peek_at(1).kind, TokKind::Ident(_))
            && matches!(&ts.peek_at(2).kind, TokKind::Ident(s) if s == "in")
        {
            ts.bump();
            return parse_quantifier(ts, kind);
        }
    }
    match ts.peek().kind.clone() {
        TokKind::Int(n) => {
            ts.bump();
            Ok(Expr::Int(n))
        }
        TokKind::PrimedIdent(s) => {
            ts.bump();
            Ok(Expr::PrimedIdent(s))
        }
        TokKind::Ident(s) => {
            ts.bump();
            if s == "true" {
                return Ok(Expr::Bool(true));
            }
            if s == "false" {
                return Ok(Expr::Bool(false));
            }
            if s == "old" && ts.eat(&TokKind::LParen) {
                let mut inner = ts.expect_ident()?;
                if ts.eat(&TokKind::Dot) {
                    inner.push('.');
                    inner.push_str(&ts.expect_ident()?);
                }
                ts.expect(&TokKind::RParen)?;
                return Ok(Expr::OldIdent(inner));
            }
            if s == "in_window" && ts.eat(&TokKind::LParen) {
                return ts.with_stop_at_in(false, |ts| {
                    let slot = parse_expr(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let start = parse_expr(ts)?;
                    ts.expect(&TokKind::DotDot)?;
                    let end = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Ok(Expr::InWindow {
                        slot: Box::new(slot),
                        start: Box::new(start),
                        end: Box::new(end),
                    })
                });
            }
            if s == "filter" && ts.eat(&TokKind::LParen) {
                return ts.with_stop_at_in(false, |ts| {
                    let set = parse_expr(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let var = ts.expect_ident()?;
                    ts.expect(&TokKind::FatArrow)?;
                    let pred = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Ok(Expr::SetFilter {
                        set: Box::new(set),
                        var,
                        pred: Box::new(pred),
                    })
                });
            }
            if s == "sum" && ts.eat(&TokKind::LParen) {
                return ts.with_stop_at_in(false, |ts| {
                    let domain = parse_quant_domain(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let var = ts.expect_ident()?;
                    ts.expect(&TokKind::FatArrow)?;
                    let body = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Ok(Expr::Sum {
                        domain,
                        var,
                        body: Box::new(body),
                    })
                });
            }
            if s == "fold" && ts.eat(&TokKind::LParen) {
                return ts.with_stop_at_in(false, |ts| {
                    let domain = parse_quant_domain(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let init = parse_expr(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    ts.expect(&TokKind::LParen)?;
                    let acc_var = ts.expect_ident()?;
                    ts.expect(&TokKind::Comma)?;
                    let elem_var = ts.expect_ident()?;
                    ts.expect(&TokKind::RParen)?;
                    ts.expect(&TokKind::FatArrow)?;
                    let body = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Ok(Expr::Fold {
                        domain,
                        init: Box::new(init),
                        acc_var,
                        elem_var,
                        body: Box::new(body),
                    })
                });
            }
            if s == "choose_one" && ts.eat(&TokKind::LParen) {
                return ts.with_stop_at_in(false, |ts| {
                    let domain = parse_quant_domain(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let var = ts.expect_ident()?;
                    ts.expect(&TokKind::FatArrow)?;
                    let pred = parse_expr(ts)?;
                    ts.expect(&TokKind::Comma)?;
                    let default = parse_expr(ts)?;
                    ts.expect(&TokKind::RParen)?;
                    Ok(Expr::ChooseOne {
                        domain,
                        var,
                        pred: Box::new(pred),
                        default: Box::new(default),
                    })
                });
            }
            if ts.eat(&TokKind::LParen) {
                let args = ts.with_stop_at_in(false, |ts| {
                    let mut args = Vec::new();
                    while !ts.eat(&TokKind::RParen) {
                        args.push(parse_expr(ts)?);
                        if !ts.eat(&TokKind::Comma) {
                            ts.expect(&TokKind::RParen)?;
                            break;
                        }
                    }
                    Ok(args)
                })?;
                return Ok(Expr::Call(s, args));
            }
            if ts.peek().kind == TokKind::LBrace
                && matches!(ts.peek_at(1).kind, TokKind::Ident(_))
                && ts.peek_at(2).kind == TokKind::Colon
            {
                ts.bump(); // consume `{`
                let mut fields = Vec::new();
                while !ts.eat(&TokKind::RBrace) {
                    let fname = ts.expect_ident()?;
                    ts.expect(&TokKind::Colon)?;
                    let val = parse_expr(ts)?;
                    fields.push((fname, val));
                    if !ts.eat(&TokKind::Comma) {
                        ts.expect(&TokKind::RBrace)?;
                        break;
                    }
                }
                return Ok(Expr::RecordLit { name: s, fields });
            }
            Ok(Expr::Ident(s))
        }
        _ => {
            // Check peek_at to give helpful diagnostic
            let _ = ts.peek_at(0);
            Err(ParseError::Syntax {
                line: ts.line(),
                message: format!("expected expression, found {:?}", ts.peek().kind),
            })
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_program;

    fn parse_inv(expr_src: &str) -> Expr {
        let src = format!(
            "enum Item {{ Key, Coin }}\nstate {{ a: bool = false; b: bool = false; x: int[0..10] = 1; y: int[0..10] = 2; inv: set<Item> = {{}}; }}\ninvariant test_inv: {expr_src};\n"
        );
        let prog = parse_program(&src).expect("parse program");
        match prog.properties.into_iter().next().expect("property") {
            PropertyDecl::Invariant { expr, .. } => expr,
            other => panic!("expected invariant, got {other:?}"),
        }
    }

    #[test]
    fn pratt_precedence_and_left_associativity_across_all_tiers() {
        // 1 + 2 * 3 == 1 + (2 * 3)
        assert_eq!(
            parse_inv("1 + 2 * 3 == 7"),
            Expr::Binary(
                BinaryOp::Eq,
                Box::new(Expr::Binary(
                    BinaryOp::Add,
                    Box::new(Expr::Int(1)),
                    Box::new(Expr::Binary(
                        BinaryOp::Mul,
                        Box::new(Expr::Int(2)),
                        Box::new(Expr::Int(3)),
                    )),
                )),
                Box::new(Expr::Int(7)),
            )
        );
        // Left-associative subtraction: (10 - 3) - 2
        assert_eq!(
            parse_inv("10 - 3 - 2 == 5"),
            Expr::Binary(
                BinaryOp::Eq,
                Box::new(Expr::Binary(
                    BinaryOp::Sub,
                    Box::new(Expr::Binary(
                        BinaryOp::Sub,
                        Box::new(Expr::Int(10)),
                        Box::new(Expr::Int(3)),
                    )),
                    Box::new(Expr::Int(2)),
                )),
                Box::new(Expr::Int(5)),
            )
        );
        // Boolean tiers: a || b && !a => a <=> b
        let e = parse_inv("a || b && !a => a <=> b");
        assert!(matches!(e, Expr::Binary(BinaryOp::Iff, _, _)));
        if let Expr::Binary(BinaryOp::Iff, lhs, _) = e {
            assert!(matches!(*lhs, Expr::Binary(BinaryOp::Implies, _, _)));
        }
    }

    #[test]
    fn with_stop_at_in_restores_across_nested_delimiters() {
        // Inside `let k = (Key in inv) in k && (Coin in inv)`, parens allow `in` while outer `let`
        // still terminates cleanly at its `in` keyword.
        let e = parse_inv("let k = (Key in inv) in k && (Coin in inv)");
        match e {
            Expr::Let { name, value, body } => {
                assert_eq!(name, "k");
                assert!(matches!(*value, Expr::Binary(BinaryOp::In, _, _)));
                assert!(matches!(*body, Expr::Binary(BinaryOp::And, _, _)));
            }
            other => panic!("expected Let, got {other:?}"),
        }
    }
}

