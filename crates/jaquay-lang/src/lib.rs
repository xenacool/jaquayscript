pub mod ast;
pub mod parser;

pub use ast::*;
pub use parser::{
    ParseError, interpolation_spans, parse_expr_str, parse_program, parse_program_file,
    parse_program_with_base,
};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_unified_yarn_and_tla_navmap_program() {
        let src = r#"
enum Outcome { Win, Retreat }
enum Item { Key, Torch }
region Entry, Courtyard, Vault;

state {
    loc: region = Entry;
    lever_pulled: bool = false;
    guard_alive: bool = true;
    has_relic: bool = false;
    gold: int[0..100] = 10;
    inv: set<Item> = {Torch};
}

navmap {
    edge Entry <-> Courtyard when true;
    edge Courtyard <-> Vault when lever_pulled && !guard_alive;
    edge Vault -> Entry when true;
}

host action FightGuard() -> Outcome {
    requires at(Courtyard) && guard_alive;
    modifies guard_alive, loc;
    match outcome {
        Win => { guard_alive = false; }
        Retreat => { loc = Entry; }
    }
}

title: VaultKeeper
location: Vault
requires: !has_relic
modifies: has_relic, gold
---
Keeper: You survived! Gold: {gold} #mood:impressed #line:vk_01
-> Claim relic <<if gold >= 5>> <<once>>
    <<set gold -= 5>>
    <<set has_relic = true>>
    <<emit GrantRelic>>
-> Leave
    Keeper: Safe travels. #line:vk_02
===

invariant VaultRequiresClear: at(Vault) => (lever_pulled && !guard_alive);
transition_invariant RelicMonotonic: has_relic => has_relic';
deadlock_free NoStuck unless has_relic;
reachable CanFinish: EF has_relic;
no_softlock AlwaysWinnable: AG (!has_relic => EF has_relic);
temporal FairProgress: weak_fair(FightGuard::Win) => (at(Entry) ~> can_reach(Vault));
"#;
        let prog = parse_program(src).expect("should parse cleanly");
        assert_eq!(prog.enums.len(), 2);
        assert_eq!(prog.regions.len(), 3);
        assert_eq!(prog.states.len(), 6);
        assert_eq!(prog.nav_edges.len(), 3);
        assert_eq!(prog.actions.len(), 1);
        assert_eq!(prog.nodes.len(), 1);
        assert_eq!(prog.properties.len(), 6);
    }

    #[test]
    fn parses_maps_params_choose_match_and_until() {
        let src = r#"
enum Lever { A, E }
region Hall;
state {
    loc: region = Hall;
    levers: map<Lever, bool>= { A: false, _: false };
    tally: map<Lever, int[0..3]> = { A: 0, E: 1 };
    mode: Lever = A;
}
action Pull(l: Lever, twice: bool) -> Lever {
    requires !levers[l] && count k in Lever :: levers[k] < 2;
    modifies levers, tally;
    choose k in Lever where k != l {
        levers[k] = true;
    } else {
        tally[l] +|= 1;
    }
    match outcome { A => { } E => { } }
}
title: Bard
decreases: tally[A]
modifies: tally
---
Bard: {match mode { A => 1, _ => 2 }} and {levers[A]}
<<set tally[E] = 2>>
<<do Pull(A, true)>>
===
ctl ModeAtom: AG (A == mode || mode == E);
ctl EU: E [ levers[A] U levers[E] ];
temporal W: levers[A] weak_until levers[E];
temporal S: weak_fair(Pull(A, true)::E) => (levers[A] until levers[E]);
invariant Upd: (levers with [A := true, E := false])[A];
"#;
        let prog = parse_program(src).expect("should parse");
        assert!(matches!(
            prog.states[1].ty,
            TypeExpr::Map { ref key, .. } if key == "Lever"
        ));
        assert_eq!(prog.actions[0].params.len(), 2);
        assert!(matches!(prog.actions[0].body[0], ActionStmt::Choose { else_body: Some(_), .. }));
        let Some(PropertyDecl::Temporal { fairness, prop, .. }) = prog.properties.get(3) else {
            panic!("expected temporal");
        };
        assert_eq!(fairness[0].action_selector, "Pull(A, true)::E");
        assert!(matches!(prop, LtlProp::Until(..)));
        assert!(matches!(prog.properties[1], PropertyDecl::Ctl { formula: CtlFormula::EU(..), .. }));
        let DialogueStmt::Line { interpolations, .. } = &prog.nodes[0].body[0] else {
            panic!("expected line");
        };
        assert!(matches!(interpolations[0], Expr::Match { .. }));
        assert!(matches!(prog.nodes[0].body[1], DialogueStmt::SetIndex { .. }));
        assert!(matches!(prog.nodes[0].body[2], DialogueStmt::DoActionWith(..)));
    }

    #[test]
    fn interpolation_spans_are_brace_balanced() {
        let text = "a {x} b {match m { A => 1, _ => 2 }} c }";
        let spans = interpolation_spans(text).unwrap();
        assert_eq!(spans.len(), 2);
        assert_eq!(&text[spans[1].0..=spans[1].1], "{match m { A => 1, _ => 2 }}");
        assert!(interpolation_spans("oops {x").is_err());
    }

    #[test]
    fn parses_sample_without_replacement_stmt() {
        let src = r#"
enum Card { Sun, Moon, Star }
region Hall;
state {
    loc: region = Hall;
    deck: set<Card> = {Sun, Moon, Star};
    drawn: set<Card> = {};
}
action Draw() {
    modifies deck, drawn;
    sample c from deck where c != Star {
        drawn = drawn union {c};
        emit DrewCard;
    } else {
        emit DeckEmpty;
    }
}
invariant Disjoint: is_empty(deck intersect drawn);
"#;
        let prog = parse_program(src).expect("should parse sample");
        assert!(matches!(
            prog.actions[0].body[0],
            ActionStmt::Sample {
                ref var,
                ref pool,
                cond: Some(_),
                else_body: Some(_),
                ..
            } if var == "c" && pool == "deck"
        ));
    }
}
