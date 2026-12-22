//! Severe verification Oracle 5 for Stage 4A (Unified Single-Pass Parser Scanner):
//! - Block comments (`/* ... */`) containing `title:` or `{`/`}` never desync top-level scanning.
//! - String literals containing `{`, `}`, `//`, `title:`, `===` never corrupt brace depth.
//! - Exact 1-based line numbers are preserved across interleaved spec blocks, Yarn nodes, and comments.
//! - Yarn `strip_yarn_comment` ignores `//` inside `"..."` string literals.

use jaquay_lang::{DialogueStmt, ParseError, parse_program};

#[test]
fn block_comments_and_strings_preserve_exact_line_numbers_and_brace_depth() {
    let src = "\
// line 1
/* line 2
title: FakeInsideBlockComment
---
===
{ { {
*/
region Hub;
state {
    loc: region = Hub;
    flag: bool = false;
}
action Check() {
    requires flag else \"unbalanced { brace // and title: fake ===\";
    modifies flag;
    flag = true;
}

title: RealNode
location: Hub
requires: flag else \"see https://example.com // not a comment\"
---
Guide: Visit \"https://example.com/map\" for details. // trailing yarn comment
<<stop>>
===

action AfterYarn() {
    requires !flag else \"line 28 check\";
    modifies flag;
    flag = true;
}
";

    let prog = parse_program(src).expect("must parse cleanly");
    assert_eq!(prog.nodes.len(), 1, "block comment must not emit a fake Yarn node");
    assert_eq!(prog.nodes[0].title, "RealNode");

    // Verify exact 1-based line numbers across comments and Yarn blocks
    assert_eq!(prog.actions[0].name, "Check");
    assert_eq!(prog.actions[0].requires[0].line, 14);
    assert_eq!(
        prog.actions[0].requires[0].hint.as_deref(),
        Some("unbalanced { brace // and title: fake ===")
    );

    assert_eq!(prog.nodes[0].requires[0].line, 21);
    assert_eq!(
        prog.nodes[0].requires[0].hint.as_deref(),
        Some("see https://example.com // not a comment")
    );

    // Yarn dialogue line must preserve `//` inside quotes and strip trailing `//` comment
    match &prog.nodes[0].body[0] {
        DialogueStmt::Line { speaker, text, .. } => {
            assert_eq!(speaker.as_deref(), Some("Guide"));
            assert_eq!(text, "Visit \"https://example.com/map\" for details.");
        }
        other => panic!("expected dialogue Line, got {other:?}"),
    }

    // Spec action AFTER the Yarn node must still carry exact 1-based line number (28)
    assert_eq!(prog.actions[1].name, "AfterYarn");
    assert_eq!(prog.actions[1].requires[0].line, 28);
}

#[test]
fn unterminated_block_comment_and_missing_yarn_end_report_exact_lines() {
    let bad_comment = "region A;\n/* unterminated on line 2\nstate { x: bool = false; }\n";
    let err = parse_program(bad_comment).expect_err("unterminated /* must fail");
    assert_eq!(
        err,
        ParseError::Syntax {
            line: 2,
            message: "unterminated block comment '/*'".into(),
        }
    );

    let bad_yarn = "region A;\n\ntitle: Unclosed\n---\nHero: Hello\n";
    let err2 = parse_program(bad_yarn).expect_err("missing === must fail");
    assert_eq!(
        err2,
        ParseError::Syntax {
            line: 3,
            message: "dialogue node 'Unclosed' missing closing '==='".into(),
        }
    );
}
