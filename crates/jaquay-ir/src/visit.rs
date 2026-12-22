//! Exhaustive `IrExpr` structural traversal helpers.
//!
//! All expression analyses (read-var collection, nav/special predicate detection, primed-var
//! discovery, nav-guard dependency projection) build on [`IrExpr::try_for_each_child`] so adding
//! a new [`IrExpr`] variant triggers a compile-time exhaustiveness error in one place rather than
//! silently drifting across wildcard `_ =>` arms.

use crate::{BitSet256, IrExpr};
use std::ops::ControlFlow;

impl IrExpr {
    /// Invokes `f` on every direct child sub-expression of `self`, short-circuiting on `Break`.
    ///
    /// Exhaustively matches every [`IrExpr`] variant (no wildcard arm).
    pub fn try_for_each_child<B>(
        &self,
        f: &mut impl FnMut(&IrExpr) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        match self {
            IrExpr::Const(_)
            | IrExpr::Var(_)
            | IrExpr::PrimedVar(_)
            | IrExpr::OldVar(_)
            | IrExpr::QuantVar(_)
            | IrExpr::Local(_)
            | IrExpr::At(_)
            | IrExpr::Adjacent(_, _)
            | IrExpr::Reachable(_, _)
            | IrExpr::CanReach(_)
            | IrExpr::Visited(_)
            | IrExpr::AtNode(_)
            | IrExpr::InDialogue
            | IrExpr::Enabled(_)
            | IrExpr::VisitCount(_) => ControlFlow::Continue(()),

            IrExpr::Unary(_, a)
            | IrExpr::Card(a)
            | IrExpr::IsEmpty(a)
            | IrExpr::Quantifier { body: a, .. }
            | IrExpr::ListLen(a)
            | IrExpr::ListHead { list: a, .. }
            | IrExpr::ListLast { list: a, .. }
            | IrExpr::ListTail(a)
            | IrExpr::ListPop(a) => f(a),

            IrExpr::Binary(_, a, b)
            | IrExpr::Min(a, b)
            | IrExpr::Max(a, b)
            | IrExpr::Index { map: a, key: b, .. }
            | IrExpr::SetFilter {
                set: a, pred: b, ..
            }
            | IrExpr::ListNth {
                list: a, index: b, ..
            }
            | IrExpr::ListAppend {
                list: a, elem: b, ..
            }
            | IrExpr::ListContains {
                list: a, elem: b, ..
            } => {
                f(a)?;
                f(b)
            }

            IrExpr::Clamp(a, b, c)
            | IrExpr::If {
                cond: a,
                then_br: b,
                else_br: c,
            }
            | IrExpr::MapUpdate {
                map: a,
                key: b,
                value: c,
                ..
            }
            | IrExpr::ListSlice {
                list: a,
                lo: b,
                hi: c,
            } => {
                f(a)?;
                f(b)?;
                f(c)
            }

            IrExpr::Sum { set, body, .. } => {
                if let Some(s) = set {
                    f(s)?;
                }
                f(body)
            }

            IrExpr::SetOf(es)
            | IrExpr::MapLit { entries: es, .. }
            | IrExpr::ListLit { elems: es, .. } => {
                for e in es {
                    f(e)?;
                }
                ControlFlow::Continue(())
            }

            IrExpr::Match {
                scrutinee,
                arms,
                default,
            } => {
                f(scrutinee)?;
                for (_, arm) in arms {
                    f(arm)?;
                }
                if let Some(d) = default {
                    f(d)?;
                }
                ControlFlow::Continue(())
            }
        }
    }

    /// Invokes `f` on every direct child sub-expression of `self`.
    pub fn for_each_child(&self, mut f: impl FnMut(&IrExpr)) {
        let _ = self.try_for_each_child(&mut |child| {
            f(child);
            ControlFlow::Continue::<()>(())
        });
    }

    /// Pre-order traversal visiting `self` and all descendant expressions, short-circuiting on `Break`.
    pub fn try_visit_preorder<B>(
        &self,
        f: &mut impl FnMut(&IrExpr) -> ControlFlow<B>,
    ) -> ControlFlow<B> {
        f(self)?;
        self.try_for_each_child(&mut |child| child.try_visit_preorder(f))
    }

    /// Pre-order traversal visiting `self` and every descendant expression.
    pub fn visit_preorder(&self, mut f: impl FnMut(&IrExpr)) {
        let _ = self.try_visit_preorder(&mut |node| {
            f(node);
            ControlFlow::Continue::<()>(())
        });
    }

    /// Returns `true` iff `pred` holds for `self` or any descendant expression (short-circuiting).
    pub fn any_node(&self, mut pred: impl FnMut(&IrExpr) -> bool) -> bool {
        self.try_visit_preorder(&mut |node| {
            if pred(node) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        })
        .is_break()
    }

    /// Returns the bitmask of all state variable IDs referenced via `Var`, `PrimedVar`, or `OldVar`.
    pub fn read_var_mask(&self) -> BitSet256 {
        let mut mask = BitSet256::EMPTY;
        self.visit_preorder(|node| {
            if let IrExpr::Var(v) | IrExpr::PrimedVar(v) | IrExpr::OldVar(v) = node {
                mask.set(*v as u32);
            }
        });
        mask
    }

    /// Returns the total number of AST nodes in `self` (used to enforce `MAX_EXPR_NODES`).
    pub fn node_count(&self) -> usize {
        let mut count = 0usize;
        self.visit_preorder(|_| {
            count = count.saturating_add(1);
        });
        count
    }

    /// Returns `true` iff `self` can be evaluated solely from `StateSnapshot` fields (`vars` +
    /// `in_dialogue` + NavMap edges), without needing `visited_nodes`, `visit_counts`,
    /// `at_node(...)`, or `enabled(...)`.
    pub fn is_snapshot_compatible(&self) -> bool {
        !self.any_node(|node| {
            matches!(
                node,
                IrExpr::Visited(_)
                    | IrExpr::VisitCount(_)
                    | IrExpr::AtNode(_)
                    | IrExpr::Enabled(_)
                    | IrExpr::PrimedVar(_)
                    | IrExpr::OldVar(_)
            )
        })
    }
}
