pub mod bitset;
pub mod compile;
pub mod error;
pub mod eval;
pub mod render;
mod ir_methods;
mod ir_program;
mod ir_stmts;
mod ir_values;
pub mod visit;

pub use bitset::{BitSet256, BitSet256Iter, MAX_BITSET_BITS};
pub use compile::{CompileError, compile_program};
pub use error::RuntimeError;
pub use eval::{
    EvalCtx, MAX_DIALOGUE_STEPS_PER_TURN, StepCoverage, advance_dialogue_to_pause,
    available_action_picks, check_var_frame, current_region, enter_dialogue_for_checker, eval_bool,
    eval_bool_with_nav, eval_check_active_modifiers, eval_check_pass_prob, eval_expr,
    execute_specific_action, execute_specific_action_sampled, execute_specific_action_with_args,
    execute_specific_action_with_picks, explain_blocked_action, explain_blocked_dialogue,
    expr_uses_nav, interjections_fired_by_ambient, interjections_fired_by_dialogue_step,
    is_white_check_reopened, nav_reachable_mask, open_nav_adjacency, passives_fired_by_ambient,
    passives_fired_by_dialogue_step, replay_trace, replay_trace_from, step_all_enabled,
    step_all_enabled_for_checker, step_preconditions_use_nav,
};
pub use jaquay_lang::{BinaryOp, FailsafeKillBudget, FailsafeStrikeMode, ProbBoundOp};
pub use render::{
    render_expr, render_expr_with_locals, render_expr_with_params, render_requires_clause,
};
pub use ir_program::*;
pub use ir_stmts::*;
pub use ir_values::*;
