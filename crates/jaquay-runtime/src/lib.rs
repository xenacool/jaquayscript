//! Shared host runtime core for JaquayScript.
//!
//! Provides deterministic checksummed SaveState serialization/validation, exhaustive reachable-state
//! exploration, and bidirectional Gate-Abstraction / BFS NavMap contract verification.
//!
//! Every generated Dafny-style host module imports this crate directly (`pub use jaquay_runtime as
//! jaquay_rt;`) rather than duplicating runtime code, guaranteeing exact operational equivalence
//! with `jaquay-checker` via `jaquay-ir` + `jaquay-kernel` (Hard-Core Invariant I1).

pub mod explore;
pub mod navmap;
pub mod presenter;
pub mod save;

pub use explore::{Exploration, is_reachable_state};
pub use jaquay_ir::{EffectArg, EmittedEffect, EmittedLine};
pub use navmap::{
    DEFAULT_MAX_GATE_CONFIGS, NavGateFallbackReason, NavGatePlan, NavGateVarDep, NavMapCoverage,
    NavMapVerificationMode, extract_nav_gate_plan, verify_navmap_gate_abstracted,
    verify_navmap_gate_abstracted_with, verify_navmap_reachable_with,
};
pub use presenter::{
    ActiveCheckModifier, BlockedHint, ChoicePresentation, DialoguePresenter, PresenterCheckKind,
    PresenterCheckStatus, PresenterPhase,
};
pub use save::{
    DEFAULT_MAX_STATES, SAVE_FORMAT, check_declared_invariants, detour_frames, fnv1a64,
    load_state_json, pack_detour_frames, program_fingerprint, reseal_save_json, save_state_json,
    try_save_state_json, validate_state, validate_state_structure, value_from_json, value_to_json,
};
