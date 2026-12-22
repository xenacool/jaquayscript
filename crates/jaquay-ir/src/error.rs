//! Typed runtime error hierarchy replacing stringly-typed `Result<_, String>` paths across
//! `jaquay-ir`, `jaquay-codegen` / `jaquay-runtime`, and generated `GameRuntime` host modules.

use crate::{BlockReason, RuntimeViolation};
use serde::{Deserialize, Serialize};
use thiserror::Error;

/// Structured runtime failure returned by stepping, dialogue, save/load, and trace replay APIs.
#[derive(Debug, Clone, PartialEq, Eq, Error, Serialize, Deserialize)]
pub enum RuntimeError {
    /// An action could not execute because of a precondition, dialogue lock, or invalid argument.
    #[error("action '{action}' blocked ({reason})")]
    ActionBlocked {
        action: String,
        reason: BlockReason,
    },

    /// A dialogue node could not be entered because of location, dialogue lock, or `requires:`.
    #[error("dialogue '{node}' blocked ({reason})")]
    DialogueBlocked {
        node: String,
        reason: BlockReason,
    },

    /// A NavMap movement transition to `to` is not currently open/enabled.
    #[error("move to '{region}' is not enabled in current state")]
    MoveBlocked {
        to: u16,
        region: String,
    },

    /// Dialogue choice index is not currently enabled (or not paused at a choice).
    #[error("choice #{choice_idx} is not enabled")]
    ChoiceNotEnabled {
        choice_idx: u16,
    },

    /// Action executed cleanly but produced no branch matching the requested host outcome.
    #[error("no matching outcome branch for action '{action}'")]
    NoMatchingOutcome {
        action: String,
    },

    /// Requested `choose`/`sample` witness sequence is not enabled in the current state.
    #[error(
        "requested sample/choose pick {expected_picks:?} is not enabled for action '{action}' in current state"
    )]
    InvalidPick {
        action: String,
        expected_picks: Vec<(u16, u16)>,
    },

    /// Enum variant name lookup failed when selecting a sample/choose witness by name.
    #[error("unknown enum variant '{variant}'")]
    UnknownVariant {
        variant: String,
    },

    /// Runtime contract violation (bounds overflow, assertion, ensures, frame, detour overflow, etc.).
    #[error("contract violation: {0:?}")]
    Violation(RuntimeViolation),

    /// Independent trace replay diverged or could not match a recorded transition label.
    #[error("trace replay failed at step {step}: {detail}")]
    ReplayMismatch {
        step: usize,
        detail: String,
    },

    /// Save JSON syntax, schema, program fingerprint, or checksum error.
    #[error("{0}")]
    InvalidSave(String),

    /// Structural or declared-invariant validation error on a `WorldState`.
    #[error("{0}")]
    StateValidation(String),

    /// Loaded state passed structural and invariant checks, but is unreachable from initial state.
    #[error("save is structurally valid but unreachable from the initial state")]
    UnreachableState,
}

impl RuntimeError {
    /// Returns the underlying [`BlockReason`] when an action or dialogue was blocked.
    pub fn block_reason(&self) -> Option<&BlockReason> {
        match self {
            Self::ActionBlocked { reason, .. } | Self::DialogueBlocked { reason, .. } => {
                Some(reason)
            }
            _ => None,
        }
    }

    /// Returns the underlying [`RuntimeViolation`] if this error is a contract violation.
    pub fn violation(&self) -> Option<&RuntimeViolation> {
        match self {
            Self::Violation(v) => Some(v),
            _ => None,
        }
    }
}

impl From<RuntimeViolation> for RuntimeError {
    fn from(v: RuntimeViolation) -> Self {
        Self::Violation(v)
    }
}
