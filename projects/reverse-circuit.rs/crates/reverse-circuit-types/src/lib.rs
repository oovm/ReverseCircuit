//! Stable identifiers shared by the ReverseCircuit language boundaries.

/// A finite truth-table row identified by its input assignment.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Observation {
    /// Encoded input assignment.
    pub input: u8,
    /// Observed output when the cell is known.
    pub output: Option<bool>,
}
