//! The set automaton of `merc_sabre`.
//!
//! The translated items (`State::derive_transition` and what it calls) are private to
//! `merc_sabre`, so no forwarder can call them; Charon reaches them through
//! `start_from = ["merc_sabre::set_automaton"]` in `Cargo.toml`. This re-export only makes
//! `merc_sabre` a used dependency of this crate, so that Charon can resolve that path.

pub use merc_sabre::SetAutomaton;
