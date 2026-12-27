module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Trace.RoundReachability
public import Interaction.Trace.RawRoundTrace
public import Interaction.Trace.RoundTrace
public import Interaction.Trace.RoundPaths
public import Interaction.Trace.AnchoredTrace
public import Interaction.Trace.ContinuationCongruence
public import Interaction.Trace.LegalContinuation
public import Interaction.Trace.PrefixInvariant
public import Interaction.Trace.Stopping
public import Interaction.Trace.MixtureRounds
public import Interaction.Trace.StoppedRecovery

/-! # Histories and runs

A supported run is a legal history, and every legal history is reached by a run. Runs can be
stopped and continued.
-/
