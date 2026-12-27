module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Canonical.Step
public import Vegas.EventGraph.Canonical.Distribution
public import Vegas.EventGraph.Canonical.Normalization
public import Vegas.EventGraph.Canonical.PolicyCongruence
public import Vegas.EventGraph.Canonical.PolicyPatch
public import Vegas.EventGraph.Canonical.NumericStep
public import Vegas.EventGraph.Canonical.PrefixRestriction
public import Vegas.EventGraph.Canonical.PrefixConfiguration
public import Vegas.EventGraph.Canonical.SeenCompletion
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.EventGraph.Canonical.RankedConfig
public import Vegas.EventGraph.Canonical.RecordedReplay
public import Vegas.EventGraph.Canonical.Blocks
public import Vegas.EventGraph.Canonical.RevealRuns

/-! # Runs in program order

The run that completes the events in the order of the program, and how to read a prefix, an event
or a block of it.
-/
