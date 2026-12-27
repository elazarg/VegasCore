module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Prefix.Policy
public import Vegas.EventGraph.Prefix.Replay
public import Vegas.EventGraph.Prefix.Canonical
public import Vegas.EventGraph.Prefix.Deviation
public import Vegas.EventGraph.Prefix.BindingChain
public import Vegas.EventGraph.Prefix.BindingObservation
public import Vegas.EventGraph.Prefix.Nash

/-! # Policies that see an earlier prefix

With concurrent events a player may see more than the program shows. A prefix policy uses only
what the program shows, and it stays an equilibrium.
-/
