module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Beliefs
public import Vegas.Examples.DroppedOpening.Decisions
public import Vegas.Examples.DroppedOpening.Histories
public import Vegas.Examples.DroppedOpening.Ledger
public import Vegas.Examples.DroppedOpening.LostDecisions
public import Vegas.Examples.DroppedOpening.Program
public import Vegas.Examples.DroppedOpening.Steps

/-! # A program that loses decisions

A compiled program for which one condition of the preservation theorem fails: a payoff depends on
what a player that has left knew. If a late packet is included with a chance that is neither zero
nor one, no sequential equilibrium on the ledger keeps the decisions and beliefs of one of the
program.
-/
