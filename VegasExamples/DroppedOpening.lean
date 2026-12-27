module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.DroppedOpening.Beliefs
public import VegasExamples.DroppedOpening.Decisions
public import VegasExamples.DroppedOpening.ExpiredOpening
public import VegasExamples.DroppedOpening.Histories
public import VegasExamples.DroppedOpening.Ledger
public import VegasExamples.DroppedOpening.LostDecisions
public import VegasExamples.DroppedOpening.Program
public import VegasExamples.DroppedOpening.Steps

/-! # A program that loses decisions

A compiled program for which one condition of the preservation theorem fails: a payoff depends on
what a player that has left knew. If a late packet is included with a chance that is neither zero
nor one, no sequential equilibrium on the ledger keeps the decisions and beliefs of one of the
program.

With other payoffs the same ledger shows that after a failure a client may have to read more than
the program (`Vegas.Examples.DroppedOpening.answer_reads_expired_opening`).
-/
