module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.ProgramOrder.BoundaryPath
public import Vegas.Ledger.ProgramOrder.CompletionDistribution
public import Vegas.Ledger.ProgramOrder.Deviation
public import Vegas.Ledger.ProgramOrder.EventDistribution
public import Vegas.Ledger.ProgramOrder.FirstTurn
public import Vegas.Ledger.ProgramOrder.FirstTurnClient
public import Vegas.Ledger.ProgramOrder.ForeignEvent
public import Vegas.Ledger.ProgramOrder.InitialDecision
public import Vegas.Ledger.ProgramOrder.Prefix
public import Vegas.Ledger.ProgramOrder.PrefixPolicy
public import Vegas.Ledger.ProgramOrder.SeenEvent
public import Vegas.Ledger.ProgramOrder.SoleEvent
public import Vegas.Ledger.ProgramOrder.StoppedPrefix

/-! # Events in program order

One player deviates while events run in program order: the ledger is simulated by the event graph,
one event at a time.
-/
