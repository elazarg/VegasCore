module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Coordination.Disclosure
public import VegasExamples.Coordination.Ledger
public import VegasExamples.Coordination.MatchingClient
public import VegasExamples.Coordination.Opening
public import VegasExamples.Coordination.Settlement
public import VegasExamples.Coordination.FinalDecision
public import VegasExamples.Coordination.SenderContinuation
public import VegasExamples.Coordination.BindingRepair
public import VegasExamples.Coordination.MismatchIncentive
public import VegasExamples.Coordination.ReceiverOptimality
public import VegasExamples.Coordination.CertificateExposure
public import VegasExamples.Coordination.ForcedDisclosure
public import VegasExamples.Coordination.ReceiverActivation
public import VegasExamples.Coordination.DepositBound
public import VegasExamples.Coordination.RareOpera
public import VegasExamples.Coordination.RareOperaDeposit
public import VegasExamples.Coordination.CoverageBudget
public import VegasExamples.Coordination.CompilerBudget

/-! # Coordination

Two players want to choose the same place, but each prefers a different one. The files compute the
deposit that the ledger needs, and what a certified opening reveals.
-/
