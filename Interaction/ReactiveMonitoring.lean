module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactivePublication
public import Interaction.ReactivePolicyInvariant
public import Interaction.MessageNetwork
public import Interaction.ReactiveReceipts
public import Interaction.ReactiveMessageReadout
public import GameTheory.Math.Probability.Bounds
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Receipts persist

A receipt recorded in an execution stays recorded under every later response and command.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Receipt evidence persists under every subsequent raw response and command. -/
theorem receipt_policyInvariant (players : Principal → app.Policy)
    (receipt : MessageId Principal × Bool) :
    app.PolicyInvariant players (fun execution => receipt ∈ execution.receipts) where
  respond execution who action present _ := by
    rw [app.respond_receipts]
    exact present
  environment execution next command present reached :=
    (app.environmentStep_receipts_prefix execution next command reached).subset present

end Interaction.ReactiveApplication
