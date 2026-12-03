module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactivePublication
public import Interaction.ReactivePolicyInvariant
public import Interaction.ReactiveReceipts
public import Interaction.ReactiveMessageReadout
public import GameTheory.Math.Probability.Bounds
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # Passive observation by a watcher

A watcher is activated, samples pending packets with the passive observation
rule, and transmits nothing. What it observes stays in its private knowledge;
it reaches settlement as the watcher's report, which carries the signed packets
themselves. The service includes nothing on the watcher's behalf.

An observed packet stays observed under every later response and command, so a
sampling bound at one activation is a lower bound on the packet being in the
watcher's report at every later state.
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
