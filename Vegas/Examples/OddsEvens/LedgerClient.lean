module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLedgerPolicy
public import Vegas.Examples.OddsEvens.Service
public import Vegas.Pending.ReactiveCanonicalDecision
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

open GameTheory.Math.Probability

/-! # An explicit ledger-reading Odds–Evens client

Even uses a fair commitment. Odd uses a fair commitment unless an authentic
ledger certificate opens Even's accepted handle, in which case Odd chooses
the opposite bit. Both players request their ordinary successful openings.
Canonical service decisions handle packet allocation. Own submission recall
suppresses repeat packets for the same event.
Public default stops the client. All pending observations are erased
before computing decisions, including observations in the player's recall.

The policy is explicit; its full sequential rationality is a separate result.
-/

noncomputable section

namespace Vegas.Examples.OddsEvensLedgerClient

open OddsEvens EventGraphRuntime Interaction GameTheory.Math.Probability

abbrev timeouts := OddsEvensService.timeouts
abbrev app := OddsEvensService.app

abbrev eventId (n : Fin 4) : compiled.EventId := n

/-- Inspect only authenticated certificates for the accepted handle. The call
carrying a certificate can itself have been rejected. -/
def acceptedBit? (view : app.PlayerView) : Option Bool := do
  let accepted ← view.application.publicView.accepted (.inr ⟨0, by decide⟩)
  view.messages.ledger.findSome? fun message => do
    let fact ← message.payload.evidence
    if fact.handle = accepted then fact.raw.as? .bool else none

/-- The second player's source choice after reading the ledger. -/
def oddBitDistribution (view : app.PlayerView) : PMF Bool :=
  match acceptedBit? view with
  | none => uniformLaw Bool
  | some bit => PMF.pure (!bit)

/-- Feed ordinary graph choices to the existing canonical packet client. -/
def ordinaryResponse (who : Player) (past : List app.PlayerEntry)
    (view : app.PlayerView) (event : compiled.EventId) (choice : compiled.Action event) :
    app.Action :=
  (canonicalServiceDecision timeouts) OddsEvensService.leaks who past view event choice

def respond (who : Player) : app.Policy := fun past view =>
  if who ∈ view.application.publicView.observation.defaulted then PMF.pure ⟨none⟩
  else match view.application.publicView.ownTurn? who with
    | none => PMF.pure ⟨none⟩
    | some event =>
        if (eventRecorded timeouts) OddsEvensService.leaks
            past
            event then PMF.pure ⟨none⟩
        else match event with
        | ⟨0, _⟩ => (uniformLaw Bool).map fun bit =>
            ordinaryResponse who past view (eventId 0) (some (PublicationResult.success bit))
        | ⟨1, _⟩ => (oddBitDistribution view).map fun bit =>
            ordinaryResponse who past view (eventId 1) (some (PublicationResult.success bit))
        | ⟨2, _⟩ => PMF.pure (ordinaryResponse who past view (eventId 2) true)
        | ⟨3, _⟩ => PMF.pure (ordinaryResponse who past view (eventId 3) true)

/-- A complete action law using ledger data and the player's own private state. -/
def policy (who : Player) : app.Policy := app.ledgerPolicy (respond who)

end Vegas.Examples.OddsEvensLedgerClient
