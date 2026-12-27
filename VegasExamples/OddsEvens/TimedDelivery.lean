module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.Setup
public import Vegas.Ledger.Audit.TimedDelivery

@[expose] public section

/-! # The opening visibility boundary in Odds–Evens -/

namespace Vegas.Examples.OddsEvens

open Interaction Ledger SourceProgram

variable {Recipient : Type}

local notation "oddBinding" => (⟨1, by decide⟩ : compiled.EventId)
local notation "evenOpening" => (⟨2, by decide⟩ : compiled.EventId)
local notation "oddOpening" => (⟨3, by decide⟩ : compiled.EventId)

/-- The payload names one of the two source publication events. -/
def IsOpeningEnvelope (message : Message Player (EnvelopeContent compiled)) : Prop :=
  message.payload.packet.event? compiled = some evenOpening ∨
    message.payload.packet.event? compiled = some oddOpening

/-- For every recipient and delay law, no credential-valid opening envelope can
arrive while Odd's binding is still incomplete. This ranges over actual
legal raw ledger traces, including unilateral deviations. -/
theorem no_valid_delivered_opening_before_odd_binding
    (deadlines : EventDeadlines compiled)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent compiled))
    (horizon : Nat) (builder : (application setup deadlines leaks).Builder)
    (control : (application setup deadlines leaks).Control)
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup)
      horizon builder).Trace (some control))
    (delay : Recipient → Message Player (EnvelopeContent compiled) → Nat)
    (recipient : Recipient)
    (unfinished : oddBinding ∉ control.execution.application.config.cut.completed)
    (message : Message Player (EnvelopeContent compiled))
    (seen : message ∈ control.execution.deliveredArchive (application setup deadlines leaks)
      PublicView.clock delay recipient)
    (valid : message.payload.credentialValid = true) : ¬ IsOpeningEnvelope message := by
  have barrier (event : compiled.EventId)
      (named : message.payload.packet.event? compiled = some event)
      (prior : oddBinding ∈ compiled.order.predecessors event) : False :=
    unfinished (completed_of_valid_delivered deadlines leaks (initialDistribution setup)
      horizon builder control trace delay recipient message seen event named valid oddBinding
      prior)
  rintro (opening | opening)
  · exact barrier evenOpening opening (setup.programOrderGraph_total _ _ (by decide))
  · exact barrier oddOpening opening (setup.programOrderGraph_total _ _ (by decide))

/-- Substituting timed delivery at Odd's binding activation cannot add a
credential-valid opening to that player's view. -/
theorem no_valid_opening_learned_at_odd_binding
    (deadlines : EventDeadlines compiled)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent compiled))
    (horizon : Nat) (builder : (application setup deadlines leaks).Builder)
    (control : (application setup deadlines leaks).Control)
    (trace : ((application setup deadlines leaks).protocol (initialDistribution setup)
      horizon builder).Trace (some control))
    (delay : Player → Message Player (EnvelopeContent compiled) → Nat)
    (ready : control.execution.application.config.cut.Ready oddBinding)
    (message : Message Player (EnvelopeContent compiled))
    (learned : message ∈ (control.execution.timedActivation (application setup deadlines leaks)
      PublicView.clock delay odd).network.leaked odd)
    (fresh : message ∉ control.execution.network.leaked odd)
    (valid : message.payload.credentialValid = true) : ¬ IsOpeningEnvelope message :=
  no_valid_delivered_opening_before_odd_binding deadlines leaks horizon builder control trace
    delay odd ready.1 message
    ((application setup deadlines leaks).mem_archive_of_timedActivation PublicView.clock delay odd
      (initialDistribution setup) horizon builder control trace message learned fresh) valid

/-- After a bit has been bound, opening it successfully pays strictly more
than failing to open. The other player's publication can respond differently
in the two continuations. -/
theorem successful_opening_strictly_improves (who : Player) (bit : Bool)
    (afterOpening afterFailure : PublicationResult Bool) :
    (if who = even then cash .failure afterFailure who
      else cash afterFailure .failure who) <
      (if who = even then cash (.success bit) afterOpening who
        else cash afterOpening (.success bit) who) := by
  cases who <;> cases bit <;> cases afterOpening <;> cases afterFailure <;> decide +revert

end Vegas.Examples.OddsEvens
