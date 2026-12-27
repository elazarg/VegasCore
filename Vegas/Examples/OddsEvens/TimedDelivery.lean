module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Ledger.Audit.TimedDelivery

@[expose] public section

/-! # The opening visibility boundary in Odds–Evens -/

namespace Vegas.Examples.OddsEvens

open Interaction EventGraphRuntime SourceProgram

variable {Recipient : Type}

local notation "oddBinding" => (⟨1, by decide⟩ : compiled.EventId)
local notation "evenOpening" => (⟨2, by decide⟩ : compiled.EventId)
local notation "oddOpening" => (⟨3, by decide⟩ : compiled.EventId)

/-- The payload names one of the two source publication events. -/
def IsOpeningEnvelope (message : Message Player (WitnessedPacket compiled)) : Prop :=
  message.payload.call.event? compiled = some evenOpening ∨
    message.payload.call.event? compiled = some oddOpening

/-- For every recipient and delay law, no token-valid opening envelope can
arrive while Odd's binding is still incomplete. This ranges over actual
legal raw ledger traces, including unilateral deviations. -/
theorem no_valid_delivered_opening_before_odd_binding
    (timeouts : EventTimeouts compiled)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket compiled))
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (control : (application setup timeouts leaks).Control)
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).Trace (some control))
    (delay : Recipient → Message Player (WitnessedPacket compiled) → Nat)
    (recipient : Recipient)
    (unfinished : oddBinding ∉ control.execution.application.config.cut.completed)
    (message : Message Player (WitnessedPacket compiled))
    (seen : message ∈ control.execution.deliveredArchive (application setup timeouts leaks)
      PublicView.clock delay recipient)
    (valid : message.payload.tokenValid = true) : ¬ IsOpeningEnvelope message := by
  have barrier (event : compiled.EventId)
      (named : message.payload.call.event? compiled = some event)
      (prior : oddBinding ∈ compiled.order.predecessors event) : False :=
    unfinished (completed_of_valid_delivered timeouts leaks (initialDistribution setup)
      horizon scheduler control trace delay recipient message seen event named valid oddBinding
      prior)
  rintro (opening | opening)
  · exact barrier evenOpening opening (setup.informationGraph_total _ _ (by decide))
  · exact barrier oddOpening opening (setup.informationGraph_total _ _ (by decide))

/-- Substituting timed delivery at Odd's binding callback cannot add a
token-valid opening to that player's view. -/
theorem no_valid_opening_learned_at_odd_binding
    (timeouts : EventTimeouts compiled)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket compiled))
    (horizon : Nat) (scheduler : (application setup timeouts leaks).Scheduler)
    (control : (application setup timeouts leaks).Control)
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).Trace (some control))
    (delay : Player → Message Player (WitnessedPacket compiled) → Nat)
    (ready : control.execution.application.config.cut.Ready oddBinding)
    (message : Message Player (WitnessedPacket compiled))
    (learned : message ∈ (control.execution.timedActivation (application setup timeouts leaks)
      PublicView.clock delay odd).network.leaked odd)
    (fresh : message ∉ control.execution.network.leaked odd)
    (valid : message.payload.tokenValid = true) : ¬ IsOpeningEnvelope message :=
  no_valid_delivered_opening_before_odd_binding timeouts leaks horizon scheduler control trace
    delay odd ready.1 message
    ((application setup timeouts leaks).mem_archive_of_timedActivation PublicView.clock delay odd
      (initialDistribution setup) horizon scheduler control trace message learned fresh) valid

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
