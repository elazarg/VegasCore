module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Service
public import Vegas.Pending.PeriodicLastCallback

@[expose] public section

/-! # Timely publication of either venue on the native periodic ledger -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open EventGraph EventGraphRuntime Interaction OddsEvens OddsEvensService

def publicationEvent (who : Player) : compiled.EventId :=
  ⟨if who then 3 else 2, by cases who <;> decide⟩

theorem publicationLayout (who : Player) :
    compiled.outputLayout (publicationEvent who) = .publication .bool := by cases who <;> rfl

def venueBinding (who : Player) : FieldRef compiled.layout (.binding who .bool) :=
  ⟨.inr ⟨if who then 1 else 0, by cases who <;> decide⟩, by cases who <;> rfl⟩

private def venueChecks (who : Player) : List (GuardCheck compiled.layout .bool) :=
  match cast (congrArg (EventCode compiled.layout) (publicationLayout who))
      (compiled.nodes (publicationEvent who)) with
  | .resolve _ _ _ checks => checks

/-- At every terminal raw history, a timely acceptable opening at the owner's
publication event fixes its Boolean result. The owner and opponent may have sent
arbitrary traffic at any earlier or later callback. -/
theorem timely_publication (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (finished : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (bit : Bool) (candidate : Handle compiled)
    (entry : app.PlayerEntry) (recorded : entry ∈ c.execution.logs who)
    (message : Message Player app.Payload)
    (call : FreshCall OddsEvensService.timeouts leaks who (publicationEvent who)
      (fun _ => 1) entry message)
    (opening : message.payload.call = .opening (publicationEvent who) candidate ⟨.bool, bit⟩) :
    c.execution.application.config.outputs (publicationEvent who) =
      some (cast (congrArg EventField.Value (publicationLayout who).symm) (.success bit)) := by
  have done := contract.completes c trace finished
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  have owned : compiled.actor? (publicationEvent who) = some who := by cases who <;> rfl
  have applied := PeriodicService.accepted_call_of_completed (roster := Equiv.refl Bool) c
    trace who (publicationEvent who) (sequentialize_solitary _ _) owned entry recorded message call
    (Finset.eq_univ_iff_forall.mp done _)
  apply applied.opening_output _ _ _ who _ bit opening (venueBinding who) (venueChecks who)
      (publicationLayout who) (by cases who <;> rfl)
  intro store stored
  unfold EventCode.resolveOutput?
  rw [stored]
  cases who <;> cases bit <;> rfl

/-- At an unfinished venue reveal's last useful callback, surviving settlement
requires the response to send the actual bound value using the associated
handle. This applies to every response in the raw menu, including silence. -/
theorem final_opening_of_survival (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (entry : app.PlayerEntry) (recorded : entry ∈ c.execution.logs who)
    (ready : entry.beforeView.application.publicView.EventReady (publicationEvent who))
    (entered : Nat) (stamp : entry.beforeView.application.publicView.activatedAt
      (publicationEvent who) = some entered)
    (last : entry.beforeView.application.publicView.clock =
      PeriodicService.lastTimelyCycle (entered + 6))
    (active : who ∉ c.execution.application.config.defaulted) :
    ∃ message candidate bit, entry.emitted = some message ∧ message.payload.tokenValid = true ∧
      message.payload.call = .opening (publicationEvent who) candidate ⟨.bool, bit⟩ ∧
      c.execution.application.accepted (venueBinding who).field = some candidate ∧
      (venueBinding who).get? c.execution.application.config.store = some (.success bit) := by
  have done := contract.completes c trace terminal
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  obtain ⟨msg, emitted, named, token, applied⟩ :=
    PeriodicService.last_callback_of_active_completion (roster := Equiv.refl Bool) c trace who
      (publicationEvent who) (by cases who <;> rfl) entry recorded ready entered stamp last
      active (Finset.eq_univ_iff_forall.mp done _)
  obtain ⟨candidate, bit, opening, associated, stored⟩ := applied.opening_of_resolve _ _
    named who .bool (venueBinding who) (venueChecks who) (publicationLayout who)
    (by cases who <;> rfl)
  exact ⟨msg, candidate, bit, emitted, token, opening, associated, stored⟩

end Vegas.Examples.CoordinationService
