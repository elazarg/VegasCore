module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.Service
public import Vegas.Pending.PeriodicLastCallback
public import Vegas.Pending.PairedPublication

@[expose] public section

/-! # Timely publication of either venue on the native periodic ledger -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open EventGraph EventGraphRuntime Interaction OddsEvens OddsEvensService

def publicationEvent (who : Player) : compiled.EventId :=
  ⟨if who then 3 else 2, by cases who <;> decide⟩

theorem publicationLayout (who : Player) :
    compiled.outputLayout (publicationEvent who) = .publication .bool := by cases who <;> rfl

def bindingEvent (who : Player) : compiled.EventId :=
  ⟨if who then 1 else 0, by cases who <;> decide⟩

def venueBinding (who : Player) : FieldRef compiled.layout (.binding who .bool) :=
  ⟨.inr (bindingEvent who), by cases who <;> rfl⟩

def venueChecks (who : Player) : List (GuardCheck compiled.layout .bool) :=
  match cast (congrArg (EventCode compiled.layout) (publicationLayout who))
      (compiled.nodes (publicationEvent who)) with
  | .resolve _ _ _ checks => checks

theorem publicationCode (who : Player) :
    cast (congrArg (EventCode compiled.layout) (publicationLayout who))
      (compiled.nodes (publicationEvent who)) = EventCode.resolve (layout := compiled.layout) who
        BaseTy.bool (venueBinding who)
        (venueChecks who) := by cases who <;> rfl

/-- A successful publication precludes default by its owner in every raw
history of the two-venue program. -/
theorem active_of_publication (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (who : Player) (bit : Bool)
    (published : c.execution.application.config.outputs (publicationEvent who) =
      some (cast (congrArg EventField.Value (publicationLayout who).symm) (.success bit))) :
    who ∉ c.execution.application.config.defaulted := by
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  apply active_of_paired_publication (timeouts := OddsEvensService.timeouts) (leaks := leaks)
    c trace who (bindingEvent who) (publicationEvent who) _ .bool (venueBinding who) rfl
    (venueChecks who) (publicationLayout who) (publicationCode who) bit
  · cases who <;> exact published
  · intro event owned
    fin_cases event <;> cases who <;>
      first | exact Or.inl rfl | exact Or.inr rfl | cases owned

/-- At every terminal raw history, a timely acceptable opening at the owner's
publication event fixes its Boolean result. The owner and opponent may have sent
arbitrary traffic at any earlier or later callback. -/
theorem timely_publication (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (finished : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (bit : Bool) (candidate : Handle compiled)
    (entry : app.PlayerEntry) (recorded : entry ∈ c.execution.logs who)
    (message : Message Player app.Payload)
    (call : TimelyCall (timeouts := OddsEvensService.timeouts) (leaks := leaks) who
      (publicationEvent who) (fun _ => 1) entry message)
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
      (publicationLayout who) (publicationCode who)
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

/-- The final timely response at an openable venue is decisive. The owner's
survival is equivalent to its sending the right call with the readiness token.
The wire evidence and all later policies are arbitrary. -/
theorem survives_iff_final_opening (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (candidate : Handle compiled) (bit : Bool) (owned : candidate.1 = who)
    (entry : app.PlayerEntry) (recorded : entry ∈ c.execution.logs who)
    (ready : entry.beforeView.application.publicView.EventReady (publicationEvent who))
    (associated : entry.beforeView.application.publicView.accepted (venueBinding who).field =
      some candidate)
    (known : entry.beforeView.application.candidates candidate.2 = .openable ⟨.bool, bit⟩)
    (entered : Nat) (stamp : entry.beforeView.application.publicView.activatedAt
      (publicationEvent who) = some entered)
    (last : entry.beforeView.application.publicView.clock =
      PeriodicService.lastTimelyCycle (entered + 6)) :
    who ∉ c.execution.application.config.defaulted ↔
      ∃ message, entry.emitted = some message ∧
        message.payload.call = .opening (publicationEvent who) candidate ⟨.bool, bit⟩ ∧
        message.payload.token = some ⟨publicationEvent who⟩ := by
  constructor
  · intro active
    obtain ⟨msg, other, value, emitted, valid, call, installed, stored⟩ :=
      final_opening_of_survival c trace terminal who entry recorded ready entered stamp last active
    have kept := recalled_handle initial horizon scheduler c trace who entry recorded
      (venueBinding who).field candidate associated
    obtain rfl := Option.some.inj (installed.symm.trans kept)
    have authentic := recalled_opening_fact initial horizon scheduler c trace who entry recorded
      ⟨other, ⟨.bool, bit⟩⟩ owned known
    have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
        (State.initial (graph := compiled)) :=
      serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
    rw [initEq] at trace
    have facts := EventGraphRuntime.legalFacts OddsEvensService.timeouts leaks _ horizon scheduler
      c trace
    have fixed := facts.binding.opening_stored (venueBinding who) other bit installed authentic
    obtain rfl := PublicationResult.success.inj (Option.some.inj (stored.symm.trans fixed))
    obtain ⟨event, named, token⟩ := (WitnessedPacket.tokenValid_iff _).mp valid
    rw [call] at named
    exact ⟨msg, emitted, call, Option.some.inj named ▸ token⟩
  · rintro ⟨msg, emitted, call, token⟩
    have mem : msg ∈ app.outputs (c.execution.logs who) := List.mem_filterMap.mpr
      ⟨entry, recorded, emitted⟩
    rw [← app.history_inputRecall initial horizon scheduler trace who] at mem
    have authored : msg.sender = who := by simpa using (List.mem_filter.mp mem).2
    have fits : entry.beforeView.application.publicView.InclusionFitsDeadline
        OddsEvensService.timeouts (fun _ => 1) (publicationEvent who) := by
      unfold PublicView.InclusionFitsDeadline
      rw [stamp, last]
      change PeriodicService.lastTimelyCycle (entered + 6) - entered + 1 < 6
      unfold PeriodicService.lastTimelyCycle
      omega
    apply active_of_publication c trace who bit
    apply timely_publication c trace terminal who bit candidate entry recorded msg _ call
    exact TimelyCall.of_opening emitted authored ready fits candidate .bool bit (venueBinding who)
      (venueChecks who) (publicationLayout who) (publicationCode who) call token owned
      associated known

end Vegas.Examples.CoordinationService
