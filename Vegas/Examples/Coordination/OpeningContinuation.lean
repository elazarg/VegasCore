module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.FinalDecision
public import Vegas.Pending.PeriodicExpiryRecall

@[expose] public section

/-! # Publication after a protected final response by either venue player -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime EventGraph GameTheory GameTheory.Protocol GameTheory.Enforcement
  OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
theorem venue_checks_succeed : SuccessfulOpeningChecks compiled := by
  intro event who payload ref checks kind code value store stored
  have node := nodeView_eq_resolve kind code
  fin_cases event
  · cases kind
  · cases kind
  · have identified := (nodeView_eq_resolve (publicationLayout false)
        (publicationCode false)).symm.trans node
    cases identified
    unfold EventCode.resolveOutput?
    rw [stored]
    cases value <;> rfl
  · have identified := (nodeView_eq_resolve (publicationLayout true)
        (publicationCode true)).symm.trans node
    cases identified
    unfold EventCode.resolveOutput?
    rw [stored]
    cases value <;> rfl

def LastReady (who : Player) (view : app.PlayerView) : Prop :=
  view.application.publicView.EventReady (publicationEvent who) ∧
  ∃ entered, view.application.publicView.activatedAt (publicationEvent who) = some entered ∧
    view.application.publicView.clock = PeriodicService.lastTimelyCycle (entered + 6)

/-- The recorded last useful replies opened the identified venue with the
correct native packet whenever that publication was still ready. -/
def OpenedAtLast (who : Player) (handle : Handle compiled) (bit : Bool)
    (e : app.Execution) : Prop :=
  ∀ entry ∈ e.logs who, LastReady who entry.beforeView →
    FinalOpening who handle bit entry.beforeView ∧
      ∃ msg, entry.emitted = some msg ∧
        msg.payload.call = .opening (publicationEvent who) handle ⟨.bool, bit⟩ ∧
        msg.payload.token = some ⟨publicationEvent who⟩

/-- At another callback with the reveal still ready, no successful final
response can already appear in the owner's recall. The prior packet would
have settled before this callback. -/
theorem OpenedAtLast.no_prior (who : Player) (handle : Handle compiled) (bit : Bool)
    (c : app.Control) (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (acting : c.actor = some who) (opened : OpenedAtLast who handle bit c.execution)
    (ready : c.execution.application.publicView.EventReady (publicationEvent who))
    (entry : app.PlayerEntry) (member : entry ∈ c.execution.logs who)
    (last : LastReady who entry.beforeView) : False := by
  obtain ⟨origin, msg, sent, packet, tag⟩ := opened entry member last
  have input : msg ∈ app.outputs (c.execution.logs who) :=
    List.mem_filterMap.mpr ⟨entry, member, sent⟩
  rw [← app.history_inputRecall initial horizon scheduler trace who] at input
  have authored : msg.sender = who := by simpa using (List.mem_filter.mp input).2
  obtain ⟨entered, stamp, clock⟩ := last.2
  have fits : entry.beforeView.application.publicView.InclusionFitsDeadline rt
      (fun _ => 1) (publicationEvent who) := by
    unfold PublicView.InclusionFitsDeadline
    rw [stamp, clock]
    change PeriodicService.lastTimelyCycle (entered + 6) - entered + 1 < 6
    unfold PeriodicService.lastTimelyCycle
    omega
  have call := TimelyCall.of_opening (timeouts := rt) (leaks := leaks) sent authored last.1 fits
    handle .bool bit (venueBinding who) (venueChecks who) (publicationLayout who)
    (publicationCode who) packet tag origin.owned origin.associated origin.known
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  have settled := PeriodicService.accepted_call_at_owner_callback (roster := Equiv.refl Bool)
    c (initEq ▸ trace) who acting (publicationEvent who) (sequentialize_solitary _ _)
    (by cases who <;> rfl) entry member msg call
  exact ((c.execution.application.publicView_eventReady _).mp ready).1 settled.2

/-- The paired binding and the last useful opening rule preclude default,
including when the opponent defaulted earlier. -/
theorem active_of_last_responses (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (handle : Handle compiled) (bit : Bool)
    (associated : c.execution.application.accepted (venueBinding who).field = some handle)
    (opened : OpenedAtLast who handle bit c.execution) :
    who ∉ c.execution.application.config.defaulted := by
  intro inactive
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  obtain ⟨event, owned, failed, entry, member, ready, entered, stamp, time⟩ :=
    PeriodicService.expiry_response_of_default (roster := Equiv.refl Bool) venue_checks_succeed
      c (initEq ▸ trace) who inactive
  have events : event = bindingEvent who ∨ event = publicationEvent who := by
    cases who <;> fin_cases event <;> first | exact Or.inl rfl | exact Or.inr rfl | cases owned
  rcases events with rfl | rfl
  · rcases failed with missed | failed
    · have clear := c.execution.application.publicView.missedBinding_of_accepted
        (bindingEvent who) handle associated
      cases clear.symm.trans missed
    · cases who <;> exact Bool.noConfusion failed
  · obtain ⟨opens, sent⟩ := opened entry member ⟨ready, entered, stamp, time⟩
    exact (survives_iff_final_opening c trace terminal who handle bit opens.owned entry member
      ready opens.associated opens.known entered stamp time).mpr sent inactive

/-- If a player binds the indicated openable candidate and sends its last
useful reveal, the native publication at completion has that exact value. -/
theorem publication_of_last_responses (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (who : Player) (handle : Handle compiled) (bit : Bool)
    (associated : c.execution.application.accepted (venueBinding who).field = some handle)
    (authentic : c.execution.application.candidates.lookup handle = .openable ⟨.bool, bit⟩)
    (opened : OpenedAtLast who handle bit c.execution) :
    c.execution.application.config.outputs (publicationEvent who) =
      some (cast (congrArg EventField.Value (publicationLayout who).symm) (.success bit)) := by
  have active := active_of_last_responses c trace terminal who handle bit associated opened
  have done := Finset.eq_univ_iff_forall.mp (contract.completes c trace terminal)
    (publicationEvent who)
  have available := (c.execution.application.config.output_available _).mpr done
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  obtain ⟨_, _, valid⟩ := reactive_history_invariant rt leaks _ horizon scheduler trace
  have facts := EventGraphRuntime.legalFacts rt leaks _ horizon scheduler c trace
  obtain ⟨output, stored⟩ := Option.isSome_iff_exists.mp available
  let kind := publicationLayout who
  generalize eq : cast (congrArg EventField.Value kind) output = value
  have typed : output = cast (congrArg EventField.Value kind.symm) value := by
    rw [← eq]; simp
  subst output
  cases value with
  | failure =>
    exfalso
    apply active
    apply (ExclusionEvidence.history_defaulted_iff rt leaks _ horizon scheduler trace who).mpr
    refine ⟨publicationEvent who, by cases who <;> rfl, Or.inr ?_⟩
    rw [State.publicationFailed, nodeView_eq_resolve kind (publicationCode who), stored]
    simp
  | success value =>
    have actual := valid.reachable.publication_binding (publicationEvent who) who .bool
      (venueBinding who) (venueChecks who) kind (publicationCode who) value (by
        cases who <;> exact stored)
    have fixed := facts.binding.opening_stored (venueBinding who) handle bit associated authentic
    cases PublicationResult.success.inj (Option.some.inj (actual.symm.trans fixed))
    exact stored

end Vegas.Examples.CoordinationService
