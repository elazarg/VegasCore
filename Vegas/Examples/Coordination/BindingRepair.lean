module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.OpeningContinuation
public import Vegas.Pending.PeriodicBinding
public import Interaction.ReactiveLegalContinuation

@[expose] public section

/-! # A receiver continuation after arbitrary prior submissions -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime EventGraph OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks

open Classical in
/-- Wait for the final timely callback at the venue reveal, then issue the
certified opening for the slot selected at binding. -/
def finishVenue (who : Player) (serial : Nat) (bit : Bool) : app.Policy := fun _ view =>
  PMF.pure (if LastReady who view then
    ⟨some ⟨⟨.opening (publicationEvent who) (who, .prepared serial) ⟨.bool, bit⟩, none⟩,
      .owned ⟨(who, .prepared serial), ⟨.bool, bit⟩⟩⟩⟩ else ⟨none⟩)

theorem finishVenue_admitted (who : Player) (serial : Nat) (small : serial < 2) (bit : Bool) :
    (raw).Admissible initial horizon scheduler who (finishVenue who serial bit) := by
  intro c trace acting x chosen
  unfold finishVenue at chosen
  obtain rfl := (PMF.mem_support_pure_iff ..).mp chosen
  split
  · rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    apply (bounds.submissions_mem ..).mpr
    have mem : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
      Finset.mem_image_of_mem _ (Finset.mem_univ bit)
    exact ⟨⟨⟨small, mem⟩, trivial⟩, small, mem⟩
  · rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial

private theorem bind_admitted (who : Player) (serial : Nat) (small : serial < 2)
    (bit : Bool) (past : List app.PlayerEntry) (view : app.PlayerView) :
    reactiveBinding rt leaks who (bindingEvent who) .bool (.success bit) serial ∈
      (raw).actions who past view := by
  rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  apply (bounds.submissions_mem ..).mpr
  exact ⟨⟨small, Finset.mem_image_of_mem _ (Finset.mem_univ bit)⟩, trivial⟩

/-- From a represented timely binding callback, either player can secure
the indicated venue by binding the least fresh slot, then using the specified
opening policy. The bound on the clock guarantees the slot fits the raw menu.
The opponent's entire subsequent policy and the owner's earlier traffic are arbitrary. -/
theorem repair_secures_publication (who : Player) (bit : Bool) (n : Nat) (e : app.Execution)
    (atTurn : ((raw).protocol initial horizon scheduler).Trace (some ⟨n, some who, e⟩))
    (ready : e.application.publicView.EventReady (bindingEvent who))
    (active : who ∉ e.application.config.defaulted)
    (fits : e.application.publicView.InclusionFitsDeadline rt (fun _ => 1) (bindingEvent who))
    (capacity : e.application.clock / 2 < 2) :
    ∃ serial < 2, reactiveFreshSlot (e.observe app who).application = some serial ∧
      let bind := reactiveBinding rt leaks who (bindingEvent who) .bool (.success bit) serial
      bind ∈ (raw).actions who (e.logs who) (e.observe app who) ∧
      ∀ (p : Player → app.Policy), (∀ i, (raw).Admissible initial horizon scheduler i (p i)) →
        p who = finishVenue who serial bit → ∀ final ∈
          (app.runRounds scheduler p n (e.respond app who bind)).support,
          final.application.config.outputs (publicationEvent who) =
            some (cast (congrArg EventField.Value (publicationLayout who).symm)
              (.success bit)) := by
  classical
  let c : app.Control := ⟨n, some who, e⟩
  have source := (raw).toRawTrace initial horizon scheduler atTurn
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  have layout : compiled.outputLayout (bindingEvent who) = .binding who .bool := by
    cases who <;> rfl
  have code : cast (congrArg (EventCode compiled.layout) layout)
      (compiled.nodes (bindingEvent who)) = .bind (layout := compiled.layout) who BaseTy.bool := by
    cases who <;> rfl
  obtain ⟨serial, small, selected, secure⟩ :=
    PeriodicService.fresh_binding_secures_value (roster := Equiv.refl Bool) c (initEq ▸ source)
      who rfl (bindingEvent who) .bool bit (sequentialize_solitary _ _) layout code
      active ready fits
  let bind := reactiveBinding rt leaks who (bindingEvent who) .bool (.success bit) serial
  let entry := respondEntry rt leaks e who bind
  let handle : Handle compiled := (who, .prepared serial)
  let P (current : app.Execution) :=
    entry ∈ current.logs who ∧ OpenedAtLast who handle bit current
  have bounded : serial < 2 := small.trans_lt capacity
  have allowed := bind_admitted who serial bounded bit (e.logs who) (e.observe app who)
  refine ⟨serial, bounded, selected, allowed, ?_⟩
  intro p admitted follows final reached
  have legalNext := (raw).trace_respond initial horizon scheduler n e who bind atTurn allowed
  obtain ⟨legal⟩ := legalNext
  have fresh := reactiveFreshSlot_spec _ serial selected
  have prerequisite (view : PublicView compiled) (live : view.EventReady (publicationEvent who)) :
      bindingEvent who ∈ view.observation.completionOrder :=
    live.2 _ (by cases who <;> decide)
  have absent := (e.application.publicView_eventReady _).mp ready |>.1
  have start : P (e.respond app who bind) := by
    have kept : (e.respond app who bind).logs who = e.logs who ++ [entry] := by
      rw [respond_recall, ite_eq_left rfl]; rfl
    refine ⟨kept ▸ List.mem_append_right _ (List.mem_singleton_self _), ?_⟩
    intro old member last
    exfalso
    apply absent
    apply (e.application.config.history_exact _).mp
    rw [kept] at member
    rcases List.mem_append.mp member with prior | just
    · have facts := EventGraphRuntime.legalFacts rt leaks _ horizon scheduler c (initEq ▸ source)
      exact (facts.stable who old prior).1.subset (prerequisite _ last.1)
    · cases List.mem_singleton.mp just
      exact prerequisite _ last.1
  have keep (k : Nat) (current : app.Execution) (i : Player)
      (trace : ((raw).protocol initial horizon scheduler).Trace (some ⟨k, some i, current⟩))
      (prior : P current) (x : app.Action)
      (chosen : x ∈ (p i (current.logs i) (current.observe app i)).support) :
      P (current.respond app i x) := by
    refine ⟨app.respond_recall_mono current i who x prior.1, ?_⟩
    intro old member last
    by_cases seen : old ∈ current.logs who
    · exact prior.2 old seen last
    obtain ⟨rfl, _⟩ := (app.respond_entry_origin current i who x old member).resolve_left seen
    rw [respond_recall, ite_eq_left rfl] at member
    obtain rfl := List.mem_singleton.mp ((List.mem_append.mp member).resolve_left seen)
    let atResponse : app.Control := ⟨k, some who, current⟩
    have here := (raw).toRawTrace initial horizon scheduler trace
    have live : current.application.publicView.EventReady (publicationEvent who) := last.1
    have boundDone := (current.application.config.history_exact _).mp
      (prerequisite current.application.publicView live)
    have sealed := (secure atResponse (initEq ▸ here) prior.1 boundDone).1
    have known := recalled_binding_candidate initial horizon scheduler atResponse here who
      (bindingEvent who) .bool bit serial entry prior.1 fresh rfl
    refine ⟨⟨rfl, live, sealed, known, last.2⟩, ?_⟩
    apply (respondEntry_sends_iff current who x _ (publicationEvent who) rfl live).mpr
    rw [follows] at chosen
    have timed : LastReady who (current.observe app who) := last
    simp only [finishVenue, ite_eq_left timed, PMF.mem_support_pure_iff] at chosen
    subst x
    exact ⟨_, rfl, rfl⟩
  have result := (raw).runRounds_preserves_of_legal_callbacks initial horizon scheduler p admitted
    P keep (by
      intro current next cmd previous moved
      have same := app.environmentStep_recall current next cmd moved
      exact ⟨same ▸ previous.1, fun old member => previous.2 old (same ▸ member)⟩)
    0 n _ final (by simpa only [Nat.zero_add] using legal) start reached
  obtain ⟨finalTrace⟩ := (raw).trace_runRounds_of_admissible initial horizon scheduler p admitted
    0 n _ final (by simpa only [Nat.zero_add] using legal) reached
  let terminal : app.Control := ⟨0, none, final⟩
  have last := (raw).toRawTrace initial horizon scheduler finalTrace
  have installed := (secure terminal (initEq ▸ last) result.1
    (Finset.eq_univ_iff_forall.mp (contract.completes terminal last ⟨rfl, rfl⟩) _)).1
  have known := recalled_binding_candidate initial horizon scheduler terminal last who
    (bindingEvent who) .bool bit serial entry result.1 fresh rfl
  exact publication_of_last_responses terminal last ⟨rfl, rfl⟩ who handle bit installed known
    result.2

end Vegas.Examples.CoordinationService
