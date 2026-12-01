module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerTimingPreference
public import Interaction.ReactiveAnchoredTrace

@[expose] public section

/-! # The sender's off-path first late decision on the native ledger -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability
  GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private def firstLateIdle (bit : Bool) (label : Fin 3) : app.Execution :=
  let e := protectedSilent bit label
  let w := recorded e .wait e.application
  recorded w (.application .advanceClock) {w.application with clock := w.application.clock + 1}

private theorem silent_prefix (q : Chance) (p : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (quiet : p alice [] ((initialExecution bit label).observe app alice) = PMF.pure ⟨none⟩) :
    app.runRounds (scheduler q) p 3 (initialExecution bit label) =
      PMF.pure (firstLateIdle bit label) := by
  let s := initialExecution bit label
  let active := recorded s (.activate alice) s.application
  let e := protectedSilent bit label
  let w := recorded e .wait e.application
  have start : app.round (scheduler q) p s = PMF.pure e := by
    rw [fixed_round q p s active 0 (.activate alice) rfl rfl (recorded_activation s)]
    change (p alice [] ((initialExecution bit label).observe app alice)).map _ = _
    rw [quiet, PMF.pure_map]
    rfl
  have wait : app.round (scheduler q) p e = PMF.pure w :=
    fixed_round q p e w 1 .wait rfl rfl (recorded_wait e)
  have tick : app.round (scheduler q) p w = PMF.pure (firstLateIdle bit label) :=
    fixed_round q p w _ 2 (.application .advanceClock) rfl rfl (recorded_clock w rfl)
  change app.runRounds (scheduler q) p 3 s = _
  rw [ReactiveApplication.runRounds, start, PMF.pure_bind, ReactiveApplication.runRounds, wait,
    PMF.pure_bind, ReactiveApplication.runRounds, tick, PMF.pure_bind]
  rfl

/-- The sender remembers her protected silence and sees the exact initial private draw. -/
def firstLateRecord (bit : Bool) (label : Fin 3) :=
  let e := firstLateDecision bit label
  some (e.logs alice, e.observe app alice)

private theorem draw_injective {b v : Bool} {i j : Fin 3}
    (view : (firstLateDecision b i).observe app alice = (firstLateDecision v j).observe app alice) :
    b = v ∧ i = j := by
  have bit := congrArg (fun x : app.PlayerView =>
    x.application.observation.store (.inl aliceInput)) view
  change some (.success b : PublicationResult Bool) = some (.success v) at bit
  have label := congrArg (fun x : app.PlayerView =>
    x.application.observation.store (.inl labelInput)) view
  change some (labelValue i) = some (labelValue j) at label
  exact ⟨PublicationResult.success.inj (Option.some.inj bit),
    Fin.ext (by
      have eq := congrArg Subtype.val (Option.some.inj label)
      change (i.val : ℤ) = (j.val : ℤ) at eq
      exact_mod_cast eq)⟩

private theorem idle_from_recall (q : Chance) (e : app.Execution)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some ⟨23, none, e⟩))
    (bit : Bool) (label : Fin 3)
    (logged : e.logs alice = (firstLateDecision bit label).logs alice) :
    ∃ b l, e = firstLateIdle b l := by
  classical
  let fallback : Player → app.Policy := fun _ _ _ => PMF.pure ⟨none⟩
  let p := ReactiveApplication.anchoredPolicy e fallback
  have reached := (app.mem_roundsFrom_anchoredPolicy_of_trace initial horizon (scheduler q)
    fallback trace).2
  change e ∈ (initial.bind fun s => app.runRounds (scheduler q) p 3
    (ReactiveApplication.Execution.initial app s)).support at reached
  obtain ⟨s, init, reached⟩ := (PMF.mem_support_bind_iff ..).1 reached
  obtain ⟨src, valid, rfl⟩ := (PMF.mem_support_map_iff ..).1 init
  obtain ⟨b, l, rfl⟩ := (initialDistribution_support _).1 valid
  have quiet : p alice [] ((initialExecution b l).observe app alice) = PMF.pure ⟨none⟩ := by
    unfold p ReactiveApplication.anchoredPolicy
    rw [logged]
    change (if _ then PMF.pure (⟨none⟩ : app.Action) else PMF.pure (⟨none⟩ : app.Action)) = _
    exact ite_self ..
  change e ∈ (app.runRounds (scheduler q) p 3 (initialExecution b l)).support at reached
  rw [silent_prefix q p b l quiet] at reached
  exact ⟨b, l, (PMF.mem_support_pure_iff ..).1 reached⟩

private theorem activated_after_silence (q : Chance) {s : app.ProtocolState}
    (trace : (menu.protocol initial horizon (scheduler q)).Trace s) (e : app.Execution)
    (atTurn : s = some ⟨22, some alice, e⟩) (bit : Bool) (label : Fin 3)
    (logged : e.logs alice = (firstLateDecision bit label).logs alice)
    (view : e.observe app alice = (firstLateDecision bit label).observe app alice) :
    e = firstLateDecision bit label := by
  match s, trace, atTurn with
  | _, .start, imp => cases imp
  | _, .extend (source := state) past joint _ reached, eq =>
    subst eq
    obtain ⟨before, origin, _, logs⟩ := app.transition_decision_predecessor initial horizon
      (scheduler q) joint reached
    subst origin
    obtain ⟨b, l, rfl⟩ := idle_from_recall q before (menu.toRawTrace _ _ _ past)
      bit label ((congrFun logs alice).trans logged)
    let start := firstLateIdle b l
    have selected : scheduler q start.environmentRecall (start.observeEnvironment app) =
        PMF.pure (.activate alice) := rfl
    change _ ∈ ((scheduler q start.environmentRecall _).bind _).support at reached
    rw [selected, PMF.pure_bind, recorded_activation, PMF.pure_map] at reached
    have hit := (PMF.mem_support_pure_iff ..).1 reached
    cases hit
    obtain ⟨rfl, rfl⟩ := draw_injective view
    rfl

/-- Every history compatible with this off-path private decision has the same complete
physical control. Its continuation law is therefore independent of how the assessment
distributes belief among raw protocol histories. -/
theorem first_late_history_state (q : Chance) (bit : Bool) (label : Fin 3)
    (site : (model q).InformationSite alice) (info : site.1 = firstLateRecord bit label)
    (h : (model q).InformationHistory alice site.1) :
    h.1.state = some ⟨22, some alice, firstLateDecision bit label⟩ := by
  have active := InformationModel.InformationSite.active _ site h
  obtain ⟨ctrl, state, actor⟩ := app.control_of_active initial horizon (scheduler q)
    (menu.toRawHistory _ _ _ h.1) alice active
  change h.1.state = some ctrl at state
  have raw := state ▸ menu.toRawTrace initial horizon (scheduler q) h.1.trace
  have observed := h.2.trans info
  change (menu.signals _ _ _).infoOf alice h.1.trace = _ at observed
  rw [menu.info, state, ReactiveApplication.observe, ite_eq_left actor] at observed
  have equal := Option.some.inj observed
  have logged := congrArg Prod.fst equal
  have view := congrArg Prod.snd equal
  change ctrl.execution.observe app alice = (firstLateDecision bit label).observe app alice at view
  have clock := congrArg (fun x : app.PlayerView => x.application.publicView.clock) view
  change ctrl.execution.application.clock = 1 at clock
  have position : ctrl.execution.environmentRecall.length = 4 := by
    have time := clock_history q ctrl raw
    change ctrl.execution.application.clock =
      clockAt ctrl.execution.environmentRecall.length at time
    rw [clock] at time
    rcases active_cursor q ctrl raw alice actor with ⟨_, pos⟩ | ⟨imp, _⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at pos
      rcases pos with pos | pos | pos
      · rw [pos] at time; exact ((by decide : (1 : Nat) ≠ clockAt 1) time).elim
      · exact pos
      · rw [pos] at time; exact ((by decide : (1 : Nat) ≠ clockAt 8) time).elim
    · exact ((by decide : alice ≠ bob) imp).elim
  have budget := command_budget q ctrl raw
  change ctrl.remaining + ctrl.execution.environmentRecall.length = 26 at budget
  have remaining : ctrl.remaining = 22 := by omega
  have turn : h.1.state = some ⟨22, some alice, ctrl.execution⟩ :=
    state.trans (by rw [← remaining, ← actor])
  rw [turn, activated_after_silence q h.1.trace ctrl.execution turn bit label logged view]

theorem first_late_site (q : Chance) (bit : Bool) (label : Fin 3) :
    ∃ site : (model q).InformationSite alice, site.1 = firstLateRecord bit label := by
  let start := initialExecution bit label
  let e := firstLateIdle bit label
  let p := latePlayers bit 0
  obtain ⟨began⟩ := menu.trace_initial initial horizon (scheduler q) _
    (initialPhysical_supported bit label)
  have visited : e ∈ (app.runRounds (scheduler q) p 3 start).support := by
    rw [silent_prefix q p bit label (by rfl)]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  obtain ⟨idle⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) p
    (latePlayers_admissible q bit 0) 23 3 start e began visited
  have selected : scheduler q e.environmentRecall (e.observeEnvironment app) =
      PMF.pure (.activate alice) := rfl
  obtain ⟨trace⟩ := menu.trace_environment initial horizon (scheduler q) 22 e
    (firstLateDecision bit label) (.activate alice) idle
    (by rw [selected]; simp)
    (by rw [recorded_activation]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  let h : (menu.protocol initial horizon (scheduler q)).History := ⟨_, trace⟩
  obtain ⟨site, seen⟩ := (model q).exists_informationSite_of_active alice h
    (by change ¬ ((22 : Nat) = 0 ∧ _); simp) rfl
  exact ⟨site, seen.trans (menu.info initial horizon (scheduler q) alice trace)⟩

theorem early_rounds_after_send (q : Chance) (p : Player → app.Policy)
    (bit : Bool) (label : Fin 3) (count : Nat) :
    app.runRounds (scheduler q) (Function.update p alice (latePlayers bit 0 alice)) count
        (beforeBob bit label 0) =
      app.runRounds (scheduler q) (Function.update p alice app.silentPolicy) count
        (beforeBob bit label 0) := by
  let early := Function.update p alice (latePlayers bit 0 alice)
  let acted (e : app.Execution) : Prop := 2 ≤ (e.logs alice).length
  have keep : app.PolicyInvariant early acted := by
    constructor
    · intro e i x valid _
      change 2 ≤ ((e.respond app i x).logs alice).length
      rw [app.respond_recall_length]
      exact Nat.le_add_right_of_le valid
    · intro e next cmd valid moved
      change 2 ≤ (next.logs alice).length
      rw [app.environmentStep_recall e next cmd moved]
      exact valid
  apply keep.runRounds_congr
  · intro e valid i
    by_cases focal : i = alice
    · subst i
      change 2 ≤ (e.logs alice).length at valid
      simp [early, latePlayers, show (e.logs alice).length ≠ 1 by omega]
    · simp [early, Function.update_of_ne focal]
  · exact le_rfl

/-- The first-timing deviation's value is the value of silence following its
authentic send, with the original receiver playing from the resulting state. -/
theorem early_timing_value (q : Chance) (p : Player → app.Policy) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (bit : Bool) (label : Fin 3) :
    timingValue q p reward forfeit deposit bit label 0 =
      expect (app.runRounds (scheduler q) (Function.update p alice app.silentPolicy) 22
        (beforeBob bit label 0))
        (fun e => payoff reward forfeit deposit (app.finished e) alice) := by
  let early := Function.update p alice (latePlayers bit 0 alice)
  have quiet : early alice [] ((initialExecution bit label).observe app alice) =
      PMF.pure ⟨none⟩ := by
    simp [early, latePlayers]
  have firstFour : app.runRounds (scheduler q) early 4 (initialExecution bit label) =
      PMF.pure (beforeBob bit label 0) := by
    rw [show 4 = 3 + 1 from rfl, ReactiveApplication.runRounds_add,
      silent_prefix q early bit label quiet, PMF.pure_bind, ReactiveApplication.runRounds,
      fixed_round q early (firstLateIdle bit label) (firstLateDecision bit label)
        3 (.activate alice) rfl rfl (recorded_activation _)]
    change ((early alice _ _).map _).bind PMF.pure = _
    rw [PMF.bind_pure]
    change ((Function.update p alice _ alice _ _).map _) = _
    rw [Function.update_self]
    change (PMF.pure (opening bit)).map _ = _
    rw [PMF.pure_map]
    rfl
  change expect (app.runRounds (scheduler q) early (4 + 22) _) _ = _
  rw [ReactiveApplication.runRounds_add, firstFour, PMF.pure_bind]
  congr 1
  exact early_rounds_after_send q p bit label 22

/-- At her private off-path first late turn Alice can attain either complete timing
deviation's value. Her equilibrium continuation value is at least their maximum. -/
theorem first_late_value_ge_timing (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    timingValue q p reward forfeit deposit bit label slot ≤
      expect (app.finish initial horizon (scheduler q) p
        (some ⟨22, some alice, firstLateDecision bit label⟩))
        (fun s => payoff reward forfeit deposit s alice) := by
  intro p
  obtain ⟨site, info⟩ := first_late_site q bit label
  let alt := latePlayers bit slot alice
  let updated := Function.update p alice alt
  let value := fun s => payoff reward forfeit deposit s alice
  let control : app.ProtocolState := some ⟨22, some alice, firstLateDecision bit label⟩
  have rational := ((a.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
    (menu.bounded initial horizon (scheduler q)) _).mp equilibrium).1
  have best := menu.sequentiallyRational_finish initial horizon (scheduler q) a p
    (menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy)
    (fun h who => congrFun (menu.restrict_decode_embedPolicy initial horizon
      (scheduler q) who (a.strategy who)) _) (fun who s => payoff reward forfeit deposit s who)
    rational alice site alt (latePlayers_admissible q bit slot alice)
  simp only [first_late_history_state q bit label site info, PMF.bind_const] at best
  change expect (app.finish initial horizon (scheduler q) updated control) value ≤ _ at best
  have quiet : updated alice [] ((initialExecution bit label).observe app alice) =
      PMF.pure ⟨none⟩ := by simp [updated, alt, latePlayers, show 0 ≠ 1 + slot.val by omega]
  have law : (app.runRounds (scheduler q) updated horizon (initialExecution bit label)).map
      app.finished = app.finish initial horizon (scheduler q) updated control := by
    change (app.runRounds (scheduler q) updated (3 + 23) _).map _ = _
    rw [ReactiveApplication.runRounds_add, silent_prefix q updated bit label quiet, PMF.pure_bind,
      ReactiveApplication.runRounds, fixed_round q updated (firstLateIdle bit label)
        (firstLateDecision bit label) 3 (.activate alice) rfl rfl (recorded_activation _)]
    rfl
  have mean := congrArg (fun dist => expect dist value) law
  rw [expect_map] at mean
  exact mean.le.trans best

/-- For one bit, every proposed common timing gives a strictly suboptimal continuation
value to some privately informed sender at her actual first late decision site. -/
theorem no_common_late_timing (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 < reward) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    ∃ bit, ∀ slot : Fin 2, ∃ label, timingValue q p reward forfeit deposit bit label slot <
      expect (app.finish initial horizon (scheduler q) p
        (some ⟨22, some alice, firstLateDecision bit label⟩))
        (fun s => payoff reward forfeit deposit s alice) := by
  intro p
  obtain ⟨bit, early, late, first, second⟩ := opposite_timing_preferences q offers drops reward
    forfeit positive deposit penalty funded strict a equilibrium
  refine ⟨bit, fun slot => ?_⟩
  fin_cases slot
  · exact ⟨late, second.trans_le (first_late_value_ge_timing q bit late 1 reward forfeit deposit
      a equilibrium)⟩
  · exact ⟨early, first.trans_le (first_late_value_ge_timing q bit early 0 reward forfeit deposit
      a equilibrium)⟩

end Vegas.Examples.LateOpeningLedger
