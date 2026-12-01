module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerReceiverService
public import Interaction.ReactiveDecisionPredecessor
public import Interaction.ReactiveMenuRationality

@[expose] public section

/-! # The receiver's sequentially rational reply to an observed omission -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private theorem callback_origin (q : Chance) {state : app.ProtocolState}
    (trace : (menu.protocol initial horizon (scheduler q)).Trace state) (e : app.Execution)
    (active : state = some ⟨14, some bob, e⟩) :
    ∃ before, Nonempty ((menu.protocol initial horizon (scheduler q)).Trace
      (some ⟨15, none, before⟩)) ∧ e = recorded before (.activate bob) before.application := by
  match state, trace, active with
  | _, .start, impossible => cases impossible
  | _, .extend (source := priorState) prior joint _ reached, current =>
    subst current
    obtain ⟨before, source, _, _⟩ := app.transition_decision_predecessor initial horizon
      (scheduler q) joint reached
    subst source
    have budget := command_budget q _ (menu.toRawTrace _ _ _ prior)
    change 15 + before.environmentRecall.length = 26 at budget
    have position : before.environmentRecall.length = 11 := by omega
    have time := clock_history q _ (menu.toRawTrace _ _ _ prior)
    change before.application.clock = clockAt before.environmentRecall.length at time
    rw [position] at time
    have activate : scheduler q before.environmentRecall (before.observeEnvironment app) =
        PMF.pure (.activate bob) := by change command q _ _ = _; rw [position]; rfl
    change _ ∈ ((scheduler q before.environmentRecall (before.observeEnvironment app)).bind
      _).support at reached
    rw [activate, PMF.pure_bind, bob_activation_no_sample before
      (by rw [time]; decide), PMF.pure_map] at reached
    have equal := (PMF.mem_support_pure_iff _ _).mp reached
    cases equal
    exact ⟨before, ⟨prior⟩, rfl⟩

theorem receiver_history_origin (q : Chance) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) (published : Bool)
    (site : (model q).InformationSite bob)
    (observation : site.1 = some ([bobObservationRecord bit label (slot == 0)],
      (afterExpiry bit label slot published).observe app bob))
    (h : (model q).InformationHistory bob site.1) :
    ∃ before, Nonempty ((menu.protocol initial horizon (scheduler q)).Trace
      (some ⟨15, none, before⟩)) ∧
      before.observe app bob = (afterExpiry bit label slot published).observe app bob ∧
      before.logs bob = [bobObservationRecord bit label (slot == 0)] ∧
      h.1.state = some ⟨14, some bob, recorded before (.activate bob) before.application⟩ ∧
      ∀ players, app.finish initial horizon (scheduler q) players h.1.state =
        (app.runRounds (scheduler q) players 15 before).map app.finished := by
  have active := InformationModel.InformationSite.active _ site h
  obtain ⟨control, state, actor⟩ := app.control_of_active initial horizon (scheduler q)
    (menu.toRawHistory _ _ _ h.1) bob active
  change h.1.state = some control at state
  have raw := state ▸ menu.toRawTrace initial horizon (scheduler q) h.1.trace
  have info := h.2.trans observation
  change (menu.signals _ _ _).infoOf bob h.1.trace = _ at info
  rw [menu.info, state, ReactiveApplication.observe, ite_eq_left actor] at info
  have equal := Option.some.inj info
  have viewed := congrArg Prod.snd equal
  change control.execution.observe app bob = _ at viewed
  have time := clock_history q _ raw
  have clockEq := congrArg (fun v : app.PlayerView => v.application.publicView.clock) viewed
  change control.execution.application.clock =
    (afterExpiry bit label slot published).application.clock at clockEq
  rw [expiry_physical] at clockEq
  have clock : control.execution.application.clock = 3 := clockEq
  have order := congrArg (fun v : app.PlayerView =>
    v.application.publicView.observation.completionOrder) viewed
  change control.execution.application.publicView.observation.completionOrder =
    (afterExpiry bit label slot published).application.publicView.observation.completionOrder
    at order
  rw [expiry_physical] at order
  change control.execution.application.publicView.observation.completionOrder = [aliceEvent]
    at order
  have pos : control.execution.environmentRecall.length = 12 := by
    rcases active_cursor q _ raw bob actor with ⟨impossible, _⟩ | ⟨_, pos | ⟨_, done⟩⟩
    · exact ((by decide : bob ≠ alice) impossible).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at pos
      rcases pos with pos | pos | pos
      · rw [clock, pos] at time
        exact ((by decide : (3 : Nat) ≠ clockAt 5) time).elim
      · exact pos
      · rw [clock, pos] at time
        exact ((by decide : (3 : Nat) ≠ clockAt 20) time).elim
    · rw [order] at done
      exact ((by decide : bobBindEvent ∉ [aliceEvent]) done).elim
  have budget := command_budget q control raw
  change control.remaining + control.execution.environmentRecall.length = 26 at budget
  have remaining : control.remaining = 14 := by omega
  have current : h.1.state = some ⟨14, some bob, control.execution⟩ :=
    state.trans (by rw [← remaining, ← actor])
  obtain ⟨before, ⟨previous⟩, recordedAt⟩ := callback_origin q h.1.trace _ current
  rw [recordedAt] at viewed
  have logged := congrArg Prod.fst equal
  change control.execution.logs bob = _ at logged
  rw [recordedAt] at logged
  refine ⟨before, ⟨previous⟩, viewed, logged, current.trans (by rw [recordedAt]), ?_⟩
  intro players
  have atEleven : before.environmentRecall.length = 11 := by
    rw [recordedAt] at pos
    change (before.environmentRecall ++ [_]).length = 12 at pos
    simp only [List.length_append, List.length_singleton] at pos
    omega
  have beforeClock : before.application.clock = 3 := by
    rw [recordedAt] at clock
    exact clock
  rw [current, recordedAt, ReactiveApplication.runRounds, fixed_round q players before
    (recorded before (.activate bob) before.application) 11 (.activate bob) atEleven rfl
    (bob_activation_no_sample before (by rw [beforeClock]; decide))]
  rfl

private theorem receiver_site_at_eleven (q : Chance) (e : app.Execution)
    (idle : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (clock : e.application.clock ≠ 1) :
    ∃ site : (model q).InformationSite bob, site.1 = some (e.logs bob, e.observe app bob) ∧
      ∃ h : (model q).InformationHistory bob site.1,
        h.1.state = some ⟨14, some bob, recorded e (.activate bob) e.application⟩ := by
  let callback := recorded e (.activate bob) e.application
  have total := command_budget q _ (menu.toRawTrace _ _ _ idle)
  change 15 + e.environmentRecall.length = 26 at total
  have selected : (.activate bob : app.Command) ∈
      (scheduler q e.environmentRecall (e.observeEnvironment app)).support := by
    change _ ∈ (command q e.environmentRecall.length _).support
    rw [show e.environmentRecall.length = 11 by omega]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have moved : callback ∈ (e.environmentStep app (.activate bob)).support := by
    rw [bob_activation_no_sample e clock]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨trace⟩ := menu.trace_environment initial horizon (scheduler q) 14 e callback
    (.activate bob) idle selected moved
  let h : (menu.protocol initial horizon (scheduler q)).History := ⟨_, trace⟩
  obtain ⟨site, same⟩ := (model q).exists_informationSite_of_active bob h
    (by change ¬ ((14 : Nat) = 0 ∧ _); simp) rfl
  refine ⟨site, same.trans ?_, ⟨h, same.symm⟩, rfl⟩
  exact menu.info initial horizon (scheduler q) bob trace

/-- Every fallible service has this decision site for each initial bit and label,
including when the assessed strategies assign the late send zero probability. -/
theorem observed_expiry_site (q : Chance) (canDrop : q.1 < 1) (bit : Bool) (label : Fin 3) :
    ∃ site : (model q).InformationSite bob,
      site.1 = some ([bobObservationRecord bit label true],
        (afterExpiry bit label 0 false).observe app bob) := by
  obtain ⟨idle⟩ := omitted_trace q canDrop bit label 0
  obtain ⟨site, info, _⟩ := receiver_site_at_eleven q (afterExpiry bit label 0 false) idle
    (by change 3 ≠ 1; decide)
  rw [expiry_bob_log] at info
  exact ⟨site, info⟩

/-- Successful late publication gives a genuine answer site for each timing, whenever
the builder offers inclusion with positive probability. -/
theorem successful_publication_history (q : Chance) (offers : 0 < q.1) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) :
    ∃ site : (model q).InformationSite bob,
      site.1 = some ([bobObservationRecord bit label (slot == 0)],
        (afterExpiry bit label slot true).observe app bob) ∧
      ∃ h : (model q).InformationHistory bob site.1,
        h.1.state = some ⟨14, some bob, recorded (afterExpiry bit label slot true)
          (.activate bob) (afterExpiry bit label slot true).application⟩ := by
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q)
    (initialPhysical bit label) (initialPhysical_supported bit label)
  have visited : afterExpiry bit label slot true ∈ (app.runRounds (scheduler q)
      (latePlayers bit slot) 11 (initialExecution bit label)).support := by
    rw [initialized_expiry]
    exact mem_support_mix_left _ _ _ offers (by simp)
  obtain ⟨idle⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q)
    (latePlayers bit slot) (latePlayers_admissible q bit slot) 15 11 _ _ initialTrace visited
  have clock : (afterExpiry bit label slot true).application.clock = 3 := by
    rw [expiry_physical]; rfl
  obtain ⟨site, info, reached⟩ := receiver_site_at_eleven q _ idle (by rw [clock]; decide)
  rw [expiry_bob_log] at info
  exact ⟨site, info, reached⟩

/-- Whenever Bob saw the certified bit and then saw expiry, any raw sequential equilibrium
achieves payoff one at his binding information set. Every supported terminal reply under his
assessment's posterior therefore publishes the matching guess. -/
theorem equilibrium_observed_expiry_reply (q : Chance) (bit : Bool) (label : Fin 3)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (assessment : (model q).BehavioralAssessment)
    (equilibrium : assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial
      horizon (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob)
    (observation : site.1 = some ([bobObservationRecord bit label true],
      (afterExpiry bit label 0 false).observe app bob)) :
    let players := menu.decodeProfile initial horizon (scheduler q) assessment.strategy
    let law := (assessment.belief bob site).bind fun h =>
      app.finish initial horizon (scheduler q) players h.1.state
    ∀ state ∈ law.support, payoff reward forfeit deposit state bob = 1 ∧
      ∃ source, sourceReadout setup deadlines leaks state = some source ∧
        bobResult (publicOutcome program source) =
          .success (answerValue (if bit then 5 else 4)) := by
  intro players law
  let value := fun state => payoff reward forfeit deposit state bob
  let index : Fin 6 := if bit then 5 else 4
  let alternative := replyPlayers (answerValue index) bob
  let updated := Function.update players bob alternative
  have admissible := menu.decodeProfile_admissible initial horizon (scheduler q)
    assessment.strategy
  have covered (who : Player) :
      menu.Admissible initial horizon (scheduler q) who (updated who) := by
    by_cases same : who = bob
    · subst who
      simpa only [updated, Function.update_self] using replyPlayers_admissible q index bob
    · simpa only [updated, Function.update_of_ne same] using admissible who
  have guarantee : expect ((assessment.belief bob site).bind fun h =>
      app.finish initial horizon (scheduler q) updated h.1.state) value = 1 := by
    apply (expect_congr_on_support (g := fun _ => (1 : ℝ)) _).trans (expect_constant _ _)
    intro state supported
    obtain ⟨h, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp supported
    obtain ⟨before, ⟨trace⟩, viewed, logged, _, finish⟩ :=
      receiver_history_origin q bit label 0 false site observation h
    rw [finish] at reached
    obtain ⟨final, continued, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
    exact observed_expiry_matching_payoff q before trace bit label viewed logged updated
      (Function.update_self ..) covered reward forfeit deposit final continued
  have rational := ((assessment.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
    (menu.bounded initial horizon (scheduler q)) _).mp equilibrium).1
  have gain := menu.sequentiallyRational_finish initial horizon (scheduler q) assessment players
    admissible (fun h who => congrFun (menu.restrict_decode_embedPolicy initial horizon
      (scheduler q) who (assessment.strategy who)) _)
      (fun who s => payoff reward forfeit deposit s who)
      rational bob site alternative (replyPlayers_admissible q index bob)
  change expect _ value ≤ expect law value at gain
  rw [guarantee] at gain
  have integrable : PayoffIntegrable law value := by
    by_contra noExpectation
    rw [expect_of_not_payoffIntegrable noExpectation] at gain
    norm_num at gain
  have limit (s : app.ProtocolState) (_ : s ∈ law.support) : value s ≤ 1 :=
    receiver_payoff_le_one reward forfeit deposit penalty funded s
  have attained := expect_eq_const_of_le_on_support law value 1 integrable limit
    ((expect_le_const law value integrable 1 limit).antisymm gain)
  intro state supported
  have perfect := attained state supported
  refine ⟨perfect, ?_⟩
  obtain ⟨h, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp supported
  obtain ⟨before, ⟨trace⟩, viewed, _, _, finish⟩ :=
    receiver_history_origin q bit label 0 false site observation h
  rw [finish] at reached
  obtain ⟨final, continued, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
  by_contra noAnswer
  push Not at noAnswer
  have wrong := observed_expiry_wrong_guess_payoff q _ (menu.toRawTrace _ _ _ trace) bit label
    viewed players 15 final continued reward forfeit deposit penalty funded noAnswer
  change payoff reward forfeit deposit (app.finished final) bob = 1 at perfect
  linarith

end Vegas.Examples.LateOpeningLedger
