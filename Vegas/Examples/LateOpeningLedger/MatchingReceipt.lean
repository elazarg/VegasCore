module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiptReach
public import Interaction.ReactiveRoundPaths

@[expose] public section

/-! # Conditional reach of successful receipts from the two sender decisions -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
local notation "protocol" q => menu.protocol initial horizon (scheduler q)

private theorem early_success (q : Chance) (offers : 0 < q.1) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) (bit : Bool) (label : Fin 3) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    afterExpiry bit label 0 true ∈ (app.runRounds (scheduler q)
      (Function.update p alice app.silentPolicy) 7 (beforeBob bit label 0)).support := by
  intro p
  let orig := latePlayers bit 0
  let changed := Function.update p alice (orig alice)
  let start := initialExecution bit label
  have law := unilateral_late_lottery q bit label 0 reward forfeit deposit penalty strict a
    equilibrium
  change app.runRounds (scheduler q) changed (4 + 7) start = _ at law
  rw [ReactiveApplication.runRounds_add, before_binding_rounds q changed orig
    (Function.update_self ..) 4 start (by change 4 ≤ 11; decide) (Or.inl le_rfl),
    beforeBob_run, PMF.pure_bind] at law
  rw [← early_rounds_after_send, law]
  exact mem_support_mix_left _ _ _ offers ((PMF.mem_support_pure_iff ..).2 rfl)

private theorem late_success (q : Chance) (offers : 0 < q.1) (p : Player → app.Policy)
    (bit : Bool) (label : Fin 3) :
    afterExpiry bit label 1 true ∈ (app.runRounds (scheduler q) p 3
      (beforeLottery bit label 1 false)).support := by
  let e := beforeLottery bit label 1 false
  let orig := latePlayers bit 1
  let changed := Function.update p alice (orig alice)
  change _ ∈ (app.runRounds (scheduler q) p 3 e).support
  rw [receiver_only_rounds q p changed (Function.update_of_ne (by decide : bob ≠ alice) ..).symm
    3 e (by change 7 < 8; decide), before_binding_rounds q changed orig (Function.update_self ..)
      3 e (by change 8 + 3 ≤ 11; decide) (Or.inr (by change 4 < 8; decide))]
  change _ ∈ ((app.round (scheduler q) (latePlayers bit 1) _).bind
    (app.runRounds (scheduler q) (latePlayers bit 1) 2)).support
  apply (PMF.mem_support_bind_iff ..).2
  refine ⟨acceptedLottery bit label 1 false, ?_, ?_⟩
  · rw [lottery_round]
    exact mem_support_mix_left _ _ _ offers ((PMF.mem_support_pure_iff ..).2 rfl)
  · have law := clock_expiry_rounds q bit label 1 true
    change app.runRounds _ _ 2 (acceptedLottery bit label 1 false) = _ at law
    rw [law]
    exact (PMF.mem_support_pure_iff ..).2 rfl

private theorem receipt_from_rounds (q : Chance) (a : (model q).BehavioralAssessment)
    (root : (protocol q).History) (n : Nat) (e : app.Execution)
    (state : root.state = some ⟨15 + n, none, e⟩) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (site : (model q).InformationSite bob) (info : site.1 = some
      ([bobObservationRecord bit label (slot == 0)], (afterExpiry bit label slot true).observe app
        bob))
    (possible : ReactiveApplication.Execution.hideRecall app alice (afterExpiry bit label slot true)
      ∈ ((app.runRounds (scheduler q) (menu.decodeProfile initial horizon (scheduler q) a.strategy)
        n e).map (ReactiveApplication.Execution.hideRecall app alice)).support) :
    ∃ fuel, ∃ h : (model q).InformationHistory bob site.1,
      h.1 ∈ ((model q).runBehavioralFrom a.strategy fuel root).support := by
  obtain ⟨z, reached, same⟩ := (PMF.mem_support_map_iff ..).1 possible
  obtain ⟨k, idle, supported, atIdle⟩ := menu.history_runRounds initial horizon (scheduler q)
    a.strategy root 15 n e z state reached
  have cursor := congrArg ReactiveApplication.Execution.environmentRecall same
  change z.environmentRecall = (afterExpiry bit label slot true).environmentRecall at cursor
  have clock := congrArg (fun s : app.Execution => s.application.clock) same
  change z.application.clock = (afterExpiry bit label slot true).application.clock at clock
  rw [show (afterExpiry bit label slot true).application = _ from expiry_physical ..] at clock
  have moved := bob_activation_no_sample z (by change z.application.clock = 3 at clock; omega)
  obtain ⟨h, last, atTurn⟩ := menu.history_environment initial horizon (scheduler q) a.strategy
    idle 14 z (recorded z (.activate bob) z.application) atIdle (.activate bob)
    (by change _ ∈ (command q z.environmentRecall.length _).support
        rw [cursor, show (afterExpiry bit label slot true).environmentRecall.length = 11 from
          by fin_cases slot <;> rfl]
        exact (PMF.mem_support_pure_iff ..).2 rfl)
    (by rw [moved]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  have logs := congrArg (fun s : app.Execution => s.logs bob) same
  simp only [ReactiveApplication.Execution.hideRecall, Function.update_of_ne
    (by decide : bob ≠ alice), expiry_bob_log] at logs
  have view := congrArg (fun s : app.Execution => s.observe app bob) same
  change z.observe app bob = (afterExpiry bit label slot true).observe app bob at view
  have visible : (model q).infoOf bob h.trace = site.1 := by
    change (menu.signals _ _ _).infoOf bob h.trace = _
    rw [menu.info, atTurn, info]
    change some (z.logs bob, z.observe app bob) = _
    rw [logs, view]
  refine ⟨k + 1, ⟨h, visible⟩, ?_⟩
  rw [(model q).runBehavioralFrom_add]
  exact (PMF.mem_support_bind_iff ..).2 ⟨idle, supported, last⟩

private theorem receipt_prefix (q : Chance) (a : (model q).BehavioralAssessment)
    {root k : (protocol q).History} {n : Nat}
    (step : k ∈ ((model q).runBehavioralFrom a.strategy n root).support)
    (site : (model q).InformationSite bob)
    (rest : ∃ m, ∃ h : (model q).InformationHistory bob site.1,
      h.1 ∈ ((model q).runBehavioralFrom a.strategy m k).support) :
    ∃ h : (model q).InformationHistory bob site.1, h.1 ∈ ((model q).runBehavioralFrom
      a.strategy (h.1.trace.length - root.trace.length) root).support := by
  obtain ⟨m, h, tail⟩ := rest
  have path : h.1 ∈ ((model q).runBehavioralFrom a.strategy (n + m) root).support := by
    rw [(model q).runBehavioralFrom_add]
    exact (PMF.mem_support_bind_iff ..).2 ⟨k, step, tail⟩
  have upper := ((model q).runBehavioralFrom_reachesWithin a.strategy _ _ _ path)
    |>.trace_length_le_add
  rcases (protocol q).runRandomizedFor_terminal_or_length ((model q).randomizedChooser a.strategy)
    _ _ _ path with ended | lower
  · exact (menu.informationSite_allNonterminal initial horizon (scheduler q) bob site h ended).elim
  · exact ⟨h, by rwa [show h.1.trace.length - root.trace.length = n + m by omega]⟩

/-- A sender who always transmits at her first late decision has a supported
continuation to the successful receipt with an observed pending packet, from every
raw history at her physical decision. -/
theorem first_matching_receipt (q : Chance) (offers : 0 < q.1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (deposit : Player → ℝ)
    (fund : reward + 2 * forfeit < deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (root : (protocol q).History)
    (start : root.state = some ⟨22, some alice, firstLateDecision bit label⟩)
    (site : (model q).InformationSite bob) (info : site.1 = some
      ([bobObservationRecord bit label true], (afterExpiry bit label 0 true).observe app bob)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := firstLateDecision bit label
    ⟨none⟩ ∉ (p alice (e.logs alice) (e.observe app alice)).support →
    ∃ h : (model q).InformationHistory bob site.1, h.1 ∈ ((model q).runBehavioralFrom
      a.strategy (h.1.trace.length - root.trace.length) root).support := by
  intro p e sends
  obtain ⟨⟨_ | material⟩, chosen⟩ :=
    (p alice (e.logs alice) (e.observe app alice)).support_nonempty
  · exact (sends chosen).elim
  obtain ⟨k, step, idle⟩ := menu.history_response initial horizon (scheduler q) a.strategy
    root 22 e alice start _ chosen
  apply receipt_prefix q a step site
  apply receipt_from_rounds q a k 7 _ idle bit label 0 site info
  rw [first_late_submission_rounds q reward forfeit deposit positive penalty fund a
    equilibrium bit label material 7 (by decide) chosen]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, early_success q offers reward forfeit deposit
    penalty strict a equilibrium bit label, rfl⟩

/-- A sender who waits and then transmits has a supported continuation to the
successful receipt with an empty interim observation, from every such history. -/
theorem second_matching_receipt (q : Chance) (offers : 0 < q.1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (deposit : Player → ℝ)
    (fund : reward + 2 * forfeit < deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (root : (protocol q).History)
    (start : root.state = some ⟨22, some alice, firstLateDecision bit label⟩)
    (site : (model q).InformationSite bob) (info : site.1 = some
      ([bobObservationRecord bit label false], (afterExpiry bit label 1 true).observe app bob)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := firstLateDecision bit label
    let last := secondLateDecision bit label 1 false
    p alice (e.logs alice) (e.observe app alice) = PMF.pure ⟨none⟩ →
    ⟨none⟩ ∉ (p alice (last.logs alice) (last.observe app alice)).support →
    ∃ h : (model q).InformationHistory bob site.1, h.1 ∈ ((model q).runBehavioralFrom
      a.strategy (h.1.trace.length - root.trace.length) root).support := by
  intro p e last waits sends
  obtain ⟨k, step, kState⟩ := menu.history_response initial horizon (scheduler q) a.strategy
    root 22 e alice start ⟨none⟩ (by
      change _ ∈ (p alice (e.logs alice) (e.observe app alice)).support
      rw [waits]; simp)
  have quiet := quiet_rounds q p bit label (equilibrium_interim_wait q bit label reward forfeit
    deposit penalty strict a equilibrium)
  obtain ⟨n, idle, before, atIdle⟩ := menu.history_runRounds initial horizon (scheduler q)
    a.strategy k 19 3 (beforeBob bit label 1) (beforeSecond bit label) kState
    (by rw [quiet]; simp)
  obtain ⟨act, activate, active⟩ := menu.history_environment initial horizon (scheduler q)
    a.strategy idle 18 (beforeSecond bit label) last atIdle (.activate alice)
    ((PMF.mem_support_pure_iff ..).2 rfl)
    (by rw [recorded_activation]; exact (PMF.mem_support_pure_iff ..).2 rfl)
  obtain ⟨⟨_ | material⟩, chosen⟩ :=
    (p alice (last.logs alice) (last.observe app alice)).support_nonempty
  · exact (sends chosen).elim
  obtain ⟨k', send, sent⟩ := menu.history_response initial horizon (scheduler q) a.strategy
    act 18 last alice active _ chosen
  have all : k' ∈ ((model q).runBehavioralFrom a.strategy (((1 + n) + 1) + 1) root).support := by
    rw [(model q).runBehavioralFrom_add]
    refine (PMF.mem_support_bind_iff ..).2 ⟨act, ?_, send⟩
    rw [(model q).runBehavioralFrom_add]
    refine (PMF.mem_support_bind_iff ..).2 ⟨idle, ?_, activate⟩
    rw [(model q).runBehavioralFrom_add]
    exact (PMF.mem_support_bind_iff ..).2 ⟨k, step, before⟩
  apply receipt_prefix q a all site
  apply receipt_from_rounds q a k' 3 _ sent bit label 1 site info
  rw [last_submission_rounds q reward forfeit deposit positive penalty fund a
    equilibrium bit label material 3 chosen]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, late_success q offers p bit label, rfl⟩

end Vegas.Examples.LateOpeningLedger
