module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.SenderContinuation

@[expose] public section

/-! # The last available sender response after two silences -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
private abbrev second (b : Bool) (l : Fin 3) := secondLateDecision b l 1 false

def beforeSecond (bit : Bool) (label : Fin 3) : app.Execution :=
  let seen := bobObserved bit label 1 false
  let w := recorded seen .wait seen.application
  recorded w (.application .advanceClock) {w.application with clock := w.application.clock + 1}

theorem quiet_rounds (q : Chance) (p : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (quiet : app.round (scheduler q) p (beforeBob bit label 1) =
      PMF.pure (bobObserved bit label 1 false)) :
    app.runRounds (scheduler q) p 3 (beforeBob bit label 1) =
      PMF.pure (beforeSecond bit label) := by
  let e := bobObserved bit label 1 false
  let w := recorded e .wait e.application
  have wait : app.round (scheduler q) p e = PMF.pure w :=
    fixed_round q p e w 5 .wait rfl rfl (recorded_wait e)
  have tick : app.round (scheduler q) p w = PMF.pure (beforeSecond bit label) :=
    fixed_round q p w _ 6 (.application .advanceClock) rfl rfl (recorded_clock w rfl)
  rw [ReactiveApplication.runRounds, quiet, PMF.pure_bind, ReactiveApplication.runRounds,
    wait, PMF.pure_bind, ReactiveApplication.runRounds, tick, PMF.pure_bind]
  rfl

private theorem last_trace (q : Chance) (bit : Bool) (label : Fin 3) :
    Nonempty ((menu.protocol initial horizon (scheduler q)).Trace (some ⟨18, some alice,
      second bit label⟩)) := by
  let orig := latePlayers bit 1
  obtain ⟨began⟩ := menu.trace_initial initial horizon (scheduler q) _
    (initialPhysical_supported bit label)
  have visited : beforeSecond bit label ∈ (app.runRounds (scheduler q) orig 7
      (initialExecution bit label)).support := by
    rw [show 7 = 4 + 3 from rfl, ReactiveApplication.runRounds_add,
      beforeBob_run q bit label 1, PMF.pure_bind,
      quiet_rounds q orig bit label (bob_round q bit label 1)]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  obtain ⟨idle⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) orig
    (latePlayers_admissible q bit 1) 19 7 _ _ began visited
  apply menu.trace_environment initial horizon (scheduler q) 18 (beforeSecond bit label) _
    (.activate alice) idle
  · exact (PMF.mem_support_pure_iff ..).2 rfl
  · rw [recorded_activation]
    exact (PMF.mem_support_pure_iff ..).2 rfl

theorem equilibrium_interim_wait (q : Chance) (bit : Bool) (label : Fin 3)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    app.round (scheduler q) p (beforeBob bit label 1) =
      PMF.pure (bobObserved bit label 1 false) := by
  intro p
  have quiet := interim_round q bit label 1 reward forfeit deposit penalty strict a equilibrium
  let e := beforeBob bit label 1
  let changed := Function.update p alice (latePlayers bit 1 alice)
  change app.round (scheduler q) changed e = PMF.pure (bobObserved bit label 1 false) at quiet
  change app.round (scheduler q) p e = _
  rw [← quiet]
  have selected : scheduler q e.environmentRecall (e.observeEnvironment app) =
      PMF.pure (.activate bob) := rfl
  simp only [ReactiveApplication.round, selected, PMF.pure_bind, ReactiveApplication.dispatch,
    ReactiveApplication.Command.actor?]
  apply congrArg (PMF.bind _)
  funext z
  change (p bob _ _).map _ = (changed bob _ _).map _
  rw [show changed bob = p bob from Function.update_of_ne (by decide : bob ≠ alice) ..]

/-- Waiting at the first late callback leads to the actual last decision kernel.
No sender response or receiver move is hidden in this decomposition. -/
theorem waiting_continuation (q : Chance) (bit : Bool) (label : Fin 3)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := secondLateDecision bit label 1 false
    app.runRounds (scheduler q) p 22 (beforeBob bit label 1) =
      (p alice (e.logs alice) (e.observe app alice)).bind fun x =>
        app.runRounds (scheduler q) p 18 (e.respond app alice x) := by
  intro p e
  rw [show 22 = 3 + 19 from rfl, ReactiveApplication.runRounds_add, quiet_rounds q p bit label
    (equilibrium_interim_wait q bit label reward forfeit deposit penalty strict a equilibrium),
    PMF.pure_bind, ReactiveApplication.runRounds, fixed_round q p (beforeSecond bit label) e 7
      (.activate alice) rfl rfl (recorded_activation _)]
  exact PMF.bind_map ..

private theorem late_timing_after_send (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) (bit : Bool) (label : Fin 3) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    timingValue q p reward forfeit deposit bit label 1 =
      expect (app.runRounds (scheduler q) p 18 (beforeLottery bit label 1 false))
        (fun e => payoff reward forfeit deposit (app.finished e) alice) := by
  intro p
  let orig := latePlayers bit 1
  let changed := Function.update p alice (orig alice)
  let start := initialExecution bit label
  let e := second bit label
  have first := before_binding_rounds q changed orig (Function.update_self ..) 4 start
    (by change 4 ≤ 11; decide) (Or.inl le_rfl)
  have quiet := interim_round q bit label 1 reward forfeit deposit penalty strict a equilibrium
  have act : changed alice (e.logs alice) (e.observe app alice) = PMF.pure (opening bit) := by
    rw [show changed alice = orig alice from Function.update_self ..]
    rfl
  have step : app.round (scheduler q) changed (beforeSecond bit label) =
      PMF.pure (beforeLottery bit label 1 false) := by
    rw [fixed_round q changed (beforeSecond bit label) e 7 (.activate alice) rfl rfl
      (recorded_activation _)]
    change (changed alice _ _).map _ = _
    rw [act, PMF.pure_map]
    rfl
  change expect (app.runRounds (scheduler q) changed (4 + (3 + 19)) start) _ = _
  rw [ReactiveApplication.runRounds_add, first, beforeBob_run q bit label 1, PMF.pure_bind,
    ReactiveApplication.runRounds_add, quiet_rounds q changed bit label quiet, PMF.pure_bind,
    ReactiveApplication.runRounds, step, PMF.pure_bind,
    receiver_only_rounds q changed p (Function.update_of_ne (by decide : bob ≠ alice) ..)
      18 _ (by change 7 < 8; decide)]

/-- After the last transmission, every receiver-visible continuation law agrees
with the canonical submission for any private representation of its packet. -/
theorem last_submission_rounds (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (fund : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) (n : Nat) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := secondLateDecision bit label 1 false
    ⟨some material⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      ((app.runRounds (scheduler q) p n (e.respond app alice ⟨some material⟩)).map
        (ReactiveApplication.Execution.hideRecall app alice)) =
      ((app.runRounds (scheduler q) p n (beforeLottery bit label 1 false)).map
        (ReactiveApplication.Execution.hideRecall app alice)) := by
  intro p e chosen
  obtain ⟨trace⟩ := last_trace q bit label
  let h : (menu.protocol initial horizon (scheduler q)).History := ⟨_, trace⟩
  obtain ⟨site, seen⟩ := (model q).exists_informationSite_of_active alice h (by
    change ¬ ((18 : Nat) = 0 ∧ _); simp) rfl
  have info := seen.trans (menu.info initial horizon (scheduler q) alice trace)
  have allowed := sender_submission_permitted q reward forfeit deposit positive penalty fund
    a equilibrium site _ _ info (by intro msg impossible; cases impossible) material chosen
  have envelope := sender_packet_of_empty_recall (e.logs alice) (e.observe app alice)
    bit rfl rfl rfl material allowed
  let canonical := disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)
  let next := e.respond app alice ⟨some material⟩
  let other := beforeLottery bit label 1 false
  let quiet := Function.update p alice app.silentPolicy
  let hide := ReactiveApplication.Execution.hideRecall app alice
  have recalled := countRecall_history deadlines leaks (menu.toRawTrace _ _ _ trace)
  have payload := congrArg Message.payload ((localEnvelope_eq_of_recall deadlines leaks e
    recalled.1 recalled.2.1 alice material).symm.trans envelope)
  have call := congrArg (fun msg : Message Player app.Payload => msg.payload.call) envelope
  have same : hide next = hide other := by
    apply ReactiveApplication.Execution.hideRecall_respond_eq app e alice material canonical
      (submitted_opening e material bit call)
    change app.packet (app.submit e.application alice material) alice (e.network.known alice)
      material = app.packet e.application alice [] canonical
    exact payload.trans (secondLate_opening_packet bit label false).symm
  change ((app.runRounds (scheduler q) p n next).map hide) =
    ((app.runRounds (scheduler q) p n other).map hide)
  have keep : p bob = quiet bob := (Function.update_of_ne (by decide : bob ≠ alice) ..).symm
  rw [receiver_only_rounds q p quiet keep n next (by change 7 < 8; decide),
    receiver_only_rounds q p quiet keep n other (by change 7 < 8; decide)]
  exact app.runRounds_congr_of_unused_recall (scheduler q) quiet alice
    (by intro past view; simp [quiet]) n _ _ same

/-- Each supported transmission at the second late callback, following two silences,
attains exactly the later timing value, including its loss of the forfeit on expiry. -/
theorem last_submission_value (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (fund : reward + 2 * forfeit < deposit alice)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := secondLateDecision bit label 1 false
    ⟨some material⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      expect (app.runRounds (scheduler q) p 18 (e.respond app alice ⟨some material⟩))
        (fun z => payoff reward forfeit deposit (app.finished z) alice) =
          timingValue q p reward forfeit deposit bit label 1 := by
  intro p e chosen
  let next := e.respond app alice ⟨some material⟩
  let other := beforeLottery bit label 1 false
  let hide := ReactiveApplication.Execution.hideRecall app alice
  have sameLaw := last_submission_rounds q reward forfeit deposit positive penalty fund a
    equilibrium bit label material 18 chosen
  rw [late_timing_after_send q reward forfeit deposit penalty strict a equilibrium bit label]
  let val := fun z : app.Execution => payoff reward forfeit deposit (app.finished z) alice
  have means := congrArg (fun law => expect law val) sameLaw
  have paid (z : app.Execution) : val (hide z) = val z := rfl
  change expect ((app.runRounds (scheduler q) p 18 next).map hide) val =
    expect ((app.runRounds (scheduler q) p 18 other).map hide) val at means
  simpa only [expect_map, Function.comp_def, paid] using means

/-- Passing all three callbacks leaves the lottery with an empty pool. Every
admissible continuation then pays the sender's forfeit. -/
theorem last_silence_value_le (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit alice)
    (p : Player → app.Policy) (allowed : ∀ i, menu.Admissible initial horizon (scheduler q) i (p i))
    (bit : Bool) (label : Fin 3) :
    expect (app.runRounds (scheduler q) p 18 ((secondLateDecision bit label 1 false).respond
      app alice ⟨none⟩)) (fun e => payoff reward forfeit deposit (app.finished e) alice) ≤
        reward - forfeit := by
  let e := (second bit label).respond app alice ⟨none⟩
  let wait := recorded e .wait e.application
  have selected : command q 8 (e.observeEnvironment app) = PMF.pure .wait := by
    change mix q.1 q.2.1 q.2.2 (PMF.pure (.wait : app.Command)) (PMF.pure .wait) = _
    exact mix_self ..
  have first : app.round (scheduler q) p e = PMF.pure wait :=
    fixed_round q p e wait 8 .wait rfl selected (recorded_wait e)
  obtain ⟨expired, late, cell⟩ := failure_after_wait q p e rfl rfl
    (initial_opening_ready bit label) rfl
  have law : app.runRounds (scheduler q) p 18 e = app.runRounds (scheduler q) p 15 expired := by
    rw [ReactiveApplication.runRounds, first, PMF.pure_bind, show 17 = 2 + 15 from rfl,
      ReactiveApplication.runRounds_add, late, PMF.pure_bind]
  obtain ⟨atTurn⟩ := last_trace q bit label
  obtain ⟨trace⟩ := menu.trace_respond initial horizon (scheduler q) 18 _ alice ⟨none⟩ atTurn
    (by
      rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
      trivial)
  apply expect_le_const _ _ (payoffIntegrable_of_bounded _ _ fun z =>
    sender_payoff_abs_bound positive penalty deposit funded (app.finished z))
  intro final reached
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) p allowed
    0 18 e final trace reached
  apply sender_failure_payoff positive deposit funded final
    (completes q _ (menu.toRawTrace _ _ _ last) ⟨rfl, rfl⟩)
  rw [law] at reached
  exact Config.Step.path_store_of_some (reactive_runRounds_graph_steps deadlines leaks
    (scheduler q) p 15 expired final reached) _ _ cell

/-- Each actual unilateral late opening earns at least minus the forfeit times the
drop probability. On successful inclusion the sender earns a nonnegative gross payoff. -/
theorem timing_lower_bound (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) (bit : Bool) (label : Fin 3)
    (slot : Fin 2) :
    -(1 - q.1) * forfeit ≤ timingValue q (menu.decodeProfile initial horizon (scheduler q)
      a.strategy) reward forfeit deposit bit label slot := by
  let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let other := Function.update p alice (latePlayers bit slot alice)
  let value := fun e => payoff reward forfeit deposit (app.finished e) alice
  let branch := fun ok => app.runRounds (scheduler q) other 15 (afterExpiry bit label slot ok)
  have ok (i) : menu.Admissible initial horizon (scheduler q) i (other i) := by
    by_cases same : i = alice
    · subst i
      simpa only [other, Function.update_self] using latePlayers_admissible q bit slot alice
    · rw [show other i = p i from Function.update_of_ne same ..]
      exact menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy i
  have integrable (law : PMF app.Execution) : PayoffIntegrable law value :=
    payoffIntegrable_of_bounded _ _ fun e => sender_payoff_abs_bound positive penalty deposit
      funded (app.finished e)
  have lower (accepted : Bool) : -(if accepted then 0 else forfeit) ≤ expect (branch accepted)
      value := by
    rw [← expect_constant (branch accepted) (-(if accepted then 0 else forfeit))]
    apply expect_mono _ (payoffIntegrable_constant ..) (integrable _)
    intro e visit
    obtain ⟨src, _, _, _, paid⟩ := canonical_settlement q offers drops bit label slot accepted
      other ok reward forfeit deposit e visit
    change _ ≤ payoff reward forfeit deposit (app.finished e) alice
    rw [paid]
    linarith [(alice_gross_bounds positive (setup.parameterOutcome parameter src)).1]
  change _ ≤ expect (app.runRounds (scheduler q) other (11 + 15) _) value
  rw [ReactiveApplication.runRounds_add, unilateral_late_lottery q bit label slot reward
    forfeit deposit penalty strict a equilibrium, mix_bind, PMF.pure_bind, PMF.pure_bind]
  change _ ≤ expect (mix q.1 q.2.1 q.2.2 (branch true) (branch false)) value
  rw [expect_mix _ _ _ _ _ _ (integrable _) (integrable _)]
  have win : 0 ≤ expect (branch true) value := by simpa using lower true
  have lose : -forfeit ≤ expect (branch false) value := lower false
  linarith [mul_nonneg q.2.1 win, mul_le_mul_of_nonneg_left lose (sub_nonneg.mpr q.2.2)]

end Vegas.Examples.LateOpeningLedger
