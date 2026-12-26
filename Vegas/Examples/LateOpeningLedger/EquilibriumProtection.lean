module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.DrawIncentives

@[expose] public section

/-! # Protected publication in every equilibrium of a fixed fallible service -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private def firstCallback (bit : Bool) (label : Fin 3) :=
  let start := initialExecution bit label
  recorded start (.activate alice) start.application

private theorem first_law (q : Chance) (p : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (n : ℕ) :
    app.runRounds (scheduler q) p (n + 1) (initialExecution bit label) =
      (p alice [] ((firstCallback bit label).observe app alice)).bind fun x =>
        app.runRounds (scheduler q) p n ((firstCallback bit label).respond app alice x) := by
  rw [ReactiveApplication.runRounds, fixed_round q p _ (firstCallback bit label) 0
    (.activate alice) rfl rfl (recorded_activation _)]
  change ((p alice [] _).map _).bind _ = _
  rw [PMF.bind_map]
  rfl

private theorem receipt_deterministic (q : Chance) (bit : Bool)
    (label : Fin 3) (x : app.Action) :
    ∃ early, ∀ f : Player → app.Policy,
      app.runRounds (scheduler q) f 1 ((firstCallback bit label).respond app alice x) =
        PMF.pure early := by
  let e := (firstCallback bit label).respond app alice x
  have cursor : e.environmentRecall.length = 1 := by
    rcases x with ⟨_ | x⟩ <;> rfl
  let cmd := app.includeLatest alice (e.observeEnvironment app)
  have selected : command q 1 (e.observeEnvironment app) = PMF.pure cmd := rfl
  have passive : cmd.actor? app = none := (includeLatest_passive ..).1
  obtain ⟨next, moved⟩ : ∃ next, e.environmentStep app cmd = PMF.pure next := by
    unfold cmd ReactiveApplication.includeLatest
    split
    · exact ⟨_, recorded_wait _⟩
    · rename_i message found
      exact ⟨{ e.includePending app message.id with environmentRecall := e.environmentRecall ++
        [⟨e.observeEnvironment app, .include message.id⟩] }, PMF.pure_map _ _⟩
  refine ⟨next, fun f => ?_⟩
  rw [ReactiveApplication.runRounds, fixed_round q f e next 1 cmd cursor selected moved, passive]
  exact PMF.pure_bind _ _

private def commitFirst (original : app.Policy) (x : app.Action) : app.Policy := by
  classical
  exact fun past view => if past = [] ∧ x ∈ (original past view).support then
    PMF.pure x else original past view

private theorem commitFirst_admissible (q : Chance) {p : app.Policy}
    (ok : menu.Admissible initial horizon (scheduler q) alice p) (x : app.Action) :
    menu.Admissible initial horizon (scheduler q) alice (commitFirst p x) := by
  intro c trace act y chosen
  unfold commitFirst at chosen
  split at chosen
  · rename_i good
    obtain rfl := (PMF.mem_support_pure_iff ..).mp chosen
    exact ok c trace act _ good.2
  · exact ok c trace act _ chosen

private theorem committed_run (q : Chance) (p : Player → app.Policy) (bit : Bool) (label : Fin 3)
    (n : ℕ) (x : app.Action) (chosen : x ∈ (p alice [] ((firstCallback bit label).observe
      app alice)).support) :
    app.runRounds (scheduler q) (Function.update p alice (commitFirst (p alice) x))
      (n + 1) (initialExecution bit label) =
        app.runRounds (scheduler q) p n ((firstCallback bit label).respond app alice x) := by
  classical
  rw [first_law, Function.update_self]
  have forced : commitFirst (p alice) x [] ((firstCallback bit label).observe app alice) =
      PMF.pure x := ite_eq_left ⟨rfl, chosen⟩
  rw [forced, PMF.pure_bind]
  symm
  let acted (e : app.Execution) := 0 < (e.logs alice).length
  have keep : app.PolicyInvariant p acted := by
    constructor
    · intro e i a past _
      change 0 < ((e.respond app i a).logs alice).length
      rw [app.respond_recall_length]
      exact Nat.add_pos_left past _
    · intro e next cmd past moved
      change 0 < (next.logs alice).length
      rw [app.environmentStep_recall e next cmd moved]
      exact past
  apply keep.runRounds_congr
  · intro e past i
    by_cases focal : i = alice
    · subst i
      rw [Function.update_self]
      unfold commitFirst
      exact (ite_eq_right (fun h => by
        change 0 < (e.logs alice).length at past
        rw [h.1] at past
        exact Nat.lt_irrefl 0 past)).symm
    · rw [Function.update_of_ne focal]
  · change 0 < (((firstCallback bit label).respond app alice x).logs alice).length
    rw [app.respond_recall_length]
    simp

/-- When the expected penalty for missing protection exceeds the whole reward range,
every supported initial response in every raw sequential equilibrium obtains protected
publication. This includes mixed strategies and each private draw separately. -/
theorem equilibrium_publishes_at_protected_service (q : Chance) (canDrop : q.1 < 1)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (large : reward < (1 - q.1) * forfeit) (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (early : app.Execution)
    (reached : early ∈ (app.runRounds (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) 2
      (initialExecution bit label)).support) :
    aliceEvent ∈ early.application.config.cut.completed := by
  classical
  let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let law := players alice [] ((firstCallback bit label).observe app alice)
  let val := fun e => payoff reward forfeit deposit (app.finished e) alice
  let score (x : app.Action) :=
    expect (app.runRounds (scheduler q) players 25
      ((firstCallback bit label).respond app alice x)) val
  let incumbent := expect (app.runRounds (scheduler q) players horizon
    (initialExecution bit label)) val
  have bounded (e) : |val e| ≤ reward + 2 * forfeit + deposit alice :=
    sender_payoff_abs_bound positive penalty deposit funded _
  have mean : incumbent = expect law score := by
    change expect (app.runRounds (scheduler q) players (25 + 1) _) _ = _
    rw [first_law]
    exact expect_bind_tower_bounded _ _ val bounded
  have covered := menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy
  have upper (x) (chosen : x ∈ law.support) : score x ≤ incumbent := by
    have best := sender_deviation_le_on_draw q positive penalty deposit funded a equilibrium
      (commitFirst (players alice) x) (commitFirst_admissible q (covered alice) x) bit label
    change expect (app.runRounds (scheduler q) (Function.update players alice _)
      (25 + 1) _) val ≤ incumbent at best
    rwa [committed_run q players bit label 25 x chosen] at best
  rw [first_law] at reached
  obtain ⟨x, chosen, output⟩ := (PMF.mem_support_bind_iff ..).mp reached
  obtain ⟨only, deterministic⟩ := receipt_deterministic q bit label x
  rw [deterministic] at output
  obtain rfl := (PMF.mem_support_pure_iff ..).mp output
  have exactScore := expect_eq_const_of_le_on_support law score incumbent
    (payoffIntegrable_of_bounded _ _ (fun x => expect_abs_le_of_bounded
      (show 0 ≤ reward + 2 * forfeit + deposit alice by linarith) bounded))
    upper mean.symm x chosen
  let forced := Function.update players alice (commitFirst (players alice) x)
  have forcedOk (i) : menu.Admissible initial horizon (scheduler q) i (forced i) := by
    by_cases same : i = alice
    · subst i
      simpa only [forced, Function.update_self] using commitFirst_admissible q (covered alice) x
    · simpa only [forced, Function.update_of_ne same] using covered i
  by_contra miss
  have loss := missing_protection_strictly_suboptimal q canDrop positive penalty large deposit
    funded forced forcedOk bit label (fun e member => by
      change e ∈ (app.runRounds (scheduler q) (Function.update players alice _)
        (1 + 1) _).support at member
      rw [committed_run q players bit label 1 x chosen, deterministic] at member
      exact (PMF.mem_support_pure_iff ..).mp member ▸ miss)
  have best := sender_deviation_le_on_draw q positive penalty deposit funded a equilibrium
    publishFirst (publishFirst_admissible q) bit label
  change expect (app.runRounds (scheduler q) (Function.update players alice _) (25 + 1) _) val <
    expect (app.runRounds (scheduler q) (Function.update forced alice publishFirst) horizon _) val
    at loss
  have reset : Function.update forced alice publishFirst =
      Function.update players alice publishFirst :=
    Function.update_idem ..
  rw [committed_run q players bit label 25 x chosen, reset] at loss
  change score x < _ at loss
  rw [exactScore] at loss
  exact (not_lt_of_ge best) loss

end Vegas.Examples.LateOpeningLedger
