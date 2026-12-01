module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerInterim
public import Vegas.Examples.LateOpeningLedgerReceiptTiming
public import Vegas.Examples.LateOpeningLedgerDrawIncentives

@[expose] public section

/-! # The two late timing lotteries as unilateral sender deviations -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

private theorem before_binding_rounds (q : Chance) (left right : Player → app.Policy)
    (same : left alice = right alice) (n : Nat) (e : app.Execution)
    (early : e.environmentRecall.length + n ≤ 11)
    (apart : e.environmentRecall.length + n ≤ 4 ∨ 4 < e.environmentRecall.length) :
    app.runRounds (scheduler q) left n e = app.runRounds (scheduler q) right n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have first : app.round (scheduler q) left e = app.round (scheduler q) right e := by
      unfold ReactiveApplication.round
      apply bind_congr_on_support _
      intro cmd chosen
      unfold ReactiveApplication.dispatch
      apply congrArg (PMF.bind _)
      cases cmd with
      | activate who =>
        rcases activation_position q _ _ who chosen with ⟨rfl, _⟩ | ⟨_, bad⟩
        · funext next
          change ((left alice _ _).map _) = ((right alice _ _).map _)
          rw [same]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at bad
          omega
      | _ => rfl
    simp only [ReactiveApplication.runRounds, ← first]
    apply bind_congr_on_support _
    intro next reached
    apply ih next <;> rw [app.round_environmentRecall_length (scheduler q) left e next reached] <;>
      omega

private theorem interim_round (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let changed := Function.update players alice (latePlayers bit slot alice)
    app.round (scheduler q) changed (beforeBob bit label slot) =
      PMF.pure (bobObserved bit label slot (slot == 0)) := by
  intro players changed
  let e := beforeBob bit label slot
  let ids : Finset (MessageId Player) := if slot == 0 then {(alice, 0)} else ∅
  let activated := e.sampledActivation app bob ids
  have selected : (scheduler q e.environmentRecall (e.observeEnvironment app)) =
      PMF.pure (.activate bob) := rfl
  have sample : leaks bob (e.observationContext app) = PMF.pure ids := by fin_cases slot <;> rfl
  have moved : e.environmentStep app (.activate bob) = PMF.pure activated := by
    rw [ReactiveApplication.Execution.activation_samples]
    change (leaks bob _).map _ = _
    rw [sample, PMF.pure_map]
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q) _
    (initialPhysical_supported bit label)
  have reached : e ∈ (app.runRounds (scheduler q) (latePlayers bit slot) 4
      (initialExecution bit label)).support := by
    rw [beforeBob_run]
    exact (PMF.mem_support_pure_iff ..).2 rfl
  obtain ⟨atFour⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q)
    (latePlayers bit slot) (latePlayers_admissible q bit slot) 22 4 _ e initialTrace reached
  obtain ⟨trace⟩ := menu.trace_environment initial horizon (scheduler q) 21 e activated
    (.activate bob) atFour (by rw [selected]; simp) (by rw [moved]; simp)
  let h : (menu.protocol initial horizon (scheduler q)).History := ⟨_, trace⟩
  obtain ⟨site, observed⟩ := (model q).exists_informationSite_of_active bob h
    (by change ¬ ((21 : Nat) = 0 ∧ _); simp) rfl
  have past : activated.logs bob = [] := by fin_cases slot <;> rfl
  have info : site.1 = some ([], activated.observe app bob) := by
    rw [← past]
    exact observed.trans (menu.info initial horizon (scheduler q) bob trace)
  have quiet := equilibrium_interim_silence q reward forfeit deposit penalty strict a equilibrium
    site (activated.observe app bob) info (by fin_cases slot <;> rfl)
  change app.round (scheduler q) changed e = _
  rw [ReactiveApplication.round, selected, PMF.pure_bind, ReactiveApplication.dispatch, moved,
    PMF.pure_bind]
  change ((changed bob (activated.logs bob) (activated.observe app bob)).map _) = _
  rw [past, show changed bob = players bob from Function.update_of_ne (by decide : bob ≠ alice) _ _]
  change ((menu.decodeProfile initial horizon (scheduler q) a.strategy bob [] _).map _) = _
  rw [quiet, PMF.pure_map]
  rfl

/-- Against any raw equilibrium receiver, Alice alone can choose either late timing.
Both produce the same inclusion lottery, with the indicated distinct pending observations. -/
theorem unilateral_late_lottery (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    app.runRounds (scheduler q) (Function.update players alice (latePlayers bit slot alice)) 11
      (initialExecution bit label) =
      mix q.1 q.2.1 q.2.2 (PMF.pure (afterExpiry bit label slot true))
        (PMF.pure (afterExpiry bit label slot false)) := by
  intro players
  let orig := latePlayers bit slot
  let changed := Function.update players alice (orig alice)
  have own : changed alice = orig alice := Function.update_self ..
  let start := initialExecution bit label
  let after := bobObserved bit label slot (slot == 0)
  have first := before_binding_rounds q changed orig own 4 start (by change 4 ≤ 11; decide)
    (Or.inl (by rfl))
  have afterCursor : after.environmentRecall.length = 5 := by fin_cases slot <;> rfl
  have last := before_binding_rounds q changed orig own 6 after (by omega) (Or.inr (by omega))
  rw [← initialized_expiry, show 11 = 4 + 7 from rfl, ReactiveApplication.runRounds_add,
    ReactiveApplication.runRounds_add]
  change (app.runRounds (scheduler q) changed 4 start).bind _ = _
  rw [first, show app.runRounds (scheduler q) orig 4 start = _ from beforeBob_run q bit label slot,
    PMF.pure_bind, PMF.pure_bind, ReactiveApplication.runRounds, ReactiveApplication.runRounds,
    interim_round q bit label slot reward forfeit deposit penalty strict a equilibrium,
    bob_round, PMF.pure_bind, PMF.pure_bind]
  exact last

end Vegas.Examples.LateOpeningLedger
