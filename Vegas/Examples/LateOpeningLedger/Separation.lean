module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiptAncestry

@[expose] public section

/-! # Fixed-forfeit separation on the initialized native ledger -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- With a profitable and fallible late opening, a large forfeit forces two
sender labels to separate. Consistent receiver beliefs then contradict the
posterior bounds required to implement the intended typed outcome law. -/
theorem no_preserving_equilibrium_of_late_service (q : Chance) (offers : 0 < q.1)
    (drops : q.1 < 1) (reward forfeit : ℝ) (positive : 0 < reward) (penalty : 0 ≤ forfeit)
    (costly : reward < q.1 * forfeit)
    (profitable : reward / 2 < q.1 * reward - (1 - q.1) * forfeit)
    (deposit : Player → ℝ) (fund : reward + 2 * forfeit < deposit alice)
    (strict : 1 + forfeit < deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    (app.roundsFrom initial (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
      (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
        prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  intro law
  obtain ⟨bit, early, late, _, sends, waits, lastSend⟩ := equilibrium_timing_separates q offers
    drops reward forfeit positive penalty costly deposit fund strict a equilibrium
  obtain ⟨first, seen, _⟩ := receipt_history q bit early 0 true offers
  obtain ⟨second, blind, _⟩ := receipt_history q bit late 1 true offers
  obtain ⟨yf, xs, labelY, labelX, forced⟩ := preserving_crossed_continuation q offers drops
    reward forfeit positive.le penalty profitable deposit (by linarith) strict a equilibrium law
    bit early late first second seen blind
  obtain ⟨x, ax, xState⟩ := successful_receipt_ancestor q bit late 1 second blind xs
  obtain ⟨y, ay, yState⟩ := successful_receipt_ancestor q bit early 0 first seen yf
  rw [labelX] at xState
  rw [labelY] at yState
  obtain ⟨xf, pathX⟩ := first_matching_receipt q offers reward forfeit positive.le penalty
    deposit fund strict a equilibrium bit early x xState first seen sends
  obtain ⟨ys, pathY⟩ := second_matching_receipt q offers reward forfeit positive.le penalty
    deposit fund strict a equilibrium bit late y yState second blind waits lastSend
  exact seen_receipt_unreachable_after_wait q reward forfeit deposit penalty strict a equilibrium
    bit late early y yState first seen yf _ waits (forced x y xf ys ay ax pathX pathY)

/-- A forfeit of three times the reward range fails at 99 percent late service
even with full count auditing and strictly adequate traffic deposits. -/
theorem triple_forfeit_separation (deposit : Player → ℝ)
    (fund : 14 < deposit alice) (strict : 7 < deposit bob) :
    let q : Chance := ⟨99/100, by constructor <;> norm_num⟩
    ∀ a : (model q).BehavioralAssessment,
      a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
        (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
        (fun who h => payoff 2 6 deposit h.state who) →
      (app.roundsFrom initial (scheduler q)
        (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
        (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
          prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  intro q a eq
  apply no_preserving_equilibrium_of_late_service q (by norm_num [q]) (by norm_num [q]) 2 6
    (by norm_num) (by norm_num) (by norm_num [q]) (by norm_num [q]) deposit
    (by linarith) (by linarith) a eq

/-- No raw sequential equilibrium reproduces the typed readout of any intended
sequential equilibrium at the triple-range forfeit and the stated service rate. -/
theorem triple_forfeit_excludes_intended (deposit : Player → ℝ)
    (fund : 14 < deposit alice) (strict : 7 < deposit bob)
    (source : setup.intendedModel.BehavioralAssessment)
    (selected : setup.IntendedSequentialEquilibrium parameter (grossUtility 2) source) :
    let q : Chance := ⟨99/100, by constructor <;> norm_num⟩
    ∀ a : (model q).BehavioralAssessment,
      a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
        (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
        (fun who h => payoff 2 6 deposit h.state who) →
      (app.roundsFrom initial (scheduler q)
        (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
        (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
      (setup.intendedModel.runBehavioralTerminalFrom setup.intended_bounded.wellFoundedHistories
        source.strategy setup.intendedProtocol.initHistory).map (fun h => setup.protocolReadout
          h.state) := by
  intro _ a eq
  rw [intended_safe_readout 2 source selected]
  exact triple_forfeit_separation deposit fund strict a eq

/-- For each fixed forfeit above the reward, the same native game and same reward
admit an inclusion rate strictly below one which defeats implementation. The rate
works for every pair of strictly funded deposits. -/
theorem some_late_service_defeats_forfeit (reward forfeit : ℝ)
    (positive : 0 < reward) (large : reward < forfeit) :
    ∃ q : Chance, 0 < q.1 ∧ q.1 < 1 ∧ ∀ deposit : Player → ℝ,
      reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      ∀ a : (model q).BehavioralAssessment,
        a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
          (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
          (fun who h => payoff reward forfeit deposit h.state who) →
        (app.roundsFrom initial (scheduler q)
          (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
          (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  have paid := positive.trans large
  have sum : 0 < reward + forfeit := by linarith
  obtain ⟨rate, lower, upper⟩ := exists_between (max_lt
    ((div_lt_one paid).2 large) ((div_lt_one sum).2
      (show forfeit + reward / 2 < reward + forfeit by linarith)))
  have cost := (div_lt_iff₀ paid).1 ((le_max_left ..).trans_lt lower)
  have profit := (div_lt_iff₀ sum).1 ((le_max_right ..).trans_lt lower)
  have offers := (div_pos positive paid).trans ((le_max_left ..).trans_lt lower)
  refine ⟨⟨rate, offers.le, upper.le⟩, offers, upper, fun dep funded strict a eq => ?_⟩
  apply no_preserving_equilibrium_of_late_service _ offers upper reward forfeit positive paid.le
    cost _ dep funded strict a eq
  change reward / 2 < rate * reward - (1 - rate) * forfeit
  linarith only [profit]

/-- No fixed nonnegative forfeit implements all these initialized ledgers, even
with sender reward restricted to two values at most two. For each forfeit the
service rate and reward are chosen before the traffic deposits and assessment. -/
theorem no_uniform_native_forfeit (forfeit : ℝ) (nonnegative : 0 ≤ forfeit) :
    ∃ (reward : ℝ) (q : Chance), (reward = 2 ∨ reward = 1 / 2) ∧ 0 < q.1 ∧ q.1 < 1 ∧
      ∀ deposit : Player → ℝ, reward + 2 * forfeit < deposit alice → 1 + forfeit < deposit bob →
      ∀ a : (model q).BehavioralAssessment,
        a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
          (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
          (fun who h => payoff reward forfeit deposit h.state who) →
        (app.roundsFrom initial (scheduler q)
          (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
          (fun e => sourceReadout setup deadlines leaks (app.finished e)) ≠
            prior.map fun d => some (finalConfig d.1 d.2 true safe true) := by
  by_cases small : forfeit < 1
  · let q : Chance := ⟨1 / 2, by constructor <;> norm_num⟩
    refine ⟨2, q, Or.inl rfl, by norm_num [q], by norm_num [q], fun dep funded strict a eq => ?_⟩
    apply no_preserving_equilibrium_of_small_forfeit q (by norm_num [q]) (by norm_num [q])
      2 forfeit nonnegative (by linarith) dep (by linarith) strict a eq
  · obtain ⟨q, offers, drops, defeats⟩ := some_late_service_defeats_forfeit (1/2) forfeit
      (by norm_num) (by linarith)
    exact ⟨1/2, q, Or.inr rfl, offers, drops, defeats⟩

end Vegas.Examples.LateOpeningLedger
