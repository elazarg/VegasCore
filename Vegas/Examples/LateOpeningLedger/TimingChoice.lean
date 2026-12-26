module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.LastSend

@[expose] public section

/-! # Separation of sender types by their native equilibrium timing -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- If a supported first late response waits, it must attain the value of sending at
the second opportunity. When never sending is strictly inferior, every supported
second response then transmits a packet. -/
theorem supported_wait_timing (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (costly : reward < q.1 * forfeit) (deposit : Player → ℝ)
    (fund : reward + 2 * forfeit < deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) (bit : Bool) (label : Fin 3) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := firstLateDecision bit label
    let last := secondLateDecision bit label 1 false
    ⟨none⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      timingValue q p reward forfeit deposit bit label 0 ≤ timingValue q p reward forfeit
        deposit bit label 1 ∧
      ⟨none⟩ ∉ (p alice (last.logs alice) (last.observe app alice)).support := by
  intro p e last wait
  let val := fun z : app.Execution => payoff reward forfeit deposit (app.finished z) alice
  let score := fun x : app.Action => expect (app.runRounds (scheduler q) p 18
    (last.respond app alice x)) val
  let law := p alice (last.logs alice) (last.observe app alice)
  let late := timingValue q p reward forfeit deposit bit label 1
  have funded : 0 ≤ deposit alice := by linarith
  have never := last_silence_value_le q reward forfeit deposit positive penalty funded p
    (menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy) bit label
  change score ⟨none⟩ ≤ reward - forfeit at never
  have floor := timing_lower_bound q offers drops reward forfeit deposit positive penalty
    funded strict a equilibrium bit label 1
  change _ ≤ late at floor
  have loss : score ⟨none⟩ < late := by linarith
  have cap : ∀ x ∈ law.support, score x ≤ late := by
    rintro ⟨_ | m⟩ chosen
    · exact loss.le
    · exact (last_submission_value q reward forfeit deposit positive penalty fund strict a
        equilibrium bit label m chosen).le
  have bound (z) : |val z| ≤ reward + 2 * forfeit + deposit alice :=
    sender_payoff_abs_bound positive penalty deposit funded _
  have integrable := payoffIntegrable_of_bounded law score (C := reward + 2 * forfeit +
    deposit alice) fun x => expect_abs_le_of_bounded (by linarith) bound
  have upper := expect_le_const law score integrable late cap
  obtain ⟨site, info⟩ := first_late_site q bit label
  have chosen := menu.supported_response_value initial horizon (scheduler q)
    (utility := fun i s => payoff reward forfeit deposit s i) (site := site) equilibrium.1 22 e info
    (first_late_history_state q bit label site info) ⟨none⟩ wait
  change expect (app.finish initial horizon (scheduler q) p
    (some ⟨22, none, beforeBob bit label 1⟩)) _ = _ at chosen
  simp only [ReactiveApplication.finish, ReactiveApplication.resume, PMF.pure_bind,
    expect_map, Function.comp_def] at chosen
  rw [waiting_continuation q bit label reward forfeit deposit penalty strict a equilibrium]
    at chosen
  have avg := expect_bind_tower_bounded law
    (fun x => app.runRounds (scheduler q) p 18 (last.respond app alice x)) val bound
  change expect _ _ = expect law score at avg
  rw [avg] at chosen
  have attainable (slot) := first_late_value_ge_timing q bit label slot reward forfeit deposit
    a equilibrium
  simp only [ReactiveApplication.finish, ReactiveApplication.resume, expect_map,
    Function.comp_def] at attainable
  have best (slot) : timingValue q p reward forfeit deposit bit label slot ≤ expect law score :=
    (attainable slot).trans_eq chosen.symm
  have equal : expect law score = late := le_antisymm upper (best 1)
  refine ⟨(best 0).trans upper, ?_⟩
  intro withheld
  exact loss.ne (expect_eq_const_of_le_on_support law score late integrable cap equal _ withheld)

/-- For some bit, two private labels separate completely. One transmits at the first
late opportunity. The other waits there and transmits at the last opportunity. These
are restrictions on the actual decoded behavioral strategy, including unreached sites. -/
theorem equilibrium_timing_separates (q : Chance) (offers : 0 < q.1) (drops : q.1 < 1)
    (reward forfeit : ℝ) (positive : 0 < reward) (penalty : 0 ≤ forfeit)
    (costly : reward < q.1 * forfeit) (deposit : Player → ℝ)
    (fund : reward + 2 * forfeit < deposit alice) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let play := fun e : app.Execution => p alice (e.logs alice) (e.observe app alice)
    ∃ bit early late, early ≠ late ∧ ⟨none⟩ ∉ (play (firstLateDecision bit early)).support ∧
      play (firstLateDecision bit late) = PMF.pure ⟨none⟩ ∧
      ⟨none⟩ ∉ (play (secondLateDecision bit late 1 false)).support := by
  intro p play
  obtain ⟨bit, early, late, hi, lo⟩ := opposite_timing_preferences q offers drops reward
    forfeit positive deposit penalty (by linarith) strict a equilibrium
  have distinct : early ≠ late := fun same => (same ▸ hi).not_gt lo
  have waits := waits_of_late_preference q reward forfeit deposit positive.le penalty fund a
    equilibrium bit late lo
  have holds (label) := supported_wait_timing q offers drops reward forfeit positive.le penalty
    costly deposit fund strict a equilibrium bit label
  exact ⟨bit, early, late, distinct, fun h => hi.not_ge ((holds early h).1), waits,
    (holds late (by rw [waits]; simp)).2⟩

end Vegas.Examples.LateOpeningLedger
