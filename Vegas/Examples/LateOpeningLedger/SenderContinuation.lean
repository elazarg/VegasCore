module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.SenderPacket
public import Interaction.ReactivePrivateRecall
public import Interaction.ReactiveSupportedResponse

@[expose] public section

/-! # Settled continuation value of every submitted first late response -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

theorem submitted_opening (e : app.Execution) (material : app.Submission) (bit : Bool)
    (call : material.call.packet = .opening aliceEvent aliceCandidate ⟨.bool, bit⟩) :
    app.submit e.application alice material = e.application := by
  rcases material with ⟨⟨packet, privateValue⟩, request⟩
  cases call
  rfl

/-- Every prefix following a supported first send agrees with the canonical packet
after hiding the sender’s private submission record. -/
theorem first_late_submission_rounds (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) (count : Nat) (fits : count ≤ 22) :
    let e := firstLateDecision bit label
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    ⟨some material⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      ((app.runRounds (scheduler q) p count (e.respond app alice ⟨some material⟩)).map
        (ReactiveApplication.Execution.hideRecall app alice)) =
      ((app.runRounds (scheduler q) (Function.update p alice app.silentPolicy) count
        (beforeBob bit label 0)).map (ReactiveApplication.Execution.hideRecall app alice)) := by
  intro e p chosen
  let canonical := disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)
  let quiet := Function.update p alice app.silentPolicy
  let next := e.respond app alice ⟨some material⟩
  obtain ⟨site, info⟩ := first_late_site q bit label
  obtain ⟨hist, _⟩ := (a.belief alice site).support_nonempty
  have control := first_late_history_state q bit label site info hist
  have trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨22, some alice, e⟩) :=
    control ▸ hist.1.trace
  obtain ⟨after⟩ := menu.trace_respond initial horizon (scheduler q) 22 e alice
    ⟨some material⟩ trace (menu.decodeProfile_admissible initial horizon (scheduler q)
      a.strategy alice _ trace rfl _ chosen)
  have recalled :=  countRecall_history deadlines leaks (menu.toRawTrace _ _ _ trace)
  have packet := first_late_equilibrium_packet q reward forfeit deposit positive penalty strict a
    equilibrium bit label material chosen
  have call := congrArg (fun msg : Message Player app.Payload => msg.payload.call) packet
  have submit := submitted_opening e material bit call
  have emitted := (localEnvelope_eq_of_recall deadlines leaks e recalled.1 recalled.2.1
    alice material).symm.trans packet
  have payload := congrArg Message.payload emitted
  have stored : next.network.inputs = [openingMessage bit] := by
    change e.network.inputs ++ [_] = _
    rw [emitted]
    rfl
  have stop := equilibrium_rounds_after_packet q reward forfeit deposit positive penalty strict a
    equilibrium bit (22 - count) count next (by simpa [Nat.sub_add_cancel fits] using after)
      (by rw [stored]; rfl)
  rw [stop]
  let hide := ReactiveApplication.Execution.hideRecall app alice
  have eq : hide next = hide (beforeBob bit label 0) := by
    apply ReactiveApplication.Execution.hideRecall_respond_eq app e alice material canonical submit
    change app.packet (app.submit e.application alice material) alice (e.network.known alice)
      material = app.packet e.application alice [] canonical
    exact payload.trans (firstLate_opening_packet bit label).symm
  exact app.runRounds_congr_of_unused_recall (scheduler q) quiet alice
    (by intro past view; simp [quiet]) count _ _ eq

/-- Every supported first late send, even with a different private raw representation,
has the full settled continuation value of the canonical early timing deviation. -/
theorem first_late_submission_value (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) :
    let e := firstLateDecision bit label
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    ⟨some material⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      expect (app.runRounds (scheduler q) p 22 (e.respond app alice ⟨some material⟩))
        (fun final => payoff reward forfeit deposit (app.finished final) alice) =
      timingValue q p reward forfeit deposit bit label 0 := by
  intro e p chosen
  let quiet := Function.update p alice app.silentPolicy
  let hide := ReactiveApplication.Execution.hideRecall app alice
  let next := e.respond app alice ⟨some material⟩
  have same := first_late_submission_rounds q reward forfeit deposit positive penalty strict a
    equilibrium bit label material 22 le_rfl chosen
  rw [early_timing_value]
  let val := fun z : app.Execution => payoff reward forfeit deposit (app.finished z) alice
  have means := congrArg (fun law => expect law val) same
  have paid (z : app.Execution) : val (hide z) = val z := rfl
  change expect ((app.runRounds (scheduler q) p 22 next).map hide) val =
    expect ((app.runRounds (scheduler q) quiet 22 (beforeBob bit label 0)).map hide) val at means
  simpa only [expect_map, Function.comp_def, paid] using means

/-- A type that strictly prefers the second late send waits with probability one at
her actual first late callback. All admissible private aliases of a send are covered. -/
theorem waits_of_late_preference (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who)) (bit : Bool) (label : Fin 3) :
    let e := firstLateDecision bit label
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    timingValue q p reward forfeit deposit bit label 0 < timingValue q p reward forfeit deposit
      bit label 1 → p alice (e.logs alice) (e.observe app alice) = PMF.pure ⟨none⟩ := by
  intro e p prefers
  obtain ⟨site, info⟩ := first_late_site q bit label
  apply pmf_eq_pure_of_support_subset_singleton
  rintro ⟨_ | m⟩ chosen
  · rfl
  · have score := menu.supported_response_value initial horizon (scheduler q)
      (utility := fun i s => payoff reward forfeit deposit s i) (site := site) equilibrium.1 22 e
      info
      (first_late_history_state q bit label site info) ⟨some m⟩ chosen
    simp only [ReactiveApplication.finish, ReactiveApplication.resume, PMF.pure_bind,
      expect_map, Function.comp_def] at score
    have better := first_late_value_ge_timing q bit label 1 reward forfeit deposit a equilibrium
    simp only [ReactiveApplication.finish, ReactiveApplication.resume, expect_map,
      Function.comp_def] at better
    rw [← first_late_submission_value q reward forfeit deposit positive penalty strict a
      equilibrium bit label m chosen] at prefers
    exact (not_lt_of_ge (better.trans score.ge) prefers).elim

end Vegas.Examples.LateOpeningLedger
