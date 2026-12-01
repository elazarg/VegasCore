module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.LabelGuess
public import GameTheory.Math.Probability.Bounds

@[expose] public section

/-! # The probability of a correct private-label guess after late acceptance -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- A decoded answer names the actual private label of this draw. -/
def correctLabelGuess : Set app.ProtocolState := {s | ∃ source answer,
  sourceReadout setup deadlines leaks s = some source ∧
  bobResult (publicOutcome program source) = .success answer ∧
  answer.val = ((setup.parameterOutcome parameter source).1.2.val : ℤ) + 1}

theorem terminal_publication (q : Chance) (e : app.Execution)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool)
    (view : e.observe app bob = (afterExpiry bit label slot published).observe app bob)
    (players : Player → app.Policy) (n : ℕ) (final : app.Execution)
    (visited : final ∈ (app.runRounds (scheduler q) players n e).support)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    aliceResult (publicOutcome program source) =
      (if published then .success bit else .failure) := by
  have read := congrArg (fun v : app.PlayerView =>
    v.application.publicView.observation.store (.inr aliceEvent)) view
  change nativeGraph.publicStore e.application.config.store (.inr aliceEvent) =
    nativeGraph.publicStore (afterExpiry bit label slot published).application.config.store
      (.inr aliceEvent) at read
  rw [nativeGraph.publicStore_of_public _ _ (by decide),
    nativeGraph.publicStore_of_public _ _ (by decide)] at read
  have kept := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players n e final visited)
    (.inr aliceEvent) (if published then .success bit else .failure)
    (read.trans (expiry_publication bit label slot published))
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, stored, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have result := decodeState?_agrees (terminalRefs program) final.application.config.store _
    stored alicePublication
  change final.application.config.store (.inr aliceEvent) =
    some (cells.get alicePublication) at result
  exact Option.some.inj (result.symm.trans kept)

/-- If the largest posterior label mass is m, the probability of a correct decoded label
guess is at least (5m − 2)/3. The bound also applies at unreached information sets. -/
theorem equilibrium_correct_guess_probability (q : Chance) (bit : Bool) (representative : Fin 3)
    (slot : Fin 2) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (site : (model q).InformationSite bob)
    (seen : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob)) (guess : Fin 3) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let law := (a.belief bob site).bind fun h => app.finish initial horizon (scheduler q)
      players h.1.state
    let labels := (a.belief bob site).map fun h => stateLabel h.1.state
    (5 * (labels guess).toReal - 2) / 3 ≤ (law.toOuterMeasure correctLabelGuess).toReal := by
  classical
  intro players law labels
  let value := fun s => payoff reward forfeit deposit s bob
  have lower := equilibrium_success_value_ge_label q bit representative slot reward forfeit
    deposit a equilibrium site seen guess
  change (labels guess).toReal ≤ expect law value at lower
  by_cases small : (labels guess).toReal ≤ 2 / 5
  · linarith [ENNReal.toReal_nonneg (a := law.toOuterMeasure correctLabelGuess)]
  have integrable : PayoffIntegrable law value := by
    by_contra undefined
    rw [expect_of_not_payoffIntegrable undefined] at lower
    linarith
  have ceiling := expect_le_add_event_gap law correctLabelGuess (fun _ => 2 / 5) value (3 / 5)
    (payoffIntegrable_constant ..) integrable (fun s hs outside => ?_) (fun s _ _ => by
      have hi := receiver_payoff_le_one reward forfeit deposit penalty funded s
      change payoff reward forfeit deposit s bob ≤ _
      linarith)
  · rw [expect_constant] at ceiling
    linarith
  · obtain ⟨h, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp hs
    obtain ⟨before, _, view, _, _, finish⟩ :=
      receiver_history_origin q bit representative slot true site seen h
    change s ∈ (app.finish initial horizon (scheduler q) players h.1.state).support at reached
    rw [finish] at reached
    obtain ⟨final, visited, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
    unfold value payoff TerminalAudit.utility
    apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
    change (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _ ≤ _
    cases decoded : sourceReadout setup deadlines leaks (app.finished final) with
    | none => norm_num
    | some source =>
      apply le_trans (sub_le_self _ (mul_nonneg penalty (Nat.cast_nonneg _)))
      have opened := terminal_publication q before bit representative slot true view players 15
        final visited source decoded
      change aliceResult (setup.parameterOutcome parameter source).2 = .success bit at opened
      unfold grossUtility
      split
      · norm_num
      · rename_i answer given
        simp only [show bob ≠ alice by decide, ↓reduceIte, opened, PublicationResult.isSuccess]
        have wrong : answer.val ≠ ((setup.parameterOutcome parameter source).1.2.val : ℤ) + 1 :=
          fun hit => outside ⟨source, answer, decoded, given, hit⟩
        rw [ite_eq_right wrong]
        split <;> norm_num

end Vegas.Examples.LateOpeningLedger
