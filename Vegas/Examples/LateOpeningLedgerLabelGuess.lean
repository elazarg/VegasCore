module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerReceiverRationality

@[expose] public section

/-! # Label guesses at successful late publications -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

abbrev labelInput : nativeGraph.InputId := ⟨1, by decide⟩

def executionLabel (e : app.Execution) : Fin 3 :=
  let value : Label := e.application.config.inputs labelInput
  ⟨value.val.toNat, by have lo := value.property.1; have hi := value.property.2; omega⟩

def stateLabel (state : app.ProtocolState) : Fin 3 :=
  state.elim 0 fun c => executionLabel c.execution

private theorem terminal_label (q : Chance) (players : Player → app.Policy)
    (count : Nat) (e final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players count e).support)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    (setup.parameterOutcome parameter source).1.2 = executionLabel e := by
  have input := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players count e final reached)
    (.inl labelInput) (e.application.config.inputs labelInput) rfl
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have cell := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read (.there (.there (.there (.there .here))))
  change final.application.config.store (.inl labelInput) =
    some (cells.get (.there (.there (.there (.there .here))))) at cell
  apply Fin.ext
  exact congrArg (fun x : Label => x.val.toNat) (Option.some.inj (cell.symm.trans input))

private def labelGuess (label : Fin 3) : Fin 6 :=
  ⟨label.val + 1, by have := label.isLt; omega⟩

private theorem guess_score (q : Chance) (bit : Bool) (representative : Fin 3)
    (slot : Fin 2) (guess : Fin 3) (e : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (view : e.observe app bob = (afterExpiry bit representative slot true).observe app bob)
    (recalled : e.logs bob = [bobObservationRecord bit representative (slot == 0)])
    (players : Player → app.Policy)
    (reply : players bob = replyPlayers (answerValue (labelGuess guess)) bob)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (reward forfeit : ℝ) (deposit : Player → ℝ) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players 15 e).support) :
    payoff reward forfeit deposit (app.finished final) bob =
      if guess = executionLabel e then 1 else 0 := by
  have physical := congrArg ReactiveApplication.PlayerView.application view
  change e.application.playerView bob =
    (afterExpiry bit representative slot true).application.playerView bob at physical
  rw [expiry_physical] at physical
  obtain ⟨source, decoded, opened, answered, paid⟩ := receiver_settles_from_view q e trace bit
    representative true (slot == 0) _ physical recalled players reply allowed reward forfeit
    deposit final reached
  have known := terminal_label q players 15 e final reached source decoded
  change aliceResult (setup.parameterOutcome parameter source).2 = .success bit at opened
  change bobResult (setup.parameterOutcome parameter source).2 = _ at answered
  rw [paid, grossUtility, answered]
  simp only [show bob ≠ alice by decide, ↓reduceIte, opened, PublicationResult.isSuccess]
  change (if (answerValue (labelGuess guess)).val = 0 then (2 : ℝ) / 5
    else if (answerValue (labelGuess guess)).val = _ then 1 else 0) = _
  rw [known]
  have repr : (answerValue (labelGuess guess)).val = (guess.val : Int) + 1 := by
    change ((guess.val + 1 : Nat) : Int) = _; omega
  rw [repr, ite_eq_right (by have := Int.natCast_nonneg guess.val; omega)]
  congr 1
  exact propext ⟨fun same => Fin.ext (by omega), fun same => by rw [same]⟩

/-- At a successful late opening, each label guess offers the receiver exactly the
posterior probability of that label. Sequential rationality gives him at least the largest
of these probabilities, for the belief on his actual raw information set. -/
theorem equilibrium_success_value_ge_label (q : Chance) (bit : Bool) (representative : Fin 3)
    (slot : Fin 2) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (assessment : (model q).BehavioralAssessment)
    (equilibrium : assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial
      horizon (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob)
    (observed : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob)) (guess : Fin 3) :
    let players := menu.decodeProfile initial horizon (scheduler q) assessment.strategy
    let belief := assessment.belief bob site
    ((belief.map (fun h => stateLabel h.1.state)) guess).toReal ≤
      expect (belief.bind fun h => app.finish initial horizon (scheduler q) players h.1.state)
        (fun state => payoff reward forfeit deposit state bob) := by
  intro players belief
  let value := fun state => payoff reward forfeit deposit state bob
  let score := fun label : Fin 3 => if guess = label then (1 : ℝ) else 0
  let alternative := replyPlayers (answerValue (labelGuess guess)) bob
  let updated := Function.update players bob alternative
  let run := fun h : (model q).InformationHistory bob site.1 =>
    app.finish initial horizon (scheduler q) updated h.1.state
  have admissible := menu.decodeProfile_admissible initial horizon (scheduler q)
    assessment.strategy
  have covered (who : Player) :
      menu.Admissible initial horizon (scheduler q) who (updated who) := by
    by_cases same : who = bob
    · subst who
      simpa only [updated, Function.update_self] using
        replyPlayers_admissible q (labelGuess guess) bob
    · simpa only [updated, Function.update_of_ne same] using admissible who
  let labels := belief.map fun h => stateLabel h.1.state
  have scores : ((belief.bind run).map value) = labels.map score := by
    rw [PMF.map_bind]
    change _ = (belief.map _).map score
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    apply congrArg (PMF.bind belief)
    funext h
    obtain ⟨before, ⟨trace⟩, view, logged, current, finish⟩ :=
      receiver_history_origin q bit representative slot true site observed h
    calc
      (run h).map value = (run h).map (fun _ => score (executionLabel before)) := by
        apply map_congr_on_support
        intro state supported
        change state ∈ (app.finish initial horizon (scheduler q) updated h.1.state).support
          at supported
        rw [finish] at supported
        obtain ⟨final, continued, rfl⟩ := (PMF.mem_support_map_iff ..).mp supported
        exact guess_score q bit representative slot guess before trace view logged updated
          (Function.update_self ..) covered reward forfeit deposit final continued
      _ = _ := by
        simp only [Function.comp_apply, current]
        exact PMF.map_const _ _
  have expected := congrArg (fun law : PMF ℝ => expect law id) scores
  simp only [expect_map, Function.id_comp] at expected
  have exactValue : expect (belief.bind run) value = (labels guess).toReal := by
    calc
      _ = expect labels score := expected
      _ = _ := (expect_ite_eq labels guess 1).trans (mul_one _)
  have rational := ((assessment.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
    (menu.bounded initial horizon (scheduler q)) _).mp equilibrium).1
  have best := menu.sequentiallyRational_finish initial horizon (scheduler q) assessment players
    admissible (fun h who => congrFun (menu.restrict_decode_embedPolicy initial horizon
      (scheduler q) who (assessment.strategy who)) _)
    (fun who s => payoff reward forfeit deposit s who)
    rational bob site alternative (replyPlayers_admissible q (labelGuess guess) bob)
  exact exactValue ▸ best

/-- Excluding one of three labels puts at least half of the posterior on some guess. -/
theorem half_mass_of_missing_label (labels : PMF (Fin 3)) (missing : Fin 3)
    (absent : missing ∉ labels.support) : ∃ guess, 1 / 2 ≤ (labels guess).toReal := by
  have total := pmf_weight_tsum_one labels
  rw [tsum_fintype, Fin.sum_univ_three] at total
  have zero : (labels missing).toReal = 0 := by
    rw [PMF.mem_support_iff, not_ne_iff] at absent
    rw [absent, ENNReal.toReal_zero]
  by_contra lack
  push Not at lack
  have a := lack 0
  have b := lack 1
  have c := lack 2
  fin_cases missing <;> norm_num at zero <;> linarith

/-- A posterior that rules out one label makes sure play of Safe incompatible with
raw sequential equilibrium. The expected value is at least one half; Safe earns at
most two fifths including all audit and forfeit deductions. -/
theorem equilibrium_missing_label_excludes_sure_safe (q : Chance) (bit : Bool)
    (representative : Fin 3) (slot : Fin 2) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (penalty : 0 ≤ forfeit) (funded : 0 ≤ deposit bob)
    (assessment : (model q).BehavioralAssessment)
    (equilibrium : assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial
      horizon (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who final => payoff reward forfeit deposit final.state who))
    (site : (model q).InformationSite bob)
    (observed : site.1 = some ([bobObservationRecord bit representative (slot == 0)],
      (afterExpiry bit representative slot true).observe app bob))
    (missing : Fin 3)
    (absent : missing ∉
      ((assessment.belief bob site).map (fun h => stateLabel h.1.state)).support) :
    let players := menu.decodeProfile initial horizon (scheduler q) assessment.strategy
    let law := (assessment.belief bob site).bind fun h =>
      app.finish initial horizon (scheduler q) players h.1.state
    1 / 2 ≤ expect law (fun s => payoff reward forfeit deposit s bob) ∧
      ∃ s ∈ law.support, ∃ source, sourceReadout setup deadlines leaks s = some source ∧
        bobResult (publicOutcome program source) ≠ .success safe := by
  intro players law
  obtain ⟨guess, mass⟩ := half_mass_of_missing_label _ missing absent
  have floor := mass.trans (equilibrium_success_value_ge_label q bit representative slot reward
    forfeit deposit assessment equilibrium site observed guess)
  let value := fun s => payoff reward forfeit deposit s bob
  change 1 / 2 ≤ expect law value at floor
  refine ⟨floor, ?_⟩
  by_contra onlySafe
  push Not at onlySafe
  have integrable : PayoffIntegrable law value := by
    by_contra undefined
    rw [expect_of_not_payoffIntegrable undefined] at floor
    norm_num at floor
  have ceiling := expect_le_const law value integrable (2 / 5) fun s member => by
    unfold value payoff TerminalAudit.utility
    apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
    change (sourceReadout setup deadlines leaks s).elim 0 _ ≤ _
    cases read : sourceReadout setup deadlines leaks s with
    | none => norm_num
    | some source =>
      apply le_trans (sub_le_self _ (mul_nonneg penalty (Nat.cast_nonneg _)))
      have answer := onlySafe s member source read
      change bobResult (setup.parameterOutcome parameter source).2 = .success safe at answer
      unfold grossUtility
      rw [answer]
      simp only [show bob ≠ alice by decide, ↓reduceIte]
      split <;> first | exact le_rfl | split <;> norm_num [safe, answerValue] at *
  linarith

end Vegas.Examples.LateOpeningLedger
