module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.ReceiverPrivacy
public import Vegas.Examples.LateOpeningLedger.PosteriorBound
public import GameTheoryExtensions.Math.Probability.PosteriorReward
public import Vegas.Examples.LateOpeningLedger.Interim

@[expose] public section

/-! # Bayes-optimal public replies to successful and expired native openings -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

def executionParameter (e : app.Execution) : Parameter :=
  ((e.application.config.inputs aliceInput : PublicationResult Bool).getD false, executionLabel e)

def stateParameter (s : app.ProtocolState) : Parameter :=
  s.elim (false, 0) fun c => executionParameter c.execution

private theorem terminal_parameter (q : Chance) (p : Player → app.Policy) (n : Nat)
    (e z : app.Execution) (reached : z ∈ (app.runRounds (scheduler q) p n e).support)
    (src : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (read : sourceReadout setup deadlines leaks (app.finished z) = some src) :
    (setup.parameterOutcome parameter src).1 = executionParameter e := by
  refine Prod.ext ?_ (terminal_label q p n e z reached src read)
  have kept := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) p n e z reached)
    (.inl aliceInput) (e.application.config.inputs aliceInput) rfl
  change serviceSourceReadout _ _ _ _ (some _) = _ at read
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at read
  obtain ⟨cells, decoded, rfl⟩ := Option.map_eq_some_iff.mp read
  have cell := decodeState?_agrees (terminalRefs program) z.application.config.store _
    decoded (.there (.there (.there .here)))
  change z.application.config.store (.inl aliceInput) =
    some (cells.get (.there (.there (.there .here)))) at cell
  exact congrArg (fun v : PublicationResult Bool => v.getD false)
    (Option.some.inj (cell.symm.trans kept))

/-- Gross reward of Bob's public answer conditional on Alice's publication and private draw. -/
def receiptReward (published : Bool) (draw : Parameter) : PublicationResult Answer → ℝ
  | .failure => 0
  | .success x =>
    if published then
      if x.val = 0 then 2 / 5 else if x.val = (draw.2.val : ℤ) + 1 then 1 else 0
    else if x.val = (if draw.1 then 5 else 4) then 1 else 0

private theorem reward_bounds (published : Bool) (draw : Parameter) (x : PublicationResult Answer) :
    receiptReward published draw x ∈ Set.Icc 0 1 := by
  cases x with
  | failure => exact ⟨le_rfl, zero_le_one⟩
  | success x =>
    simp only [receiptReward]
    repeat' split
    all_goals constructor <;> norm_num

private theorem gross_reply (src : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (bit published : Bool) (outcome : aliceResult (publicOutcome program src) =
      (if published then .success bit else .failure)) (reward : ℝ) :
    grossUtility reward (setup.parameterOutcome parameter src) bob =
      receiptReward published (setup.parameterOutcome parameter src).1
        (bobResult (publicOutcome program src)) := by
  change aliceResult (setup.parameterOutcome parameter src).2 = _ at outcome
  change _ = receiptReward _ _ (bobResult (setup.parameterOutcome parameter src).2)
  unfold grossUtility
  cases result : bobResult (setup.parameterOutcome parameter src).2 with
  | failure => rfl
  | success ans =>
    cases published <;> simp [outcome, receiptReward, PublicationResult.isSuccess,
      show bob ≠ alice by decide]

private theorem reply_upper (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (published : Bool) (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit label (slot == 0)],
      (afterExpiry bit label slot published).observe app bob))
    (h : (model q).InformationHistory bob site.1) (p : Player → app.Policy)
    (s : app.ProtocolState)
    (reached : s ∈ (app.finish initial horizon (scheduler q) p h.1.state).support)
    (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit bob) :
    payoff reward forfeit deposit s bob ≤ receiptReward published
      (stateParameter h.1.state) (publicAnswer s) := by
  obtain ⟨e, _, view, _, origin, finish⟩ :=
    receiver_history_origin q bit label slot published site info h
  rw [finish] at reached
  obtain ⟨z, continued, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
  unfold payoff TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  change (sourceReadout setup deadlines leaks (app.finished z)).elim 0 _ ≤ _
  cases read : sourceReadout setup deadlines leaks (app.finished z) with
  | none => exact (reward_bounds ..).1
  | some src =>
    apply le_trans (sub_le_self _ (mul_nonneg penalty (Nat.cast_nonneg _)))
    rw [gross_reply src bit published (terminal_publication q e bit label slot published view
      p 15 z continued src read), terminal_parameter q p 15 e z continued src read,
      publicAnswer_of_decode z src read, origin]
    exact le_rfl

/-- Every single answer is realizable at its gross posterior reward, including at an
unreached receipt. The implementation binds the chosen value and opens it lawfully. -/
theorem equilibrium_receipt_value_ge (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (published : Bool) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit label (slot == 0)],
      (afterExpiry bit label slot published).observe app bob))
    (x : Fin 6) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let posterior := (a.belief bob site).map fun h => stateParameter h.1.state
    expect posterior (fun d => receiptReward published d (.success (answerValue x))) ≤
      expect ((a.belief bob site).bind fun h =>
        app.finish initial horizon (scheduler q) p h.1.state)
        (fun s => payoff reward forfeit deposit s bob) := by
  intro p posterior
  let alternative := replyPlayers (answerValue x) bob
  let updated := Function.update p bob alternative
  let value := fun s => payoff reward forfeit deposit s bob
  let run := fun h : (model q).InformationHistory bob site.1 =>
    app.finish initial horizon (scheduler q) updated h.1.state
  let score := fun d => receiptReward published d (.success (answerValue x))
  have admissible := menu.decodeProfile_admissible initial horizon (scheduler q) a.strategy
  have allowed (who) : menu.Admissible initial horizon (scheduler q) who (updated who) := by
    by_cases eq : who = bob
    · subst who
      simpa only [updated, Function.update_self] using replyPlayers_admissible q x bob
    · simpa only [updated, Function.update_of_ne eq] using admissible who
  have scores : ((a.belief bob site).bind run).map value = posterior.map score := by
    rw [PMF.map_bind]
    change _ = ((a.belief bob site).map _).map score
    rw [PMF.map_comp, ← PMF.bind_pure_comp]
    apply congrArg (PMF.bind _)
    funext h
    obtain ⟨e, ⟨trace⟩, view, logged, state, finish⟩ :=
      receiver_history_origin q bit label slot published site info h
    calc
      (run h).map value = (run h).map (fun _ => score (executionParameter e)) := by
        apply map_congr_on_support
        intro s reached
        change s ∈ (app.finish initial horizon (scheduler q) updated h.1.state).support at reached
        rw [finish] at reached
        obtain ⟨z, continued, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
        have physical := congrArg ReactiveApplication.PlayerView.application view
        change e.application.playerView bob =
          (afterExpiry bit label slot published).application.playerView bob at physical
        rw [expiry_physical] at physical
        obtain ⟨src, read, outcome, answer, paid⟩ := receiver_settles_from_view q e trace bit label
          published (slot == 0) _ physical logged updated (Function.update_self ..) allowed reward
          forfeit deposit z continued
        exact paid.trans (by rw [gross_reply src bit published outcome reward, answer,
          terminal_parameter q updated 15 e z continued src read])
      _ = _ := by
        simp only [Function.comp_apply, state]
        exact PMF.map_const _ _
  have expected := congrArg (fun law : PMF ℝ => expect law id) scores
  simp only [expect_map, Function.id_comp] at expected
  have rational := ((a.isSequentialEquilibrium_iff_truncated_of_bounded _ _
    (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
    (menu.bounded initial horizon (scheduler q)) _).mp equilibrium).1
  have best := menu.sequentiallyRational_finish initial horizon (scheduler q) a p admissible
    (fun h who => congrFun (menu.restrict_decode_embedPolicy initial horizon
      (scheduler q) who (a.strategy who)) _) (fun who s => payoff reward forfeit deposit s who)
    rational bob site alternative (replyPlayers_admissible q x bob)
  exact expected ▸ best

/-- Each supported public reply at each compatible history maximizes gross posterior
reward over all six implementable answers. The claim includes histories outside the
limiting belief's support, either send time, and either lottery result. -/
theorem equilibrium_receipt_best_reply (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (published : Bool) (reward forfeit : ℝ) (deposit : Player → ℝ) (penalty : 0 ≤ forfeit)
    (funded : 0 ≤ deposit bob) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit label (slot == 0)],
      (afterExpiry bit label slot published).observe app bob))
    (h : (model q).InformationHistory bob site.1) (s : app.ProtocolState)
    (reached : s ∈ (app.finish initial horizon (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) h.1.state).support) :
    let posterior := (a.belief bob site).map fun k => stateParameter k.1.state
    ∀ x : Fin 6, expect posterior (fun d => receiptReward published d (.success (answerValue x))) ≤
      expect posterior (fun d => receiptReward published d (publicAnswer s)) := by
  classical
  intro posterior
  let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
  let belief := a.belief bob site
  let run := fun k : (model q).InformationHistory bob site.1 =>
    app.finish initial horizon (scheduler q) p k.1.state
  let replies := (run h).map publicAnswer
  let mean := fun ans => expect posterior (fun d => receiptReward published d ans)
  let value := fun z => payoff reward forfeit deposit z bob
  have bound (d ans) : |receiptReward published d ans| ≤ 1 :=
    (abs_of_nonneg (reward_bounds ..).1).trans_le (reward_bounds ..).2
  have upper : expect (belief.bind run) value ≤ expect replies mean :=
    expect_le_common_response_reward belief run (fun k => stateParameter k.1.state) publicAnswer
      replies (fun k _ => receipt_answer_law_eq q p bit label slot published site info k h)
      value (payoffIntegrable_of_bounded _ _ (receiver_payoff_abs_bound reward forfeit deposit
        penalty funded)) _ bound (fun k _ z hz =>
          reply_upper q bit label slot published site info k p z hz reward forfeit deposit
            penalty funded)
  have intMean : PayoffIntegrable replies mean := payoffIntegrable_of_bounded _ _ (C := 1)
    (fun ans => expect_abs_le_of_bounded zero_le_one (fun d => bound d ans))
  have floor (x : Fin 6) : mean (.success (answerValue x)) ≤ expect replies mean :=
    (equilibrium_receipt_value_ge q bit label slot published reward forfeit deposit a equilibrium
      site info x).trans upper
  have ceiling (ans : PublicationResult Answer) (_ : ans ∈ replies.support) :
      mean ans ≤ expect replies mean := by
    cases ans with
    | failure =>
      have nonnegative : 0 ≤ mean (.success (answerValue 0)) := by
        rw [← expect_constant posterior 0]
        exact expect_mono (fun d _ => (reward_bounds ..).1) (payoffIntegrable_constant ..)
          (payoffIntegrable_of_finite ..)
      simpa only [mean, receiptReward, expect_constant] using nonnegative.trans (floor 0)
    | success ans =>
      let x : Fin 6 := ⟨ans.val.toNat, by have hi := ans.property.2; omega⟩
      have repr : answerValue x = ans := Subtype.ext (Int.toNat_of_nonneg ans.property.1)
      rw [← repr]
      exact floor x
  have hit := expect_eq_const_of_le_on_support replies mean _ intMean ceiling rfl (publicAnswer s)
    ((PMF.mem_support_map_iff ..).2 ⟨s, reached, rfl⟩)
  exact fun x => (floor x).trans_eq hit.symm

/-- After acceptance only Safe and the three label guesses can be optimal. After expiry
only the two bit guesses can be optimal, including when both have posterior mass one half. -/
theorem best_reply_shape (posterior : PMF Parameter) (published : Bool)
    (reply : PublicationResult Answer)
    (best : ∀ x : Fin 6, expect posterior (fun d => receiptReward published d
      (.success (answerValue x))) ≤ expect posterior (fun d => receiptReward published d reply)) :
    ∃ x : Fin 6, reply = .success (answerValue x) ∧
      (if published then x.val < 4 else 4 ≤ x.val) := by
  classical
  by_contra! bad
  have zero (d : Parameter) : receiptReward published d reply = 0 := by
    cases reply with
    | failure => rfl
    | success ans =>
      let x : Fin 6 := ⟨ans.val.toNat, by have := ans.property.2; omega⟩
      have repr : answerValue x = ans := Subtype.ext (Int.toNat_of_nonneg ans.property.1)
      have eq : ans.val = (x.val : ℤ) := congrArg Subtype.val repr.symm
      have ex := bad x (congrArg PublicationResult.success repr.symm)
      have hi := d.2.isLt
      cases published
      · simp only [Bool.false_eq_true, ↓reduceIte] at ex
        simp only [receiptReward, Bool.false_eq_true, ↓reduceIte, eq]
        split <;> split <;> first | rfl | omega
      · simp only [↓reduceIte] at ex
        simp only [receiptReward, ↓reduceIte, eq]
        split <;> first | omega | split <;> first | omega | rfl
  simp only [zero, expect_constant] at best
  cases published
  · have one (d : Parameter) :
        receiptReward false d (.success (answerValue 4)) +
          receiptReward false d (.success (answerValue 5)) = 1 := by
      obtain ⟨b, l⟩ := d
      cases b <;> norm_num [receiptReward, answerValue]
    have sum := expect_add_of_finite posterior
      (fun d => receiptReward false d (.success (answerValue 4)))
      (fun d => receiptReward false d (.success (answerValue 5)))
    simp only [one, expect_constant] at sum
    linarith [best 4, best 5]
  · have pos := best 0
    norm_num [receiptReward, answerValue, expect_constant] at pos

end Vegas.Examples.LateOpeningLedger
