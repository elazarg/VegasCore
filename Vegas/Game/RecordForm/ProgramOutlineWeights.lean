module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Decision
public import Vegas.Game.RecordForm.ProgramOutline

@[expose] public section

/-! # The weights of the plays of a program

A step in which nobody leaves carries the weight of a play along
(`Vegas.ProgramOutline.weight_mul_choices`, `Vegas.ProgramOutline.weight_mul_chance`). Every play
comes from one play by such a step, so the weights of many plays can be collected before the step or
after it (`Vegas.ProgramOutline.tsum_moves`). When a player omits its action, the plays keep their
proportions (`Vegas.ProgramOutline.exists_share`).
-/

noncomputable section

namespace Vegas.ProgramOutline

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability SourceProgram
open scoped ENNReal

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} (O : ProgramOutline setup omits)
  {x y : (setup.offeredProtocol omits).History} {who : Player}

local notation "T" => setup.offeredProtocol omits
local notation "M" => setup.offeredModel omits

include O in
/-- At a turn, the next step matters. -/
theorem rests_of_active (acts : (T).active x.state who) : ¬ O.outline.skips x :=
  fun skips => (O.outline.forced skips).1.2 who acts

/-- With a choice, a player stays exactly if the choice is no omission. -/
theorem moves_iff (acts : (T).active x.state who) {choice : (M).Choice who ((M).infoOf who x.trace)}
    (member : y ∈ (O.outline.advance x ((T).singletonJoint who choice.1)).support) :
    O.Moves x y ↔ O.omission who ((M).infoOf who x.trace) ≠ some choice := by
  have legal := (M).legal_singletonJoint (setup.not_terminal_of_active (.values setup.program) acts)
    (fun _ other => setup.protocol_singleMover (.values setup.program) _ other acts) choice
  rw [Moves, and_iff_right (Outline.onward_of_mem_advance legal member)]
  obtain ⟨first, follows, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
  obtain ⟨target, reached, rfl⟩ := (History.mem_follow_support legal).mp follows
  rw [out_settle]
  constructor
  · intro stays same
    obtain ⟨action, chosen, fails⟩ := (O.omission_iff acts rfl choice).mp same
    cases O with
    | whole => cases same
    | omissions independent finite wellFormed =>
        exact Setup.not_mem_out acts (stays ((Setup.failed_step wellFormed legal reached who).mpr
          (.inr ⟨action, (setup.omissionProtocol.singletonJoint_self who _).trans chosen,
            fails⟩)))
  · intro stays other gone
    refine (O.failed_step legal reached gone).resolve_right ?_
    rintro ⟨action, chosen, fails⟩
    by_cases own : other = who
    · subst own
      rw [(T).singletonJoint_self] at chosen
      exact stays ((O.omission_iff acts rfl choice).mpr ⟨action, chosen, fails⟩)
    · rw [(T).singletonJoint_of_ne who _ own] at chosen
      cases chosen

section Weights

variable [(setup.offeredProtocol omits).FiniteMovers]
  (program : (i : Player) → (setup.offeredModel omits).BehavioralPolicy i)

open Classical in
/-- **A choice that is no omission carries the weight along.** -/
theorem weight_mul_choices (acts : (T).active x.state who) (y : (T).History) :
    (M).historyReachWeight program x * ∑' choice,
        (if O.omission who ((M).infoOf who x.trace) = some choice then 0 else
          program who ((M).infoOf who x.trace) choice *
            O.outline.advance x ((T).singletonJoint who choice.1) y) =
      if O.Moves x y then (M).historyReachWeight program y else 0 := by
  have running := setup.not_terminal_of_active (.values setup.program) acts
  have whole := Outline.historyReachWeight_mul_advance program running (O.rests_of_active acts) y
  rw [(M).runBehavioralFrom_one_of_active program running fun _ other =>
    setup.protocol_singleMover (.values setup.program) _ other acts, PMF.map_bind,
    PMF.bind_apply] at whole
  split_ifs with moves
  · rw [ite_eq_left moves.1] at whole
    rw [← whole]
    refine congrArg _ (tsum_congr fun choice => ?_)
    split_ifs with omitted
    · refine (mul_eq_zero.mpr (.inr (by_contra fun member => ?_))).symm
      exact (O.moves_iff acts ((PMF.mem_support_iff _ _).mpr member)).mp moves omitted
    · rfl
  · refine mul_eq_zero.mpr (.inr (tsum_eq_zero_iff.mpr fun choice => ?_))
    split_ifs with omitted
    · rfl
    · exact mul_eq_zero.mpr (.inr (by_contra fun member => moves
        ((O.moves_iff acts ((PMF.mem_support_iff _ _).mpr member)).mpr omitted)))

open Classical in
/-- **A draw carries the weight along.** -/
theorem weight_mul_chance (idle : (T).IsChance x.state) (rests : ¬ O.outline.skips x)
    (y : (T).History) :
    (M).historyReachWeight program x * O.outline.advance x (T).noop y =
      if O.Moves x y then (M).historyReachWeight program y else 0 := by
  have whole := Outline.historyReachWeight_mul_advance program idle.1 rests y
  rw [(M).runBehavioralFrom_one_of_idle program idle.1 idle.2] at whole
  exact whole.trans (if_congr ⟨O.moves_of_chance idle, And.left⟩ rfl rfl)

omit [(setup.offeredProtocol omits).FiniteMovers] in
/-- **Every play comes from one play.** So weights can be collected before a step or after it. -/
theorem tsum_moves {start : Set (T).History} (rests : ∀ x ∈ start, ¬ O.outline.skips x)
    (ends : Set (T).History) (weight : (T).History → ℝ≥0∞) :
    ∑' x, start.indicator (fun x => ∑' y, {y | O.Moves x y ∧ y ∈ ends}.indicator weight y) x =
      ∑' y, {y | (∃ x ∈ start, O.Moves x y) ∧ y ∈ ends}.indicator weight y := by
  classical
  have inner (x : (T).History) :
      start.indicator (fun x => ∑' y, {y | O.Moves x y ∧ y ∈ ends}.indicator weight y) x =
        ∑' y, if x ∈ start ∧ O.Moves x y ∧ y ∈ ends then weight y else 0 := by
    by_cases member : x ∈ start
    · simp only [Set.indicator_of_mem member, member, true_and, Set.indicator_apply,
        Set.mem_ofPred_eq]
    · simp only [Set.indicator_of_notMem member, member, false_and, ite_false, tsum_zero]
  simp only [inner]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  by_cases found : (∃ x ∈ start, O.Moves x y) ∧ y ∈ ends
  · obtain ⟨⟨x, member, moves⟩, there⟩ := found
    rw [Set.indicator_of_mem (show y ∈ {y | _ ∧ _} from ⟨⟨x, member, moves⟩, there⟩),
      tsum_eq_single x fun other different => ite_eq_right fun same => different
        (Outline.Onward.unique (rests _ same.1) (rests _ member) same.2.1.1 moves.1)]
    exact ite_eq_left ⟨member, moves, there⟩
  · rw [Set.indicator_of_notMem found]
    exact tsum_eq_zero_iff.mpr fun x => ite_eq_right fun same =>
      found ⟨⟨x, same.1, same.2.1⟩, same.2.2⟩

/-- The weight of the plays in which the player who acts does not omit its action. -/
theorem tsum_stays (acts : (T).active x.state who) :
    ∑' y, {y | O.Moves x y}.indicator ((M).historyReachWeight program) y =
      (M).historyReachWeight program x *
        (1 - Delivery.omits (O.omission who ((M).infoOf who x.trace))
          (program who ((M).infoOf who x.trace))) := by
  classical
  have moves (y : (T).History) : {y | O.Moves x y}.indicator ((M).historyReachWeight program) y =
      _ := (Set.indicator_apply ..).trans (O.weight_mul_choices program acts y).symm
  simp only [moves]
  rw [ENNReal.tsum_mul_left, tsum_comm]
  refine congrArg _ ?_
  have total (choice : (M).Choice who ((M).infoOf who x.trace)) :
      ∑' y, (if O.omission who ((M).infoOf who x.trace) = some choice then 0 else
          program who ((M).infoOf who x.trace) choice *
            O.outline.advance x ((T).singletonJoint who choice.1) y) =
        if O.omission who ((M).infoOf who x.trace) = some choice then 0 else
          program who ((M).infoOf who x.trace) choice := by
    split_ifs
    · exact tsum_zero
    · rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  simp only [total]
  generalize program who ((M).infoOf who x.trace) = law
  cases O.omission who ((M).infoOf who x.trace) with
  | none => simp [Delivery.omits]
  | some omission =>
      refine ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) ?_
      refine (add_comm _ _).trans (Eq.trans ?_ law.tsum_coe)
      conv_rhs => rw [tsum_eq_add_tsum_ite omission]
      refine congrArg (law omission + ·) (tsum_congr fun choice => ?_)
      simp only [Option.some.injEq, eq_comm]

/-- **Leaving keeps the proportions** of the plays that others can still tell apart, whatever weight
is given to what the player knows who leaves. -/
theorem exists_share (may : omits = true)
    (mixed : ∀ i (site : (M).InformationSite i), FullSupport (program i site.1))
    (acts : (T).active x.state who) (f : (M).InfoState who → ℝ≥0∞) :
    ∃ share, ∀ y, setup.shown y.state = setup.shown (O.left x).state →
      ∑' z, {z | setup.shown z.state = setup.shown x.state ∧
          O.outline.spot (O.left z) = O.outline.spot y}.indicator
            (fun z => (M).historyReachWeight program z * f ((M).infoOf who z.trace)) z =
        (∑' z, {z | O.outline.spot z = O.outline.spot y}.indicator
          ((M).historyReachWeight program) z) * share := by
  cases O with
  | whole => cases may
  | omissions independent finite wellFormed =>
      obtain ⟨share, shares⟩ := RecordForm.Omissions.exists_share
        (X := setup.omissions independent finite wellFormed) program
          (setup.offered_bounded true).wellFoundedHistories mixed acts f
      refine ⟨share, fun y same => ?_⟩
      rw [left_eq acts] at same
      refine Eq.trans ?_ (shares y same)
      refine tsum_congr fun z => congrFun (congrArg (Set.indicator · _) ?_) z
      ext z
      refine and_congr_right fun here => ?_
      rw [left_eq (Setup.active_shown (admission := .values setup.program) here.symm acts)]
      exact Iff.rfl

end Weights

end Vegas.ProgramOutline
