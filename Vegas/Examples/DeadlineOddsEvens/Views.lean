module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Source

@[expose] public section

/-! # Both games show a player the same

At a stage where a player decides, its view in the source protocol determines
the public trail and its own log in the deadline game, and conversely.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol SourceProgram
open Examples.OddsEvens (program)

namespace DeadlineOddsEvens.Stage

/-- What a player sees at a stage of the program. -/
abbrev view (who : Bool) (stage : Stage) : ProtocolView who program :=
  ProtocolState.observe who program stage.spot

private def depth {who : Bool} : ProtocolView who program → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (.inl _)) => 2
  | .inr (.inr (.inr (.inl _))) => 3
  | .inr (.inr (.inr (.inr _))) => 4

private def failures {who : Bool} : ProtocolView who program → List (Option Bool)
  | .inl view => view.defaults.events
  | .inr (.inl view) => view.defaults.events
  | .inr (.inr (.inl view)) => view.defaults.events
  | .inr (.inr (.inr (.inl view))) => view.defaults.events
  | .inr (.inr (.inr (.inr view))) => view.defaults.events

private def ownEven : ProtocolView false program → Option (PublicationResult Bool)
  | .inr (.inr (.inl view)) =>
      view.observation.cells 0 (.commitment false BaseTy.bool) (.there .here)
  | _ => none

private def ownOdd : ProtocolView true program → Option (PublicationResult Bool)
  | .inr (.inr (.inr (.inl view))) =>
      view.observation.cells 1 (.commitment true BaseTy.bool) (.there .here)
  | _ => none

private def shown {who : Bool} : ProtocolView who program → PublicationResult Bool
  | .inr (.inr (.inr (.inl view))) => view.observation.cells 2 (.publication BaseTy.bool) .here
  | _ => .failure

private def missing (who : Bool) (bit : Option Bool) : Option Bool :=
  if bit.isSome then none else some who

private theorem depth_view (who : Bool) (stage : Stage) : depth (stage.view who) = stage.count := by
  cases stage <;> rfl

private theorem failures_one (who : Bool) (first : Option Bool) :
    failures ((one first).view who) = [missing false first] := by
  cases first <;> rfl

private theorem failures_two (who : Bool) (first second : Option Bool) :
    failures ((two first second).view who) = [missing true second, missing false first] := by
  cases first <;> cases second <;> rfl

private theorem failures_three (who : Bool) (first second : Option Bool) (opens : Bool) :
    failures ((three first second opens).view who) =
      [if first.isSome then missing false (if opens then first else none) else none,
        missing true second, missing false first] := by
  rcases first with _ | _ | _ <;> rcases second with _ | _ | _ <;> cases opens <;> rfl

private theorem ownEven_two (first second : Option Bool) :
    ownEven ((two first second).view false) = some (first.elim .failure .success) := by
  cases first <;> rfl

private theorem ownOdd_three (first second : Option Bool) (opens : Bool) :
    ownOdd ((three first second opens).view true) = some (second.elim .failure .success) := by
  cases first <;> cases second <;> rfl

private theorem shown_three (first second : Option Bool) (opens : Bool) :
    shown ((three first second opens).view true) =
      if opens then first.elim .failure .success else .failure := by
  rcases first with _ | _ | _ <;> rcases second with _ | _ | _ <;> cases opens <;> rfl

private theorem view_one (first first' : Bool) :
    (one (some first)).view true = (one (some first')).view true := by
  refine congrArg (fun seen => Sum.inr (Sum.inl seen)) ?_
  refine congrArg (fun cells => DecisionView.mk ⟨cells⟩ _ _) ?_
  funext name cell member
  cases member with
  | here => rfl
  | there absent => cases absent

private theorem view_two (first second second' : Bool) :
    (two (some first) (some second)).view false = (two (some first) (some second')).view false := by
  refine congrArg (fun seen => Sum.inr (Sum.inr (Sum.inl seen))) ?_
  refine congrArg (fun cells => DecisionView.mk ⟨cells⟩ _ _) ?_
  funext name cell member
  cases member with
  | here => rfl
  | there member => cases member with
    | here => rfl
    | there absent => cases absent

private theorem withheld_eq {Γ : SourceCtx Bool simpleExpr} {who : Bool} {name published : VarId}
    (source : HasVar Γ name (.commitment who BaseTy.bool)) (config : Config Bool simpleExpr Γ)
    (active : who ∉ config.defaulted) (viewer : Bool) :
    (revealSuccessor published source config false).view viewer =
      ⟨sourceObserve viewer (Env.cons (x := published) (τ := .publication BaseTy.bool)
          PublicationResult.failure config.state), config.defaults.record (some who),
        if who = viewer then config.history viewer ++ [.reveal who name false]
          else config.history viewer⟩ := by
  unfold revealSuccessor Config.view
  simp only [ite_eq_right active, Bool.false_eq_true, ite_false, ite_self,
    PublicationResult.isFailure, ite_true]
  congr 1
  split_ifs with same
  · subst same
    exact Function.update_self ..
  · exact Function.update_of_ne (Ne.symm same) ..

private theorem view_three (first first' second : Bool) :
    (three (some first) (some second) false).view true =
      (three (some first') (some second) false).view true := by
  refine congrArg (fun seen => Sum.inr (Sum.inr (Sum.inr (Sum.inl seen)))) ?_
  refine (withheld_eq (who := false) (.there .here) (bound₂ (some first) (some second))
    (by cases first <;> cases second <;> decide) true).trans (Eq.trans ?_
    (withheld_eq (who := false) (.there .here) (bound₂ (some first') (some second))
      (by cases first' <;> cases second <;> decide) true).symm)
  refine congrArg (fun cells => DecisionView.mk ⟨cells⟩ _ _) ?_
  funext name cell member
  cases member with
  | here => rfl
  | there member => cases member with
    | here => rfl
    | there member => cases member with
      | here => rfl
      | there absent => cases absent

private theorem three_skipped (second : Option Bool) (opens opens' : Bool) :
    (three none second opens).spot = (three none second opens').spot :=
  congrArg (fun config => Sum.inr (Sum.inr (Sum.inr (Sum.inl config))))
    (opening_skipped (by cases second <;> decide +revert) opens opens')

private theorem count_eq {stage stage' : Stage} (same : stage'.trail = stage.trail) :
    stage'.count = stage.count := by
  rw [← count_trail (q := 1) (positive := one_pos) (proper := le_rfl) stage', same, count_trail]

private theorem same_one {first first' : Option Bool} :
    (one first').trail = (one first).trail ↔ (one first').view true = (one first).view true := by
  constructor
  · intro same
    cases first <;> cases first'
    · rfl
    · cases same
    · cases same
    · exact view_one _ _
  · intro same
    have events := congrArg failures same
    rw [failures_one, failures_one] at events
    cases first <;> cases first' <;> first | rfl | cases events

private theorem same_two {first : Bool} {first' second second' : Option Bool} :
    (two first' second').trail = (two (some first) second).trail ∧
        (two first' second').log (some false) = (two (some first) second).log (some false) ↔
      (two first' second').view false = (two (some first) second).view false := by
  constructor
  · rintro ⟨same, own⟩
    obtain rfl : first' = some first := by
      cases first' <;> cases own
      rfl
    cases second <;> cases second'
    · rfl
    · cases same
    · cases same
    · exact view_two _ _ _
  · intro same
    have events := congrArg failures same
    have own := congrArg ownEven same
    rw [failures_two, failures_two] at events
    rw [ownEven_two, ownEven_two] at own
    obtain rfl : first' = some first := by
      cases first' <;> cases own
      rfl
    cases second <;> cases second' <;> first | exact ⟨rfl, rfl⟩ | cases events

private theorem same_three {first first' second' : Option Bool} {second opens opens' : Bool} :
    (three first' second' opens').trail = (three first (some second) opens).trail ∧
        (three first' second' opens').log (some true) =
          (three first (some second) opens).log (some true) ↔
      (three first' second' opens').view true = (three first (some second) opens).view true := by
  constructor
  · rintro ⟨same, own⟩
    obtain rfl : second' = some second := by
      cases second' <;> cases own
      rfl
    cases first <;> cases first'
    · exact congrArg (ProtocolState.observe true program) (three_skipped _ _ _)
    · cases opens' <;> cases same
    · cases opens <;> cases same
    · cases opens <;> cases opens'
      · exact view_three _ _ _
      · cases same
      · cases same
      · cases same
        rfl
  · intro same
    have events := congrArg failures same
    have own := congrArg ownOdd same
    have result := congrArg shown same
    rw [failures_three, failures_three] at events
    rw [ownOdd_three, ownOdd_three] at own
    rw [shown_three, shown_three] at result
    obtain rfl : second' = some second := by
      cases second' <;> cases own
      rfl
    cases first <;> cases first'
    · exact ⟨rfl, rfl⟩
    · exact absurd events (by simp [missing])
    · exact absurd events (by simp [missing])
    · cases opens <;> cases opens'
      · exact ⟨rfl, rfl⟩
      · exact absurd events (by simp [missing])
      · exact absurd events (by simp [missing])
      · cases show PublicationResult.success _ = PublicationResult.success _ from result
        exact ⟨rfl, rfl⟩

/-- At a decision of a player, the trail and its log in the deadline game carry
exactly the information of its view in the program. -/
theorem same_info {stage stage' : Stage} {who : Bool} (decides : stage.mover = some who) :
    stage'.trail = stage.trail ∧ stage'.log (some who) = stage.log (some who) ↔
      stage'.view who = stage.view who := by
  have counts : stage'.trail = stage.trail ∨ stage'.view who = stage.view who →
      stage'.count = stage.count := by
    rintro (same | same)
    · exact count_eq same
    · rw [← depth_view who, same, depth_view]
  have apart (different : stage'.count ≠ stage.count) :
      stage'.trail = stage.trail ∧ stage'.log (some who) = stage.log (some who) ↔
        stage'.view who = stage.view who :=
    iff_of_false (fun same => different (counts (.inl same.1)))
      (fun same => different (counts (.inr same)))
  rcases stage with _ | first | ⟨_ | first, second⟩ | ⟨first, _ | second, opens⟩ | _ <;>
    cases decides
  · cases stage' with
    | start => exact iff_of_true ⟨rfl, rfl⟩ rfl
    | _ => exact apart (by simp [count])
  · cases stage' with
    | one first' => exact (and_iff_left rfl).trans same_one
    | _ => exact apart (by simp [count])
  · cases stage' with
    | two first' second' => exact same_two
    | _ => exact apart (by simp [count])
  · cases stage' with
    | three first' second' opens' => exact same_three
    | _ => exact apart (by simp [count])

end DeadlineOddsEvens.Stage

end Vegas
