module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DeadlineOddsEvens.Stages

@[expose] public section

/-! # The stages of Odds–Evens in the source protocol -/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability SourceProgram
open Examples.OddsEvens (program acceptGuard)

namespace DeadlineOddsEvens.Stage

/-- The cells after the two bindings. -/
abbrev Bound : SourceCtx Bool simpleExpr :=
  [(1, .commitment true .bool), (0, .commitment false .bool)]

/-- The configuration after Even's binding. -/
def bound₁ (first : Option Bool) : Config Bool simpleExpr [(0, .commitment false .bool)] :=
  commitSuccessor 0 (acceptGuard false 0) (Config.initial (Env.empty _)) (first.map .success)

/-- The configuration after both bindings. -/
def bound₂ (first second : Option Bool) : Config Bool simpleExpr Bound :=
  commitSuccessor 1 (acceptGuard true 1) (bound₁ first) (second.map .success)

/-- The configuration after Even's opening. -/
def opened₁ (first second : Option Bool) (opens : Bool) :
    Config Bool simpleExpr ((2, .publication .bool) :: Bound) :=
  revealSuccessor (owner := false) 2 (.there .here) (bound₂ first second) opens

/-- The configuration after both openings. -/
def opened₂ (first second : Option Bool) (opens opens' : Bool) :
    Config Bool simpleExpr ((3, .publication .bool) :: (2, .publication .bool) :: Bound) :=
  revealSuccessor (owner := true) 3 (.there .here) (opened₁ first second opens) opens'

/-- The state of the source protocol. -/
def spot : Stage → ProtocolState program
  | start => .inl (Config.initial (Env.empty _))
  | one first => .inr (.inl (bound₁ first))
  | two first second => .inr (.inr (.inl (bound₂ first second)))
  | three first second opens => .inr (.inr (.inr (.inl (opened₁ first second opens))))
  | four first second opens opens' =>
      .inr (.inr (.inr (.inr (opened₂ first second opens opens'))))

/-- A binding, where a failure is `none`. -/
def binds : Option (PublicationResult Bool) → Option Choice
  | some (.success bit) => some (.bind bit)
  | _ => none

/-- An opening, where a failure is `none`. -/
def opens (discloses : Bool) : Option Choice := if discloses then some .open else none

/-- The turn of the deadline game for an action of the program. -/
def translate (who : Bool) : OwnAction Bool simpleExpr → Option Choice
  | .reveal _ _ discloses => Stage.opens discloses
  | .commit owner name payload choice =>
      binds (OwnAction.binding (L := simpleExpr) who (if who then 1 else 0) BaseTy.bool
        (some (.commit owner name payload choice)))

theorem translate_commit (who : Bool) (choice : Option (PublicationResult Bool)) :
    translate who (.commit who (if who then 1 else 0) BaseTy.bool choice) = binds choice :=
  congrArg binds (OwnAction.binding_commit (L := simpleExpr) who _ BaseTy.bool choice)

theorem actor_spot (who : Bool) (stage : Stage) :
    ProtocolView.actor who program (ProtocolState.observe who program stage.spot) =
      stage.mover := by
  rcases stage with _ | ⟨_ | _⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, _ | _, _ | _⟩ | _ <;> rfl

theorem terminal_spot (stage : Stage) :
    ProtocolState.terminal program stage.spot ↔ stage.count = 4 := by
  cases stage <;> first | exact iff_of_true trivial rfl | exact iff_of_false id (by simp [count])

private theorem binding_step {Γ : SourceCtx Bool simpleExpr} {names : Finset VarId} {who : Bool}
    {name : VarId} {fresh : name ∉ Γ.map Prod.fst}
    {next : SourceProgram Bool simpleExpr ((name, .commitment who BaseTy.bool) :: Γ)
      (insert name names)} (config : Config Bool simpleExpr Γ)
    {joint : Bool → Option (OwnAction Bool simpleExpr)}
    {choice : Option (PublicationResult Bool)}
    (chosen : joint who = some (.commit who name BaseTy.bool choice)) :
    ProtocolState.step (.commit name who fresh (acceptGuard who name) next) (.inl config) joint =
      PMF.pure (.inr (ProtocolState.entry next
        (commitSuccessor name (acceptGuard who name) config choice))) := by
  simp only [ProtocolState.step, Sum.elim_inl, chosen]
  rw [OwnAction.binding_commit]

/-- A decision leads to the next stage. -/
theorem step_spot {stage : Stage} {who : Bool} (decides : stage.mover = some who)
    (joint : Bool → Option (OwnAction Bool simpleExpr)) {action : OwnAction Bool simpleExpr}
    (offered : action ∈ ProtocolView.available who program (.values program)
      (ProtocolState.observe who program stage.spot)) (chosen : joint who = some action) :
    ProtocolState.step program stage.spot joint =
      PMF.pure (stage.next (translate who action)).spot := by
  rcases stage with _ | first | ⟨_ | first, second⟩ | ⟨first, _ | second, opens⟩ | _ <;>
    cases decides
  · obtain ⟨choice, admitted, rfl⟩ := offered
    refine (binding_step _ chosen).trans ?_
    refine congrArg PMF.pure (Eq.trans ?_
      (congrArg (fun turn => (start.next turn).spot) (translate_commit false choice)).symm)
    rcases choice with _ | _ | _ <;> first | rfl | exact absurd admitted nofun
  · obtain ⟨choice, admitted, rfl⟩ := offered
    refine (congrArg (PMF.map Sum.inr) (binding_step _ chosen)).trans ?_
    refine (PMF.pure_map _ _).trans (congrArg PMF.pure (Eq.trans ?_
      (congrArg (fun turn => ((one first).next turn).spot) (translate_commit true choice)).symm))
    rcases choice with _ | _ | _ <;> first | rfl | exact absurd admitted nofun
  · obtain ⟨discloses, rfl⟩ := offered
    refine (congrArg (PMF.map Sum.inr) (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans ?_)
    rw [chosen]
    cases discloses <;> rfl
  · obtain ⟨discloses, rfl⟩ := offered
    refine (congrArg (PMF.map Sum.inr) ((congrArg (PMF.map Sum.inr) (PMF.pure_map _ _)).trans
      (PMF.pure_map _ _))).trans ((PMF.pure_map _ _).trans ?_)
    rw [chosen]
    cases discloses <;> rfl

/-- The choice at a skipped opening is irrelevant. -/
theorem opening_skipped {Γ : SourceCtx Bool simpleExpr} {who : Bool} {name : VarId}
    {published : VarId} {source : HasVar Γ name (.commitment who BaseTy.bool)}
    {config : Config Bool simpleExpr Γ} (inactive : who ∈ config.defaulted)
    (discloses discloses' : Bool) :
    revealSuccessor published source config discloses =
      revealSuccessor published source config discloses' := by
  simp only [revealSuccessor, ite_eq_left inactive]

/-- A skipped event completes by itself. -/
theorem step_spot_skipped {stage : Stage} (running : stage.count < 4)
    (skipped : stage.mover = none) (joint : Bool → Option (OwnAction Bool simpleExpr)) :
    ProtocolState.step program stage.spot joint =
      PMF.pure (stage.next (some .open)).spot := by
  rcases stage with _ | _ | ⟨_ | _, second⟩ | ⟨first, _ | _, opens⟩ | _
  on_goal 7 => exact absurd running (lt_irrefl _)
  all_goals cases skipped
  · have inactive : false ∈ (bound₂ none second).defaulted := by
      cases second <;> decide +revert
    refine (congrArg (PMF.map Sum.inr) (PMF.pure_map _ _)).trans ((PMF.pure_map _ _).trans ?_)
    exact congrArg (fun config => PMF.pure (Sum.inr (Sum.inr (Sum.inr (Sum.inl config)))))
      (opening_skipped inactive _ true)
  · have inactive : true ∈ (opened₁ first none opens).defaulted := by
      cases first <;> cases opens <;> decide +revert
    refine (congrArg (PMF.map Sum.inr) ((congrArg (PMF.map Sum.inr) (PMF.pure_map _ _)).trans
      (PMF.pure_map _ _))).trans ((PMF.pure_map _ _).trans ?_)
    exact congrArg (fun config => PMF.pure (Sum.inr (Sum.inr (Sum.inr (Sum.inr config)))))
      (opening_skipped inactive _ true)

end DeadlineOddsEvens.Stage

end Vegas
