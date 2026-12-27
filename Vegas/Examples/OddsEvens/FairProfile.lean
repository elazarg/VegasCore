module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheory.Math.Probability.FiniteUniform
public import Vegas.Examples.OddsEvens.Equilibrium
public import Vegas.Game.Program.IntendedPreservation

@[expose] public section

open GameTheory.Math.Probability

/-! # The uniform-bit profile and its Bayesian assessment in Odds–Evens -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

private theorem bit_predicted {Γ : SourceCtx Player simpleExpr}
    (bit : Bool) (who owner : Player) (name : VarId)
    (view : SourceObservation simpleExpr who Γ) :
    bit ∈ predictedValues who (acceptGuard owner name) view := by
  intro same
  cases same
  let clause : SourceClause simpleExpr Γ who name (.bool) :=
    (acceptGuard who name).clauses.head (List.cons_ne_nil _ _)
  let env : Env simpleExpr.Val [(name, .bool)] := Env.cons bit (Env.empty _)
  exact (SourceGuard.predicts_single clause _ _).trans
    (GuardCode.accepts_eval clause.toGuardCode env _ fun cell _ => nomatch cell)

def intendedBitAction (bit : Bool) (who : Player) (view : setup.ProtocolView who) :
    Option (OwnAction Player simpleExpr) :=
  match view with
  | none => none
  | some (.inl view) => if who = even ∧ even ∉ view.disqualified then
      some (.commit even 0 .bool (some (.success bit))) else none
  | some (.inr (.inl view)) => if who = odd ∧ odd ∉ view.disqualified then
      some (.commit odd 1 .bool (some (.success bit))) else none
  | some (.inr (.inr (.inl view))) => if who = even ∧ even ∉ view.disqualified then
      some (.reveal even 0 true) else none
  | some (.inr (.inr (.inr (.inl view)))) => if who = odd ∧ odd ∉ view.disqualified then
      some (.reveal odd 1 true) else none
  | some (.inr (.inr (.inr (.inr _)))) => none

theorem intendedBitAction_mem (bit : Bool) (who : Player) (view : setup.ProtocolView who) :
    intendedBitAction bit who view ∈ setup.intendedMenu who view := by
  rcases view with _ | (view | (view | (view | (view | view))))
  all_goals
    simp only [intendedBitAction]
    try split_ifs with turn
  all_goals
    first
    | exact ⟨ProtocolView.turn_iff.mpr turn, some bit,
        fun _ same => Option.some.inj same ▸ bit_predicted _ _ _ _ _, nofun, rfl⟩
    | exact ⟨ProtocolView.turn_iff.mpr turn, true, nofun, rfl⟩
    | exact fun acts => turn (ProtocolView.turn_iff.mp acts)
    | (intro acts; cases acts)
    | rfl

def intendedBitChoice (bit : Bool) (who : Player) (view : setup.ProtocolView who) :
    setup.intendedModel.Choice who view :=
  ⟨intendedBitAction bit who view, intendedBitAction_mem bit who view⟩

theorem intendedBitChoice_surjective (who : Player) (view : setup.ProtocolView who) :
    Function.Surjective (fun bit => intendedBitChoice bit who view) := by
  rintro ⟨selected, legal⟩
  suffices ∃ bit, intendedBitAction bit who view = selected by
    obtain ⟨bit, same⟩ := this
    exact ⟨bit, Subtype.ext same⟩
  change Option (OwnAction Player simpleExpr) at selected
  change selected ∈ setup.intendedMenu who view at legal
  rcases view with _ | (view | (view | (view | (view | view)))) <;>
    rcases selected with _ | action
  all_goals
    first
    | exact ⟨false, rfl⟩
    | exact ⟨false, ite_eq_right fun turn => legal (ProtocolView.turn_iff.mpr turn)⟩
    | obtain ⟨acts, _ | bit, _, forced, rfl⟩ := legal
      · exact absurd ((forced rfl).resolve_left nofun)
          (Set.ne_empty_iff_nonempty.mpr ⟨false, bit_predicted _ _ _ _ _⟩)
      · exact ⟨bit, ite_eq_left (ProtocolView.turn_iff.mp acts)⟩
    | obtain ⟨acts, _ | _, must, rfl⟩ := legal
      · exact nomatch must rfl
      · exact ⟨false, ite_eq_left (ProtocolView.turn_iff.mp acts)⟩
    | exact False.elim legal.2
    | cases legal

def bitProfile (law : Player → PMF Bool) : ∀ who, setup.intendedModel.BehavioralPolicy who :=
  fun who view => (law who).map (fun bit => intendedBitChoice bit who view)

def uniformProfile := bitProfile (fun _ => uniformLaw Bool)

theorem uniformProfile_map_val (who : Player) (view : setup.ProtocolView who) :
    (uniformProfile who view).map Subtype.val =
      (uniformLaw Bool).map (fun bit => intendedBitAction bit who view) := by
  rw [uniformProfile, bitProfile, PMF.map_comp]
  rfl

theorem uniformProfile_fullSupport (who : Player) (view : setup.ProtocolView who)
    (choice : setup.intendedModel.Choice who view) :
    choice ∈ (uniformProfile who view).support := by
  obtain ⟨bit, rfl⟩ := intendedBitChoice_surjective who view choice
  rw [uniformProfile, bitProfile, PMF.support_map]
  exact ⟨bit, mem_support_uniformLaw bit, rfl⟩

def uniformAssessment : setup.intendedModel.BehavioralAssessment :=
  setup.intendedModel.bayesAssessment uniformProfile
    (fun who site => uniformProfile_fullSupport who site.1) setup.intended_decision_antichain

theorem uniformAssessment_consistent :
    uniformAssessment.IsSequentiallyConsistent setup.intended_decision_antichain := by
  apply BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
  · exact fun who site => uniformProfile_fullSupport who site.1
  · exact setup.intendedModel.bayesAssessment_isBayesConsistent uniformProfile
      (fun who site => uniformProfile_fullSupport who site.1) setup.intended_decision_antichain

end Vegas.Examples.OddsEvens
