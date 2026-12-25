module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheory.Math.Probability.FiniteUniform
public import Vegas.Examples.OddsEvens.Equilibrium
public import Vegas.Game.IntendedPreservation

@[expose] public section

open GameTheory.Math.Probability

/-! # The uniform-bit profile and its Bayesian assessment in Odds–Evens -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

private theorem bit_mem_intended {Γ : SourceCtx Player simpleExpr}
    (bit : Bool) (who owner : Player) (name : VarId)
    (view : SourceObservation simpleExpr who Γ) :
    bit ∈ intendedValues who (acceptGuard owner name) view := by
  apply Or.inl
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
  | some (.inl view) => if who = even ∧ even ∉ view.defaulted then
      some (.commit even 0 .bool (some (.success bit))) else none
  | some (.inr (.inl view)) => if who = odd ∧ odd ∉ view.defaulted then
      some (.commit odd 1 .bool (some (.success bit))) else none
  | some (.inr (.inr (.inl view))) => if who = even ∧ even ∉ view.defaulted then
      some (.reveal even 0 true) else none
  | some (.inr (.inr (.inr (.inl view)))) => if who = odd ∧ odd ∉ view.defaulted then
      some (.reveal odd 1 true) else none
  | some (.inr (.inr (.inr (.inr _)))) => none

theorem intendedBitAction_mem (bit : Bool) (who : Player) (view : setup.ProtocolView who) :
    intendedBitAction bit who view ∈ setup.intendedMenu who view := by
  cases bit <;> cases who <;> rcases view with _ | (view | (view | (view | (view | view))))
  all_goals
    simp only [intendedBitAction, even, odd]
    try split_ifs
  all_goals
    first
    | solve | simp_all [Setup.intendedMenu, Setup.offeredMenu, setup, program,
      ProtocolView.offeredMenu, ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd]
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (bit_mem_intended false false false 0 view.observation)
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (bit_mem_intended false true true 1 view.observation)
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (bit_mem_intended true false false 0 view.observation)
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (bit_mem_intended true true true 1 view.observation)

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
  cases who <;> rcases view with _ | (view | (view | (view | (view | view)))) <;>
    rcases selected with _ | action
  all_goals
    aesop (config := { terminal := false, warnOnNonterminal := false })
      (add simp [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
        ProtocolView.offered,
      ProtocolView.actor, ProtocolView.intendedAvailable, intendedBitAction, even, odd,
      Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false])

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
