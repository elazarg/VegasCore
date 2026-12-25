module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.SequentialExistence
public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Game.IntendedPreservation
public import Vegas.Game.IntendedSourceProfile

@[expose] public section

/-! # Sequential-equilibrium existence for the intended Odds–Evens game -/

noncomputable section

namespace Vegas.Examples.OddsEvens

open SourceProgram GameTheory GameTheory.Protocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability

private theorem false_mem_intended {Γ : SourceCtx Player simpleExpr}
    (who owner : Player) (name : VarId) (view : SourceObservation simpleExpr who Γ) :
    false ∈ intendedValues who (acceptGuard owner name) view := by
  apply Or.inl
  intro same
  cases same
  let clause : SourceClause simpleExpr Γ who name (.bool) :=
    (acceptGuard who name).clauses.head (List.cons_ne_nil _ _)
  let env : Env simpleExpr.Val [(name, .bool)] := Env.cons false (Env.empty _)
  exact (SourceGuard.predicts_single clause _ _).trans
    (GuardCode.accepts_eval clause.toGuardCode env _ fun cell _ => nomatch cell)

def intendedFallbackAction (who : Player) (view : setup.ProtocolView who) :
    Option (OwnAction Player simpleExpr) :=
  match view with
  | none => none
  | some (.inl view) => if who = even ∧ even ∉ view.defaulted then
      some (.commit even 0 .bool (some (.success false))) else none
  | some (.inr (.inl view)) => if who = odd ∧ odd ∉ view.defaulted then
      some (.commit odd 1 .bool (some (.success false))) else none
  | some (.inr (.inr (.inl view))) => if who = even ∧ even ∉ view.defaulted then
      some (.reveal even 0 true) else none
  | some (.inr (.inr (.inr (.inl view)))) => if who = odd ∧ odd ∉ view.defaulted then
      some (.reveal odd 1 true) else none
  | some (.inr (.inr (.inr (.inr _)))) => none

theorem intendedFallbackAction_mem (who : Player) (view : setup.ProtocolView who) :
    intendedFallbackAction who view ∈ setup.intendedMenu who view := by
  cases who <;> rcases view with _ | (view | (view | (view | (view | view))))
  all_goals
    simp only [intendedFallbackAction, even, odd]
    try split_ifs
  all_goals
    first
    | solve | simp_all [Setup.intendedMenu, Setup.offeredMenu, setup, program,
      ProtocolView.offeredMenu, ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd]
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (false_mem_intended false false 0 view.observation)
    | simpa [Setup.intendedMenu, Setup.offeredMenu, setup, program, ProtocolView.offeredMenu,
      ProtocolView.offered,
        ProtocolView.actor, ProtocolView.intendedAvailable, even, odd, *] using
        (false_mem_intended true true 1 view.observation)

def intendedFallback (who : Player) : setup.intendedModel.Policy who :=
  fun view => ⟨intendedFallbackAction who view, intendedFallbackAction_mem who view⟩

/-- Finite-game existence for the actual intended source game. This statement
does not identify the assessment with the particular uniform-bit strategy. -/
theorem intended_equilibrium_exists :
    ∃ assessment : setup.intendedModel.BehavioralAssessment,
      assessment.IsSequentialEquilibrium setup.intended_decision_antichain
        setup.intended_bounded.wellFoundedHistories
        (fun who final => (setup.protocolReadout final.state).elim 0
          (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who)) := by
  obtain ⟨assessment, rational, consistent⟩ :=
    setup.intendedModel.exists_sequentialEquilibrium (setup.offeredModel_decisionRecall false)
      intendedFallback
      (fun who final => (setup.protocolReadout final.state).elim 0
        (fun terminal => sourceUtility (setup.parameterOutcome (fun _ => ()) terminal) who))
      setup.intended_bounded.wellFoundedHistories
  exact ⟨assessment, rational, consistent⟩

end Vegas.Examples.OddsEvens
