module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.Payments
public import Vegas.Source.Intended.Forfeit
public import Vegas.Source.Choice.Disclosure
public import Vegas.Expr.Simple

@[expose] public section

/-! # A one-unit reward for withholding and its exact forfeit threshold -/

noncomputable section
namespace Vegas.Examples.WithholdingForfeit

open SourceProgram GameTheory.Math.Probability

abbrev bid : VarId := 0
abbrev bidOut : VarId := 1

/-- A guard that accepts every opening. -/
def openGuard : SourceGuard (Player := Unit) simpleExpr [] () bid .bool :=
  .single {
    schema := []
    schemaNames := by decide
    subjectFresh := by decide
    code := .constBool true
    reads := fun h => nomatch h }

/-- An executable return pays one on failure and zero on success. -/
def refusalPays : SourceProgram Unit simpleExpr [] ∅ :=
  .commit bid () (by decide) openGuard <|
  .reveal bidOut () bid (by decide) .here (by decide) <|
  .ret [((), .ite (.isFailure (.var bidOut .here)) (.constInt 1) (.constInt 0))]

def withholdRefusal : BehavioralPolicy (who := ()) refusalPays :=
  (fun _ _ _ => PMF.pure (some (.success false)), fun _ _ _ => PMF.pure false, PUnit.unit)

/-- The sole executable payment rewards a failed opening. The same failed
publication contributes exactly one to the protocol's forfeit count. -/
def refusalReward (forfeit : ℝ) (outcome : PublicOutcome refusalPays) : ℝ :=
  forfeitUtility refusalPays forfeit (fun x who => refusalPays.publicTransfers x.2 who)
    ((), outcome) ()

/-- A unit forfeit exactly offsets the program's reward for withholding. -/
theorem refusalReward_eq (forfeit : ℝ) (outcome : PublicOutcome refusalPays) :
    refusalReward forfeit outcome =
      if (outcome.values.get .here : PublicationResult Bool).isFailure then 1 - forfeit else 0 := by
  let result : PublicationResult Bool := outcome.values.get .here
  have cash : refusalPays.publicPayoffs outcome = [((), if result.isFailure then 1 else 0)] := rfl
  have count : failedReveals refusalPays () outcome =
      ([()].filter fun _ => !result.isSuccess).length := by
    change (List.filter _ [_]).length = _
    simp only [List.filter_cons, List.filter_nil]
    change (if (!result.isSuccess) = true then [_] else []).length =
      (if (!result.isSuccess) = true then [()] else []).length
    split <;> rfl
  change (GameTheory.transferAmount (refusalPays.publicPayoffs outcome) () : ℝ) -
    forfeit * failedReveals refusalPays () outcome = _
  rw [cash, count]
  change _ = if result.isFailure then _ else _
  cases result <;> simp [GameTheory.transferAmount, PublicationResult.isFailure,
    PublicationResult.isSuccess]

def refusalLaw (policy : BehavioralPolicy (who := ()) refusalPays) :=
  (refusalPays.gameForm (Env.empty _)).play (fun _ => policy)

private theorem refusalValue (forfeit : ℝ) :
    expect (refusalLaw withholdRefusal) (refusalReward forfeit) = 1 - forfeit ∧
    expect (refusalLaw (BehavioralPolicy.forceDisclose refusalPays withholdRefusal))
      (refusalReward forfeit) = 0 := by
  simp only [refusalPays, Finset.insert_empty, gameForm, run, runFrom, Config.disqualified,
    Disqualifications.disqualified, id_eq, Config.initial, List.filterMap_nil, List.toFinset_nil,
    Finset.notMem_empty, ↓dreduceDIte, commitKernel, commitSuccessor, ↓dreduceIte,
    List.nil_append, ↓reduceIte, Option.isNone_iff_eq_none, Disqualifications.record,
    List.mem_toFinset, List.mem_filterMap, ↓existsAndEq, List.mem_cons, left_eq_ite_iff,
    reduceCtorEq, imp_false, Decidable.not_not, List.not_mem_nil, or_false, and_true,
    revealKernel, afterCommit, refusalLaw, withholdRefusal, dite_eq_ite, ite_self,
    PMF.pure_bind, Option.getD_some, PMF.pure_map, expect_pure,
    BehavioralPolicy.forceDisclose]
  constructor <;> rw [refusalReward_eq] <;> rfl

/-- Opening is optimal among all randomized source policies exactly at forfeits of
at least one. Below one, binding and then withholding is a strict improvement. -/
theorem opening_optimal_iff (forfeit : ℝ) :
    (∀ policy, expect (refusalLaw policy) (refusalReward forfeit) ≤
      expect (refusalLaw (BehavioralPolicy.forceDisclose refusalPays withholdRefusal))
        (refusalReward forfeit)) ↔ 1 ≤ forfeit := by
  obtain ⟨refuses, opens⟩ := refusalValue forfeit
  constructor
  · intro optimal
    have bound := optimal withholdRefusal
    rw [refuses, opens] at bound
    linarith
  · intro funded policy
    rw [opens]
    apply expect_le_const _ _ (payoffIntegrable_of_bounded _ _ (C := |1 - forfeit|) ?_)
    · intro outcome _
      rw [refusalReward_eq]
      split <;> linarith
    · intro outcome
      rw [refusalReward_eq]
      split <;> simp [abs_nonneg]

end Vegas.Examples.WithholdingForfeit
