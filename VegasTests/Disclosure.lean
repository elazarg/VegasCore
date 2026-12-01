module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ProgramPayoffs
public import Vegas.Source.Forfeit
public import Vegas.Source.Disclosure
public import Vegas.Expr.Simple

@[expose] public section

/-! # Regression for forcing disclosure

Two programs with the same shape and opposite payoffs. In the first, opening is
what pays, so forcing the owner to open turns nothing into something and the
premise of `Vegas.SourceProgram.DisclosesProfitably` is what makes that an improvement. In the
second, refusing is what pays, so forcing the owner to open destroys the payoff
-- which is the point of carrying the premise rather than claiming the class is
preserved outright.
-/

namespace VegasTests.Disclosure

open Vegas Vegas.SourceProgram GameTheory.Math.Probability

noncomputable section

abbrev bid : VarId := 0
abbrev bidOut : VarId := 1

/-- A guard that accepts every opening. -/
def openGuard : SourceGuard (Player := Unit) simpleExpr [] () bid .bool where
  schema := []
  schemaNames := by decide
  subjectFresh := by decide
  code := .constBool true
  reads := fun h => nomatch h

/-- Bind a Boolean and open it; a published value pays, failure does not. -/
def openPays : SourceProgram Unit simpleExpr [] ∅ :=
  .commit bid () (by decide) openGuard <|
  .reveal bidOut () bid (by decide) .here (by decide) <|
  .ret [((), .ite (.isFailure (.var bidOut .here)) (.constInt 0) (.constInt 1))]

/-- The same program with the payoff reversed: refusing is what pays. -/
def refusalPays : SourceProgram Unit simpleExpr [] ∅ :=
  .commit bid () (by decide) openGuard <|
  .reveal bidOut () bid (by decide) .here (by decide) <|
  .ret [((), .ite (.isFailure (.var bidOut .here)) (.constInt 1) (.constInt 0))]

/-- Bind a value and then refuse to open it. -/
def withholdOpen : BehavioralPolicy (who := ()) openPays :=
  (fun _ _ _ => PMF.pure (some (.success false)), fun _ _ _ => PMF.pure false, PUnit.unit)

def withholdRefusal : BehavioralPolicy (who := ()) refusalPays :=
  (fun _ _ _ => PMF.pure (some (.success false)), fun _ _ _ => PMF.pure false, PUnit.unit)

/-- Refusing to open is outside the disclosing class. -/
example : ¬ Disclosing openPays withholdOpen := by
  intro h
  exact h.1 rfl
    ⟨sourceObserve () (Env.cons (Val := CellVal simpleExpr) (x := bid)
      (τ := .commitment () .bool) (.success false) (Env.empty (CellVal simpleExpr))), ⟨[]⟩, []⟩
    (by simp [DecisionView.defaulted, DefaultHistory.defaulted])
    (by simp [withholdOpen])

example : Disclosing openPays (BehavioralPolicy.forceDisclose openPays withholdOpen) :=
  disclosing_forceDisclose openPays withholdOpen

def payoffDistribution {p : SourceProgram Unit simpleExpr [] ∅}
    (policy : BehavioralPolicy (who := ()) p) : PMF (List (Unit × Int)) :=
  (p.run (fun _ => policy) (Env.empty (CellVal simpleExpr))).map
    (fun terminal => p.evaluatePayoffs terminal.state)

/-- Withholding where opening pays is worth nothing. -/
example : payoffDistribution withholdOpen = PMF.pure [((), 0)] := by
  simp [payoffDistribution, SourceProgram.run, openPays, withholdOpen, SourceProgram.runFrom,
    SourceProgram.commitKernel, SourceProgram.revealKernel, SourceProgram.afterCommit,
    Config.initial, Config.defaulted, DefaultHistory.defaulted, DefaultHistory.record,
    commitSuccessor, PMF.pure_map]
  rfl

/-- Forcing the owner to open collects the payoff it was refusing. -/
example :
    payoffDistribution (BehavioralPolicy.forceDisclose openPays withholdOpen) = PMF.pure
      [((), 1)] := by
  simp [payoffDistribution, SourceProgram.run, openPays, withholdOpen,
    BehavioralPolicy.forceDisclose, SourceProgram.runFrom, SourceProgram.commitKernel,
    SourceProgram.revealKernel, SourceProgram.afterCommit, Config.initial, Config.defaulted,
    DefaultHistory.defaulted, DefaultHistory.record, commitSuccessor, PMF.pure_map]
  rfl

/-- Where refusing is what pays, the same forcing destroys the payoff, so the
premise cannot hold there. -/
example : payoffDistribution withholdRefusal = PMF.pure [((), 1)] := by
  simp [payoffDistribution, SourceProgram.run, refusalPays, withholdRefusal, SourceProgram.runFrom,
    SourceProgram.commitKernel, SourceProgram.revealKernel, SourceProgram.afterCommit,
    Config.initial, Config.defaulted, DefaultHistory.defaulted, DefaultHistory.record,
    commitSuccessor, PMF.pure_map]
  rfl

example :
    payoffDistribution (BehavioralPolicy.forceDisclose refusalPays withholdRefusal) =
      PMF.pure [((), 0)] := by
  simp [payoffDistribution, SourceProgram.run, refusalPays, withholdRefusal,
    BehavioralPolicy.forceDisclose, SourceProgram.runFrom, SourceProgram.commitKernel,
    SourceProgram.revealKernel, SourceProgram.afterCommit, Config.initial, Config.defaulted,
    DefaultHistory.defaulted, DefaultHistory.record, commitSuccessor, PMF.pure_map]
  rfl

/-- The sole executable payment rewards a failed opening. The same failed
publication contributes exactly one to the protocol's forfeit count. -/
def refusalReward (deposit : ℝ) (outcome : PublicOutcome refusalPays) : ℝ :=
  forfeitUtility refusalPays deposit (fun x who => refusalPays.publicTransfers x.2 who)
    ((), outcome) ()

/-- A unit forfeit exactly offsets the program's reward for withholding. -/
theorem refusalReward_eq (deposit : ℝ) (outcome : PublicOutcome refusalPays) :
    refusalReward deposit outcome =
      if (outcome.values.get .here : PublicationResult Bool).isFailure then 1 - deposit else 0 := by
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
    deposit * failedReveals refusalPays () outcome = _
  rw [cash, count]
  change _ = if result.isFailure then _ else _
  cases result <;> simp [GameTheory.transferAmount, PublicationResult.isFailure,
    PublicationResult.isSuccess]

def refusalLaw (policy : BehavioralPolicy (who := ()) refusalPays) :=
  (refusalPays.gameForm (Env.empty _)).play (fun _ => policy)

private theorem refusalValue (deposit : ℝ) :
    expect (refusalLaw withholdRefusal) (refusalReward deposit) = 1 - deposit ∧
    expect (refusalLaw (BehavioralPolicy.forceDisclose refusalPays withholdRefusal))
      (refusalReward deposit) = 0 := by
  simp only [refusalPays, Finset.insert_empty, gameForm, run, runFrom, Config.defaulted,
    DefaultHistory.defaulted, id_eq, Config.initial, List.filterMap_nil, List.toFinset_nil,
    Finset.notMem_empty, ↓dreduceDIte, commitKernel, commitSuccessor, ↓dreduceIte,
    List.nil_append, ↓reduceIte, Option.isNone_iff_eq_none, DefaultHistory.record,
    List.mem_toFinset, List.mem_filterMap, ↓existsAndEq, List.mem_cons, left_eq_ite_iff,
    reduceCtorEq, imp_false, Decidable.not_not, List.not_mem_nil, or_false, and_true,
    revealKernel, afterCommit, refusalLaw, withholdRefusal, dite_eq_ite, ite_self,
    PMF.pure_bind, Option.getD_some, PMF.pure_map, expect_pure,
    BehavioralPolicy.forceDisclose]
  constructor <;> rw [refusalReward_eq] <;> rfl

/-- Opening is optimal among all randomized source policies exactly at forfeits of
at least one. Below one, binding and then withholding is a strict improvement. -/
theorem opening_optimal_iff (deposit : ℝ) :
    (∀ policy, expect (refusalLaw policy) (refusalReward deposit) ≤
      expect (refusalLaw (BehavioralPolicy.forceDisclose refusalPays withholdRefusal))
        (refusalReward deposit)) ↔ 1 ≤ deposit := by
  obtain ⟨refuses, opens⟩ := refusalValue deposit
  constructor
  · intro optimal
    have bound := optimal withholdRefusal
    rw [refuses, opens] at bound
    linarith
  · intro funded policy
    rw [opens]
    apply expect_le_const _ _ (payoffIntegrable_of_bounded _ _ (C := |1 - deposit|) ?_)
    · intro outcome _
      rw [refusalReward_eq]
      split <;> linarith
    · intro outcome
      rw [refusalReward_eq]
      split <;> simp [abs_nonneg]

/-- A published value pays; a failure does not. -/
def payOnSuccess (result : PublicationResult (simpleExpr.Val BaseTy.bool)) : ℝ :=
  match result with
  | .failure => 0
  | .success _ => 1

/-- The value of a completed run to the owner, where opening is what pays. -/
def publishedPays
    (state : State simpleExpr [(bidOut, CellTy.publication BaseTy.bool),
      (bid, CellTy.commitment () BaseTy.bool)]) : ℝ :=
  payOnSuccess (state.get HasVar.here)

/-- The reversed reading, for the program whose payoff rewards refusing. -/
def refusalPaysValue
    (state : State simpleExpr [(bidOut, CellTy.publication BaseTy.bool),
      (bid, CellTy.commitment () BaseTy.bool)]) : ℝ :=
  1 - payOnSuccess (state.get HasVar.here)

/-- The premise of `Vegas.SourceProgram.DisclosesProfitably` is satisfiable: where opening is
what pays, opening is at least as good at every decision the owner could face. -/
example :
    DisclosesProfitably (who := ()) openPays publishedPays
      (fun _ => withholdOpen) withholdOpen := by
  have nonneg : ∀ result, (0 : ℝ) ≤ payOnSuccess result := by
    intro result
    unfold payOnSuccess
    split <;> norm_num
  refine ⟨fun _ config => ?_, trivial⟩
  simp only [runFrom, expect_pure, publishedPays, revealSuccessor,
    Env.cons_get_here, Bool.false_eq_true, ite_false, ite_self]
  exact nonneg _

/-- And it has content: where refusing is what pays, it fails. -/
example :
    ¬ DisclosesProfitably (who := ()) refusalPays refusalPaysValue
      (fun _ => withholdRefusal) withholdRefusal := by
  intro premise
  have applied := premise.1 rfl
    ⟨Env.cons (Val := CellVal simpleExpr) (x := bid) (τ := .commitment () .bool)
      (.success false) (Env.empty (CellVal simpleExpr)),
      [], Revelations.initial _, fun _ => [], ⟨[]⟩⟩
  simp [runFrom, refusalPaysValue, revealSuccessor, payOnSuccess, expect_pure,
    Registry.completedBy, Config.defaulted, DefaultHistory.defaulted] at applied
  norm_num at applied

end

end VegasTests.Disclosure
