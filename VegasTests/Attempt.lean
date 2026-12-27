module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.WithholdingForfeit

@[expose] public section

/-! # Regression for forcing attempts

Two programs with the same shape and opposite payoffs. In the first, opening is
what pays, so forcing the owner to open turns nothing into something and the
premise of `Vegas.SourceProgram.DisclosesProfitably` is what makes that an improvement. In the
second, refusing is what pays, so forcing the owner to open destroys the payoff
-- which is the point of carrying the premise rather than claiming the class is
preserved outright.
-/

namespace VegasTests.Attempt

open Vegas Vegas.SourceProgram GameTheory.Math.Probability Vegas.Examples.WithholdingForfeit

noncomputable section

/-- Bind a Boolean and open it; a published value pays, failure does not. -/
def openPays : SourceProgram Unit simpleExpr [] ∅ :=
  .commit bid () (by decide) openGuard <|
  .reveal bidOut () bid (by decide) .here (by decide) <|
  .ret [((), .ite (.isFailure (.var bidOut .here)) (.constInt 0) (.constInt 1))]

/-- Bind a value and then refuse to open it. -/
def withholdOpen : BehavioralPolicy (who := ()) openPays :=
  (fun _ _ _ => PMF.pure (some (.success false)), fun _ _ _ => PMF.pure false, PUnit.unit)

/-- Withholding is outside the class of policies that attempt every reveal. -/
example : ¬ Attempting openPays withholdOpen := by
  intro h
  exact h.1 rfl
    ⟨sourceObserve () (Env.cons (Val := CellVal simpleExpr) (x := bid)
      (τ := .commitment () .bool) (.success false) (Env.empty (CellVal simpleExpr))), ⟨[]⟩, []⟩
    (by simp [DecisionView.disqualified, Disqualifications.disqualified])
    (by simp [withholdOpen])

example : Attempting openPays (BehavioralPolicy.forceAttempt openPays withholdOpen) :=
  attempting_forceAttempt openPays withholdOpen

def payoffDistribution {p : SourceProgram Unit simpleExpr [] ∅}
    (policy : BehavioralPolicy (who := ()) p) : PMF (List (Unit × Int)) :=
  (p.run (fun _ => policy) (Env.empty (CellVal simpleExpr))).map
    (fun terminal => p.evaluatePayouts terminal.state)

/-- Withholding where opening pays is worth nothing. -/
example : payoffDistribution withholdOpen = PMF.pure [((), 0)] := by
  simp [payoffDistribution, SourceProgram.run, openPays, withholdOpen, SourceProgram.runFrom,
    SourceProgram.commitKernel, SourceProgram.revealKernel, SourceProgram.afterCommit,
    Config.initial, Config.disqualified, Disqualifications.disqualified, Disqualifications.record,
    commitSuccessor, PMF.pure_map]
  rfl

/-- Forcing the owner to open collects the payoff it was refusing. -/
example :
    payoffDistribution (BehavioralPolicy.forceAttempt openPays withholdOpen) = PMF.pure
      [((), 1)] := by
  simp [payoffDistribution, SourceProgram.run, openPays, withholdOpen,
    BehavioralPolicy.forceAttempt, SourceProgram.runFrom, SourceProgram.commitKernel,
    SourceProgram.revealKernel, SourceProgram.afterCommit, Config.initial, Config.disqualified,
    Disqualifications.disqualified, Disqualifications.record, commitSuccessor, PMF.pure_map]
  rfl

/-- Where refusing is what pays, the same forcing destroys the payoff, so the
premise cannot hold there. -/
example : payoffDistribution withholdRefusal = PMF.pure [((), 1)] := by
  simp [payoffDistribution, SourceProgram.run, refusalPays, withholdRefusal, SourceProgram.runFrom,
    SourceProgram.commitKernel, SourceProgram.revealKernel, SourceProgram.afterCommit,
    Config.initial, Config.disqualified, Disqualifications.disqualified, Disqualifications.record,
    commitSuccessor, PMF.pure_map]
  rfl

example :
    payoffDistribution (BehavioralPolicy.forceAttempt refusalPays withholdRefusal) =
      PMF.pure [((), 0)] := by
  simp [payoffDistribution, SourceProgram.run, refusalPays, withholdRefusal,
    BehavioralPolicy.forceAttempt, SourceProgram.runFrom, SourceProgram.commitKernel,
    SourceProgram.revealKernel, SourceProgram.afterCommit, Config.initial, Config.disqualified,
    Disqualifications.disqualified, Disqualifications.record, commitSuccessor, PMF.pure_map]
  rfl

end

end VegasTests.Attempt
