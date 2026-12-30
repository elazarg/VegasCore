module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Expr.Simple
public import Vegas.Game.Program.Payouts
public import Vegas.Game.Program.AbstractHistory

@[expose] public section

/-! # Monty Hall with two guests

The host hides a car behind one of the doors `0, …, n` while two guests pick doors, and both
picks are published. The host then opens a door that neither guest picked and that hides no car,
each guest chooses a final door other than the open one, and finally the car is revealed. The
open door is checked against the picks when it is published. The rule that it hides no car reads
the host's own hidden commitment, so that rule is checked only when the car is revealed.
-/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram EventGraph GameTheory GameTheory.Math.Probability

inductive Player where
  | host
  | ann
  | bob
  deriving DecidableEq, Fintype

open Player

/-- The doors `0, …, n`. -/
abbrev door (n : Nat) : BaseTy := .range 0 n

abbrev Door (n : Nat) := Val (door n)

/-- Hiding the car and the first picks are unconstrained. -/
def anyDoor {Γ : SourceCtx Player simpleExpr} (n : Nat) (who : Player) (name : VarId) :
    SourceGuard simpleExpr Γ who name (door n) :=
  .single {
    schema := []
    schemaNames := by simp
    subjectFresh := by simp
    code := .constBool true
    reads := fun var => nomatch var }

/-- The door in variable `name` differs from the door in variable `other`. -/
def differs {Γ : SourceCtx Player simpleExpr} (n : Nat) (who : Player) (name other : VarId)
    (fresh : name ∉ [other]) (read : SourceGuardRead Γ who (door n)) :
    SourceClause simpleExpr Γ who name (door n) where
  schema := [(other, door n)]
  schemaNames := by simp
  subjectFresh := fresh
  code := .notBool (.eq (.var name .here) (.var other (.there .here)))
  reads := fun | .here => read

/-- The open door differs from both published picks and from the hidden car. Each condition is a
clause of its own, so a missing pick does not discharge the other two. -/
def goatGuard {Γ : SourceCtx Player simpleExpr} (n : Nat)
    (annPick : HasVar Γ 3 (.publication (door n))) (bobPick : HasVar Γ 4 (.publication (door n)))
    (car : HasVar Γ 0 (.commitment host (door n))) :
    SourceGuard simpleExpr Γ host 5 (door n) where
  clauses := [differs n host 5 3 (by simp) (.publication annPick),
    differs n host 5 4 (by simp) (.publication bobPick),
    differs n host 5 0 (by simp) (.commitment car)]

/-- The final door differs from the published open door. -/
def finalGuard {Γ : SourceCtx Player simpleExpr} (n : Nat) (who : Player) (name : VarId)
    (fresh : name ∉ [(6 : VarId)]) (goat : HasVar Γ 6 (.publication (door n))) :
    SourceGuard simpleExpr Γ who name (door n) :=
  .single (differs n who name 6 fresh (.publication goat))

/-- A guest whose final choice fails is paid nothing. Otherwise it is paid if its door hides the
car, or if the host failed to reveal the car. -/
def guestPay {n : Nat} (car final : PublicationResult (Door n)) : Int :=
  if final.isFailure then 0 else if car.isFailure then 100 else if final = car then 100 else 0

/-- The host keeps one hundred for each guest that missed the car, unless it failed to reveal. -/
def hostPay {n : Nat} (car annFinal bobFinal : PublicationResult (Door n)) : Int :=
  if car.isFailure then 0
  else (if annFinal = car then 0 else 100) + (if bobFinal = car then 0 else 100)

def pay {n : Nat} (car annFinal bobFinal : PublicationResult (Door n)) : Player → Int
  | host => hostPay car annFinal bobFinal
  | ann => guestPay car annFinal
  | bob => guestPay car bobFinal

def guestCash {Γ : CtxSimple} {n : Nat} (car final : Expr Γ (.result (door n))) : Expr Γ .int :=
  .ite (.isFailure final) (.constInt 0)
    (.ite (.isFailure car) (.constInt 100)
      (.ite (.eq final car) (.constInt 100) (.constInt 0)))

def hostCash {Γ : CtxSimple} {n : Nat} (car annFinal bobFinal : Expr Γ (.result (door n))) :
    Expr Γ .int :=
  .ite (.isFailure car) (.constInt 0)
    (.addInt (.ite (.eq annFinal car) (.constInt 0) (.constInt 100))
      (.ite (.eq bobFinal car) (.constInt 0) (.constInt 100)))

/-- Variables `0`, `1`, `2` bind the car and the picks, `3`, `4` publish the picks, `5`, `6` bind
and publish the open door, `7`, `8` bind and `9`, `10` publish the final doors, and `11` publishes
the car. -/
def program (n : Nat) : SourceProgram Player simpleExpr [] ∅ :=
  .commit 0 host (by simp) (anyDoor n host 0) <|
  .commit 1 ann (by simp) (anyDoor n ann 1) <|
  .commit 2 bob (by simp) (anyDoor n bob 2) <|
  .reveal 3 ann 1 (by simp) (.there .here) (by simp) <|
  .reveal 4 bob 2 (by simp) (.there .here) (by simp) <|
  .commit 5 host (by simp) (goatGuard n (.there .here) .here
    (.there (.there (.there (.there .here))))) <|
  .reveal 6 host 5 (by simp) .here (by simp) <|
  .commit 7 ann (by simp) (finalGuard n ann 7 (by simp) .here) <|
  .commit 8 bob (by simp) (finalGuard n bob 8 (by simp) (.there .here)) <|
  .reveal 9 ann 7 (by simp) (.there .here) (by simp) <|
  .reveal 10 bob 8 (by simp) (.there .here) (by simp) <|
  .reveal 11 host 0 (by simp)
    (.there (.there (.there (.there (.there (.there (.there (.there (.there (.there .here))))))))))
    (by simp) <|
  .ret [(host, hostCash (.var 11 .here) (.var 9 (.there (.there .here))) (.var 10 (.there .here))),
    (ann, guestCash (.var 11 .here) (.var 9 (.there (.there .here)))),
    (bob, guestCash (.var 11 .here) (.var 10 (.there .here)))]

def setup (n : Nat) : Setup (Player := Player) (L := simpleExpr) where
  context := []
  namesNodup := by simp
  initialDistribution := PMF.pure (Env.empty (VarVal simpleExpr))
  sealedInputs := ∅
  program := program n
  sealedInputs_eq := rfl
  disqualificationTransfers := fun _ => 0

theorem eval_guestCash {Γ : CtxSimple} {n : Nat} (car final : Expr Γ (.result (door n)))
    (env : PlainEnv Γ) :
    evalExpr (guestCash car final) env = guestPay (evalExpr car env) (evalExpr final env) := by
  simp only [guestCash, guestPay, evalExpr, evalExprDeps]
  simp only [decide_eq_true_eq]

theorem eval_hostCash {Γ : CtxSimple} {n : Nat}
    (car annFinal bobFinal : Expr Γ (.result (door n))) (env : PlainEnv Γ) :
    evalExpr (hostCash car annFinal bobFinal) env =
      hostPay (evalExpr car env) (evalExpr annFinal env) (evalExpr bobFinal env) := by
  simp only [hostCash, hostPay, evalExpr, evalExprDeps]
  simp only [decide_eq_true_eq]

/-- The executable payout expressions compute the payout table. -/
theorem publicTransfers_eq {n : Nat} (outcome : PublicOutcome (program n)) (who : Player) :
    (program n).publicTransfers outcome who =
      pay (outcome.values.get .here) (outcome.values.get (.there (.there .here)))
        (outcome.values.get (.there .here)) who := by
  have entries : (program n).publicPayouts outcome =
      [host, ann, bob].map fun who => (who, pay (outcome.values.get .here)
        (outcome.values.get (.there (.there .here))) (outcome.values.get (.there .here)) who) := by
    change [(host, evalExpr _ outcome.values), (ann, evalExpr _ outcome.values),
      (bob, evalExpr _ outcome.values)] = _
    rw [eval_hostCash, eval_guestCash, eval_guestCash]
    rfl
  unfold SourceProgram.publicTransfers
  rw [entries]
  cases who <;> simp [transferAmount]

/-- Each player's utility is the money it receives, with the disqualification transfer after a
disqualification.
-/
def utility {n : Nat} (result : Unit × PublicOutcome (program n)) (who : Player) : ℝ :=
  (setup n).transfers result.2 who

theorem utility_bounds {n : Nat} (result : Unit × PublicOutcome (program n)) (who : Player) :
    0 ≤ utility result who ∧ utility result who ≤ 200 := by
  unfold utility Setup.transfers
  split_ifs
  · norm_num [setup]
  · change 0 ≤ (program n).publicTransfers result.2 who ∧
      (program n).publicTransfers result.2 who ≤ 200
    rw [publicTransfers_eq]
    unfold pay hostPay guestPay
    cases who <;> dsimp only <;> split_ifs <;> norm_num

theorem utility_bounded {n : Nat} (who : Player) :
    ∃ bound, ∀ outcome, |utility (n := n) outcome who| ≤ bound :=
  ⟨200, fun outcome => abs_le.mpr
    ⟨by linarith [(utility_bounds outcome who).1], (utility_bounds outcome who).2⟩⟩

instance (n : Nat) : (setup n).FiniteInitialSupport where
  support_finite := by change (PMF.pure _).support.Finite; simp

theorem finiteBindingTypes (n : Nat) : (program n).FiniteBindingTypes := by
  have finite : Finite (Door n) := inferInstanceAs (Finite (Set.Icc (0 : Int) (0 + n)))
  exact ⟨finite, finite, finite, finite, finite, finite, trivial⟩

end Vegas.Examples.TwoGuests
