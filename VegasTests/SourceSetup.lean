module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Setup
public import Vegas.Expr.Simple

@[expose] public section

/-! # A shared-policy private setup regression -/

namespace VegasTests.SourceSetup

open GameTheory GameTheory.Math.Probability Vegas

noncomputable section

inductive Player where
  | alice
  | bob
  deriving DecidableEq

abbrev secret : VarId := 0
abbrev guess : VarId := 1
abbrev guessOut : VarId := 2
abbrev secretOut : VarId := 3

abbrev InitialCtx : SourceCtx Player simpleExpr :=
  [(secret, .commitment .alice .bool)]

def guessGuard : SourceGuard simpleExpr InitialCtx .bob guess .bool :=
  .single {
    schema := []
    schemaNames := by decide
    subjectFresh := by decide
    code := .constBool true
    reads := fun h => nomatch h }

def program : SourceProgram Player simpleExpr InitialCtx {secret} :=
  .commit guess .bob (by decide) guessGuard <|
  .reveal guessOut .bob guess (by decide) .here (by decide) <|
  .reveal secretOut .alice secret (by decide) (.there (.there .here)) (by decide) <|
  .ret []

def initialState (bit : Bool) : State simpleExpr InitialCtx :=
  Env.cons (x := secret) (.success bit) (Env.empty (VarVal simpleExpr))

def fairSetup : SourceProgram.Setup (Player := Player) (L := simpleExpr) where
  context := InitialCtx
  namesNodup := by decide
  initialDistribution := mix (1 / 2) (by norm_num) (by norm_num)
    (PMF.pure (initialState false)) (PMF.pure (initialState true))
  sealedInputs := {secret}
  program := program
  sealedInputs_eq := rfl
  disqualificationTransfers := fun _ => 0

/-- Bob receives no value for Alice's private variable in either world. This is
the information-theoretic reason one shared guessing policy cannot optimize
separately for both draws. -/
theorem bob_initial_secret_hidden (bit : Bool) :
    (sourceObserve Player.bob (initialState bit)).vars.get
      (.here : HasVar InitialCtx secret (.commitment Player.alice .bool)) = none := by
  change (if Player.alice = Player.bob then
    some ((initialState bit).get (.here : HasVar InitialCtx secret
      (.commitment Player.alice .bool))) else none) = none
  simp

/-- The setup prior really contains both private worlds with equal weight. -/
theorem fairSetup_initialDistribution :
    fairSetup.initialDistribution =
      mix (1 / 2) (by norm_num) (by norm_num)
        (PMF.pure (initialState false)) (PMF.pure (initialState true)) := by
  rfl

def profile (chosen : Bool) : SourceProgram.BehavioralProfile program := fun
  | .alice =>
      ((fun h => nomatch h),
        ((fun h => nomatch h),
          (fun _ _ _ => PMF.pure true, PUnit.unit)))
  | .bob =>
      (fun _ _ _ => PMF.pure (some (.success chosen)),
        (fun _ _ _ => PMF.pure true,
          ((fun h => nomatch h), PUnit.unit)))

end
end VegasTests.SourceSetup
