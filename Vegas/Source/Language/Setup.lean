module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.Semantics

@[expose] public section

/-! # Setups

A setup is a program with the distribution of its inputs and the disqualification transfers. The
inputs are public, private to a player, or sealed. The players use one behavioral profile for all
inputs.
-/

noncomputable section
namespace Vegas.SourceProgram

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [R : IExpr.ResultTypes L]

/-- Finiteness applies to new binding decisions and imposes no restriction on
initial parameters, chance distributions, or publication payloads. -/
def FiniteBindingTypes : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    SourceProgram Player L Γ O → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ _ next => FiniteBindingTypes next
  | _, _, .commit (payload := payload) _ _ _ _ next =>
      Finite (L.Val payload) ∧ FiniteBindingTypes next
  | _, _, .reveal _ _ _ _ _ _ next => FiniteBindingTypes next

/-- A checked source program whose initial state is sampled before play. -/
structure Setup where
  context : SourceCtx Player L
  namesNodup : (context.map Prod.fst).Nodup
  initialDistribution : PMF (State L context)
  /-- The commitments that are already made when the play starts. -/
  sealedInputs : Finset VarId
  program : SourceProgram Player L context sealedInputs
  sealedInputs_eq : sealedInputs = commitmentNames context
  /-- The money that replaces all payouts of a player that is disqualified. -/
  disqualificationTransfers : Player → Int

namespace Setup

/-- The private initial draw has finitely many outcomes. A mixture drawn before
it, or a finite message alphabet read from it, needs this; a probability mass
function need not satisfy it. -/
class FiniteInitialSupport (setup : Setup (Player := Player) (L := L)) : Prop where
  support_finite : setup.initialDistribution.support.Finite

theorem initialDistribution_support_finite (setup : Setup (Player := Player) (L := L))
    [setup.FiniteInitialSupport] : setup.initialDistribution.support.Finite :=
  FiniteInitialSupport.support_finite

def run (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) :
    PMF (Config Player L setup.program.terminalCtx) :=
  setup.initialDistribution.bind fun initial => SourceProgram.run setup.program profile initial

/-- The public result law of a profile. `run` keeps the complete terminal
state; only this projection is an outcome. -/
def publicRun (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) :
    PMF (SourceProgram.PublicOutcome setup.program) :=
  (setup.run profile).map (SourceProgram.publicOutcome setup.program)

def gameForm (setup : Setup (Player := Player) (L := L)) : GameForm Player where
  sig := SourceProgram.gameSignature setup.program
  play := setup.publicRun

end Setup
end Vegas.SourceProgram
