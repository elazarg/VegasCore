module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Compilation.ImplementationDistance
public import Vegas.Game.Client.Implementation

@[expose] public section

/-! # Separation from unattainable laws on a fixed audited ledger -/

noncomputable section

namespace Vegas.ClientGame

open SourceProgram Interaction Ledger GameTheory GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {disqualifiedPayoff : Player → ℝ}

variable (game : ClientGame setup deadlines leaks bounds horizon builder
  parameter utility disqualifiedPayoff)

/-- A fixed finite-branching ledger admits a positive separation bound for
every unattainable joint law, independently of the compiler hypotheses. -/
theorem not_implements_iff
    [(application setup deadlines leaks).FiniteNature (initialDistribution setup) builder]
    (law : PMF (Option (Config Player L setup.program.terminalCtx) × (Player → ℝ))) :
    ¬ game.implementationProblem.Implements law (fun _ => True) ↔
      ∃ error > 0, ¬ game.implementationProblem.Approximates law (fun _ => True) error := by
  have compact : game.implementationProblem.CompactLaws (fun _ => True) :=
    InformationModel.sequentialProblem_compactLaws _ _ _ _ _ _ (by intros; trivial)
  exact compact.not_implements_iff law

end Vegas.ClientGame
