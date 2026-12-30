module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Scheduling
public import GameTheory.Compilation.MixtureSimulation

@[expose] public section

/-! # Exact scheduling equivalence for compiler-generated graphs -/

noncomputable section

namespace Vegas.EventGraph

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- Observe the complete typed terminal store while forgetting its terminality
certificate and chronological trace. -/
def terminalStore (result : graph.gameSignature.Outcome) :
    EventGraph.Store graph.layout := result.1.store

end Vegas.EventGraph

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The compiled graph game under the supplied public scheduler. -/
def eventGame (setup : Setup (Player := Player) (L := L))
    (scheduler : setup.programOrderGraph.PublicScheduler) : GameForm Player :=
  setup.programOrderGraph.gameForm
    (setup.initialDistribution.map fun initial => setup.eventInputs initial) scheduler

/-- The same compiled game under its canonical scheduler. -/
def canonicalEventGame (setup : Setup (Player := Player) (L := L)) : GameForm Player :=
  setup.eventGame setup.programOrderGraph.canonicalScheduler

/-- The program-order graph gives every public scheduler the same full outcome law. -/
theorem eventGame_play_eq (setup : Setup (Player := Player) (L := L))
    (first second : setup.programOrderGraph.PublicScheduler)
    (profile : setup.programOrderGraph.BehavioralProfile) :
    (setup.eventGame first).play profile = (setup.eventGame second).play profile := by
  unfold eventGame EventGraph.gameForm
  simp only [PMF.bind_map]
  apply bind_congr_on_support _
  intro initial _
  exact toProgramOrderGraph_terminalOutcomes_eq setup.program profile first second _

/-- Scheduling preserves every terminal observation with unchanged player strategies.
Each unilateral deviation has the same law as that one deviation canonically. -/
def eventSchedulingSimulationOn {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (observe : setup.programOrderGraph.gameSignature.Outcome → Observation) :
    GameForm.MixtureSimulationOn setup.canonicalEventGame (setup.eventGame scheduler)
      observe observe (fun _ _ => True) where
  compileStrategy _ strategy := strategy
  honest_law profile := by
    change ((setup.eventGame scheduler).play profile).map observe =
      (setup.canonicalEventGame.play profile).map observe
    exact congrArg (PMF.map observe)
      (setup.eventGame_play_eq scheduler setup.programOrderGraph.canonicalScheduler profile)
  compiled_considered _ _ := trivial
  deviation_mixture profile who replacement _ := by
    refine ⟨PMF.pure replacement, ?_⟩
    rw [PMF.pure_bind]
    change ((setup.eventGame scheduler).play (Profile.update profile who replacement)).map observe =
      (setup.canonicalEventGame.play (Profile.update profile who replacement)).map observe
    exact congrArg (PMF.map observe)
      (setup.eventGame_play_eq scheduler setup.programOrderGraph.canonicalScheduler _)

end Vegas.SourceProgram.Setup
