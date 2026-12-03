module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealServiceSoleSegment
public import Vegas.Game.RevealServiceTimely

@[expose] public section

/-! # Graph paths for reveal-service rounds

Each supported successor of a native service round has a configuration
reachable from the round's initial configuration by a finite graph path.
The environment supplies the graph steps and the player's response preserves
the configuration.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- A round's configuration is reached from the previous one by graph steps. -/
theorem round_config_path
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {players : Player → (serviceApplication setup deps duration leaks).Policy}
    {execution next : (serviceApplication setup deps duration leaks).Execution}
    (reached : next ∈
      ((serviceApplication setup deps duration leaks).round scheduler players execution).support) :
    Relation.ReflTransGen EventGraph.Config.Step execution.application.config
      next.application.config := by
  obtain ⟨command, _, middle, moved, cases⟩ := round_cases (setup := setup) leaks reached
  have path := ((reactiveApplication_graphSteps (serviceTimeouts setup deps duration))
    leaks).environmentStep execution middle command moved
  rcases cases with ⟨_, rfl⟩ | ⟨who, _, response, _, rfl⟩
  · exact path
  · rw [((reactive_respond_application (serviceTimeouts setup deps duration)) leaks middle who
      response).1]
    exact path

end Vegas
