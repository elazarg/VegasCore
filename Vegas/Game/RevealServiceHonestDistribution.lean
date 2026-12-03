module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealServiceSoleSegment
public import Vegas.Game.RevealServiceTimely

@[expose] public section

/-! # The honest outcome law with concurrent reveals

When only independent reveals are concurrent, honest clients of an opening,
ready-independent reference keep the reference's outcome law at every scheduler
boundary, under every public scheduler. A round in which every ready event is a
publication preserves the law, because honest publications stay within their
deadline whenever their binding holds a value. Otherwise a single solitary event
is ready, and the run until it completes preserves the law. Induction on the
rounds left gives the law of the whole run.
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

section Induction

variable {horizon turns : Nat} {scheduler :
    (serviceApplication setup deps duration leaks).Scheduler}
  {delay bound : (serviceGraph setup deps).EventId → Nat}

end Induction

end Vegas
