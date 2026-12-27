module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.Ledger.Execution.StateInvariant

@[expose] public section

/-! # The ledger refines the event graph

Every initialized raw history projects to a graph-reachable configuration.
Every subsequent protocol transition follows a finite supported graph path,
including automatic completions after disqualification. Application
completion is conditional on the supplied ledger's completion guarantee.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- Raw message execution refines graph execution at every initialized prefix
and every transition, independently of player policies and pending visibility.
The completion condition additionally makes every typed terminal field available. -/
theorem reactive_protocol_graph_refinement (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (inputs : PMF graph.Inputs) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) :
    (∀ (before after : (reactiveApplication deadlines leaks).Control)
      (joint : Player → Option (reactiveApplication deadlines leaks).Action),
      some after ∈ ((reactiveApplication deadlines leaks).transition
        (inputs.map State.initial) horizon builder (some before) joint).support →
      Relation.ReflTransGen EventGraph.Config.Step before.execution.application.config
        after.execution.application.config) ∧
    (∀ (control : (reactiveApplication deadlines leaks).Control)
      (_trace : ((reactiveApplication deadlines leaks).protocol
        (inputs.map State.initial) horizon builder).Trace (some control)),
      (∃ initial ∈ inputs.support, control.execution.application.config.Reachable initial) ∧
      (CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder →
        ((reactiveApplication deadlines leaks).protocol (inputs.map State.initial)
          horizon builder).terminal (some control) →
        control.execution.application.config.cut.Terminal ∧
          ∀ field, (control.execution.application.config.store field).isSome = true)) := by
  constructor
  · intro before after joint supported
    exact reactive_protocol_graph_steps deadlines leaks (inputs.map State.initial)
      horizon builder before after joint supported
  · intro control trace
    obtain ⟨initial, supported, valid⟩ :=
      reactive_history_invariant deadlines leaks inputs horizon builder trace
    refine ⟨⟨initial, supported, valid.reachable⟩, ?_⟩
    intro completes terminal
    have done := completes control trace terminal
    exact ⟨done, fun field => control.execution.application.config.store_available_of_terminal
      done field⟩

end Vegas.Ledger
