module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Vegas.Ledger.Response.ExecutionFacts
public import Vegas.Ledger.Execution.SuccessfulOutput
public import Vegas.EventGraph.ResolutionProvenance

@[expose] public section

/-! # Survival for an owner with one binding and its publication -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- A successful publication rules out every possible disqualification of a player
whose only owned events are the binding and its resolution. -/
theorem active_of_paired_publication {inputLaw : PMF graph.Inputs} {horizon : Nat}
    {schedule : (app).Scheduler} (control : (app).Control)
    (trace : ((app).protocol (inputLaw.map State.initial) horizon schedule).Trace (some control))
    (owner : Player) (bind reveal : graph.EventId)
    (events : ∀ e, graph.actor? e = some owner → e = bind ∨ e = reveal)
    (payload : L.Ty)
    (ref : FieldRef graph.layout (.binding owner payload)) (field : ref.field = .inr bind)
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout reveal = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes reveal) =
      .resolve owner payload ref checks)
    (value : L.Val payload)
    (published : (⟨.inr reveal, layout⟩ : FieldRef graph.layout (.publication payload)).get?
      control.execution.application.config.store = some (.success value)) :
    owner ∉ control.execution.application.config.disqualified := by
  have facts := legalFacts timeouts leaks inputLaw horizon schedule control trace
  obtain ⟨_, _, state⟩ := reactive_history_invariant timeouts leaks inputLaw horizon schedule trace
  have stored := state.reachable.publication_binding reveal owner payload ref checks layout
    code value published
  intro inactive
  obtain ⟨event, owned, failed⟩ :=
    (DisqualificationEvidence.history_disqualified_iff timeouts leaks inputLaw horizon schedule
      trace
      owner).mp inactive
  rcases events event owned with rfl | rfl
  · exact (outputSucceeded_of_ref _ _ ref field stored (by intro h; cases h)).not_publicFailure
      facts.binding failed
  · let output : FieldRef graph.layout (.publication payload) := ⟨.inr event, layout⟩
    exact (outputSucceeded_of_ref _ event output rfl published
      (by intro h; cases h)).not_publicFailure facts.binding failed

end Vegas.EventGraphRuntime
