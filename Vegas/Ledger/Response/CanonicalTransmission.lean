module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.SilentAction
public import Vegas.Ledger.Response.CanonicalResolution
public import Vegas.Ledger.Response.CandidateBudget
public import Vegas.Ledger.Execution.StateInvariant
public import Vegas.Ledger.Execution.AssociationEvidence

@[expose] public section

/-! # Transmission of effective graph actions at initialized turns -/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (deadlines : EventDeadlines graph)
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

/-- An effective non-silent graph action produces a concrete transmission at
an actual initialized turn, including an authentic opening whose guards reject. -/
theorem canonicalResponse_transmits_of_effective {horizon : Nat}
    {builder : (reactiveApplication deadlines leaks).Builder}
    (control : (reactiveApplication deadlines leaks).Control)
    (trace : ((reactiveApplication deadlines leaks).protocol
      (inputs.map State.initial) horizon builder).Trace
      (some control))
    (owner : Player) (event : graph.EventId)
    (turn : control.execution.application.publicView.ownTurn? owner = some event)
    (action : graph.Action event)
    (effective : EffectiveAction control.execution.application.config event action)
    (loud : ¬ SilentAction event action) :
    ∃ material, (canonicalResponse deadlines leaks owner (control.execution.logs owner)
      (control.execution.observe (reactiveApplication deadlines leaks) owner) event
        action).transmission =
        some material := by
  let app := reactiveApplication deadlines leaks
  have quiescent := reactive_history_quiescent deadlines leaks inputs horizon builder trace
  have bindingInvariant := reactiveBindingInvariant_history deadlines leaks inputs horizon builder
    trace
  obtain ⟨readyView, owned⟩ :=
    control.execution.application.publicView.ownTurn?_spec owner event turn
  have ready := (control.execution.application.publicView_eventReady event).mp readyView
  have active := control.execution.application.active_of_ready_owned quiescent ready owned
  cases node : nodeView graph event with
  | sample payload law outputEq codeEq =>
      have actorNone := nodeView_sample_actor outputEq codeEq
      rw [owned] at actorNone
      cases actorNone
  | bind actor payload outputEq codeEq =>
      have sameActor : actor = owner :=
        Option.some.inj ((nodeView_bind_actor outputEq codeEq).symm.trans owned)
      subst actor
      have present : cast (congrArg EventGraph.EventField.Action outputEq) action ≠ none := by
        simpa only [SilentAction, node] using loud
      obtain ⟨result, actionEq⟩ : ∃ result : PublicationResult (L.Val payload),
          action = cast (congrArg EventGraph.EventField.Action outputEq.symm) (some result) := by
        cases choice : cast (congrArg EventGraph.EventField.Action outputEq) action with
        | none => exact (present choice).elim
        | some result =>
            refine ⟨result, ?_⟩
            have back := congrArg
              (cast (congrArg EventGraph.EventField.Action outputEq.symm)) choice
            simpa only [cast_cast, cast_eq] using back
      have candidates := candidateRecall_history deadlines leaks inputs horizon builder trace
      obtain ⟨serial, _, selected⟩ := reactiveFreshSlot_le_recall deadlines leaks control.execution
        owner candidates
      obtain ⟨chosen, chosenEq⟩ := canonicalFreshSlot_isSome owner
        (control.execution.observe app owner).application serial selected
      rw [actionEq, canonicalResponse_binding deadlines leaks owner
        (control.execution.logs owner) (control.execution.observe app owner) event payload
        outputEq
        codeEq node active chosen chosenEq result]
      exact ⟨_, rfl⟩
  | resolve actor payload binding checks outputEq codeEq =>
      have sameActor : actor = owner :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actor
      have attempt : cast (congrArg EventGraph.EventField.Action outputEq) action = true := by
        have notFalse : cast (congrArg EventGraph.EventField.Action outputEq) action ≠ false := by
          simpa only [SilentAction, node] using loud
        exact Bool.eq_true_of_not_eq_false notFalse
      have successful : ∃ value, binding.get? control.execution.application.config.store =
          some (.success value) := by
        have possible : cast (congrArg EventGraph.EventField.Action outputEq) action = true →
            ∃ value, binding.get? control.execution.application.config.store =
              some (.success value) := by
          simpa only [EffectiveAction, node] using effective
        exact possible attempt
      obtain ⟨value, stored⟩ := successful
      obtain ⟨candidate, accepted, candidateOwner, _⟩ :=
        bindingInvariant.success_provenance binding value stored
      have observedStored : binding.get?
          (control.execution.observe app owner).application.observation.store =
            some (.success value) := by
        change binding.get? (graph.playerStore owner
          control.execution.application.config.store) = _
        rw [binding.get?_playerStore owner _ rfl, stored]
      have transmits := canonicalResponse_openable deadlines leaks owner
        (control.execution.logs owner) (control.execution.observe app owner) event owner payload
        binding checks outputEq codeEq node active value observedStored candidate accepted
        candidateOwner
      have back := congrArg (cast (congrArg EventGraph.EventField.Action outputEq.symm)) attempt
      simp only [cast_cast, cast_eq] at back
      rw [back]
      cases sent : (canonicalResponse deadlines leaks owner (control.execution.logs owner)
          (control.execution.observe app owner) event
          (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)).transmission with
      | none => exact (transmits sent).elim
      | some material => exact ⟨material, rfl⟩

end Vegas.Ledger
