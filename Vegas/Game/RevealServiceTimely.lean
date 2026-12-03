module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceAsyncTimeliness
public import Vegas.Game.SourceServiceFirstTurnOpportunity
public import Vegas.Game.SourceServiceCanonicalAcceptance
public import Vegas.Game.SourceServiceCanonicalSlots
public import Vegas.Game.SourceServiceTurnSubmissions
public import Vegas.Game.SourceServiceFirstTurnMixture
public import Vegas.Pending.CanonicalOutcomePublication

@[expose] public section

/-! # Honest publications never expire

A first-turn client of a reference that opens every publication sends a fresh
opening at its first turn at each ready publication whose binding holds a
value. Before that turn the reaction contract keeps the event
inside its protected window; after it, protected inclusion settles the call
before the deadline. So an honest owner's ready publication is always within its
deadline at a scheduler boundary when the event is its actor's unique ready turn.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

variable {setup leaks}

/-- A publication whose binding holds a value can be opened. -/
theorem effectiveAction_of_bindingHolds (config : (serviceGraph setup deps).Config)
    (event : (serviceGraph setup deps).EventId)
    (publication : ((serviceGraph setup deps).outputLayout event).IsPublication)
    (holds : BindingHolds config event) :
    EffectiveAction config event (EventField.openAction _ publication) := by
  unfold BindingHolds at holds
  unfold EffectiveAction
  cases view : nodeView (serviceGraph setup deps) event with
  | resolve owner payload binding checks outputEq codeEq =>
      rw [view] at holds
      exact fun _ => holds
  | bind owner payload outputEq codeEq => trivial
  | sample payload law outputEq codeEq => trivial

/-- The canonical opening of an effective publication transmits. -/
theorem canonicalServiceDecision_opening_transmits {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    (control : (serviceApplication setup deps duration leaks).Control)
    (trace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace (some control))
    (owner : Player) (event : (serviceGraph setup deps).EventId)
    (turn : control.execution.application.publicView.ownTurn? owner = some event)
    (publication : ((serviceGraph setup deps).outputLayout event).IsPublication)
    (effective : EffectiveAction control.execution.application.config event
      (EventField.openAction _ publication)) :
    ∃ material, ((canonicalServiceDecision (serviceTimeouts setup deps duration)) leaks owner
      (control.execution.logs owner)
      (control.execution.observe (serviceApplication setup deps duration leaks) owner) event
        (EventField.openAction _ publication)).transmission = some material := by
  let app := serviceApplication setup deps duration leaks
  have facts := legalFacts setup leaks horizon scheduler control trace
  obtain ⟨readyView, owned⟩ :=
    control.execution.application.publicView.ownTurn?_spec owner event turn
  have ready := (control.execution.application.publicView_eventReady event).mp readyView
  have active := control.execution.application.active_of_ready_owned facts.quiescent ready owned
  cases node : nodeView (serviceGraph setup deps) event with
  | sample payload law outputEq codeEq =>
      have impossible := publication
      rw [outputEq] at impossible
      exact impossible.elim
  | bind actor payload outputEq codeEq =>
      have impossible := publication
      rw [outputEq] at impossible
      exact impossible.elim
  | resolve actor payload binding checks outputEq codeEq =>
      have sameActor : actor = owner :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      subst actor
      have actionEq := openAction_eq_cast_true outputEq publication
      have successful : ∃ value, binding.get? control.execution.application.config.store =
          some (.success value) := by
        have possible : cast (congrArg EventGraph.EventField.Action outputEq)
            (EventField.openAction _ publication) = true →
            ∃ value, binding.get? control.execution.application.config.store =
              some (.success value) := by
          simpa only [EffectiveAction, node] using effective
        apply possible
        rw [actionEq]
        simp only [cast_cast, cast_eq]
      obtain ⟨value, stored⟩ := successful
      obtain ⟨candidate, accepted, candidateOwner, _⟩ :=
        facts.binding.success_provenance binding value stored
      have observedStored : binding.get?
          (control.execution.observe app owner).application.observation.store =
            some (.success value) := by
        change binding.get? ((serviceGraph setup deps).playerStore owner
          control.execution.application.config.store) = _
        rw [binding.get?_playerStore owner _ rfl, stored]
      have transmits := (canonicalServiceDecision_openable (serviceTimeouts setup deps duration))
        leaks owner (control.execution.logs owner) (control.execution.observe app owner) event
        owner payload binding checks outputEq codeEq node active value observedStored candidate
        accepted candidateOwner
      rw [actionEq]
      cases sent : ((canonicalServiceDecision (serviceTimeouts setup deps duration)) leaks owner
          (control.execution.logs owner) (control.execution.observe app owner) event
          (cast (congrArg EventGraph.EventField.Action outputEq.symm) true)).transmission with
      | none => exact (transmits sent).elim
      | some material => exact ⟨material, rfl⟩

end Vegas
