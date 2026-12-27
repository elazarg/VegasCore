module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.BindingWindowTransport
public import Vegas.EventGraph.BarrierBlocks

@[expose] public section

/-! # Native opacity across private binding runs

Jointly varying private inputs and submitting reference kernels have the same focal traffic
law through a private binding run. The ready anchor may change. Stops are determined
by focal traffic and occur no later than completion of the whole binding block.
-/

noncomputable section

namespace Vegas

open Interaction EventGraphRuntime EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Private-binding opacity holds through every traffic-determined stop no later than
completion of the whole binding block. -/
theorem bindingBlock_stopped_traffic_congr
    (relaxed : graph.RevealRelaxedOrdered)
    {horizon count leftRemaining rightRemaining turns : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat)
    {start finish : Nat} (commits : CommitRun graph start finish)
    (focal : Player) (deviation : (app).Policy)
    (stop : (app).Execution → Prop)
    [DecidablePred stop]
    (completedStops : ∀ current : (app).Execution,
      BlockDone finish current.application.config → stop current)
    (determinedStop : ∀ left right : (app).Execution,
      bindingTraffic timeouts leaks focal left =
        bindingTraffic timeouts leaks focal right →
      (stop left ↔ stop right))
    (leftReference rightReference : graph.BehavioralProfile)
    (leftSubmits : graph.SubmitsBindings leftReference)
    (rightSubmits : graph.SubmitsBindings rightReference)
    (leftStart rightStart : (app).Execution)
    (same : bindingTraffic timeouts leaks focal leftStart =
      bindingTraffic timeouts leaks focal rightStart)
    (leftTrace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨leftRemaining + count, none, leftStart⟩))
    (rightTrace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨rightRemaining + count, none, rightStart⟩))
    (leftInside : InBlock start finish leftStart.application.config)
    (rightInside : InBlock start finish rightStart.application.config)
    (leftCanonical : ∀ actor, actor ≠ focal →
      OwnSubmissionsAtTurn timeouts leaks leftStart actor ∧
        CanonicalSlotsUsed timeouts leaks leftStart actor)
    (rightCanonical : ∀ actor, actor ≠ focal →
      OwnSubmissionsAtTurn timeouts leaks rightStart actor ∧
        CanonicalSlotsUsed timeouts leaks rightStart actor) :
    let players := fun reference => Function.update
      (turnPolicy timeouts leaks bound turns firstTurnTiming reference) focal deviation
    ((app).runUntil scheduler (players leftReference) stop count leftStart).map
        (bindingTraffic timeouts leaks focal) =
      ((app).runUntil scheduler (players rightReference) stop count rightStart).map
        (bindingTraffic timeouts leaks focal) := by
  classical
  intro players
  have shaped := commits.shaped relaxed
  let invariant := fun (n : Nat) (current : (app).Execution) =>
    (∃ remaining, Nonempty (((app).protocol (inputs.map State.initial) horizon
      scheduler).Trace
      (some ⟨remaining + n, none, current⟩))) ∧
    (¬ BlockDone finish current.application.config →
      InBlock start finish current.application.config) ∧
    ∀ actor, actor ≠ focal →
      OwnSubmissionsAtTurn
        timeouts leaks current actor ∧
          CanonicalSlotsUsed timeouts leaks current actor
  have advance (reference : graph.BehavioralProfile) (n : Nat)
      (current : (app).Execution) (valid : invariant (n + 1) current)
      (running : ¬ BlockDone finish current.application.config)
      (next : (app).Execution)
      (reached : next ∈ ((app).round scheduler (players reference) current).support) :
      invariant n next := by
    obtain ⟨⟨remaining, ⟨trace⟩⟩, inside, canonical⟩ := valid
    have before : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨(remaining + n) + 1, none, current⟩) := by
      simpa only [Nat.add_assoc] using trace
    obtain ⟨nextTrace⟩ := (app).raw_trace_round (inputs.map State.initial) horizon
      scheduler
      (players reference) (remaining + n) current next before reached
    have path := reactive_round_graph_steps timeouts leaks scheduler
      (players reference) current next reached
    refine ⟨⟨remaining, ⟨nextTrace⟩⟩, ?_, ?_⟩
    · intro unfinished
      exact (inside running).path shaped path unfinished
    · intro actor foreign
      obtain ⟨own, slots⟩ := canonical actor foreign
      exact canonicalSlots_round timeouts leaks relaxed.actorSerial (by
        simpa only [players, Function.update_of_ne foreign] using
          (turnPolicy_submitsCanonically timeouts leaks bound turns
            firstTurnTiming reference actor)) (by
        simpa only [players, Function.update_of_ne foreign] using
          (turnPolicy_submitsAtTurn timeouts leaks bound turns
            firstTurnTiming reference actor)) before own slots reached
  apply ReactiveApplication.runUntil_map_congr_of_rounds app scheduler (players leftReference)
    (players rightReference) stop
    (bindingTraffic timeouts leaks focal) invariant invariant
  · intro n left right _leftValid _rightValid equal
    exact determinedStop left right equal
  · intro n left right leftValid rightValid equal notStopped
    have running : ¬ BlockDone finish left.application.config :=
      fun completed => notStopped (completedStops left completed)
    obtain ⟨⟨leftRest, ⟨leftCurrentTrace⟩⟩, currentLeftInside, currentLeftCanonical⟩ := leftValid
    obtain ⟨⟨rightRest, ⟨rightCurrentTrace⟩⟩, currentRightInside, currentRightCanonical⟩ :=
      rightValid
    have publics : left.application.publicView = right.application.publicView :=
      congrArg (fun value => value.2.2.2.2.2) equal
    have rightRunning : ¬ BlockDone finish right.application.config := by
      change ¬ ∀ event, event.val < finish → event ∈ right.application.config.cut.completed
      rw [← cut_eq_of_publicView_eq publics]
      exact running
    have leftBefore : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨(leftRest + n) + 1, none, left⟩) := by
      simpa only [Nat.add_assoc] using leftCurrentTrace
    have rightBefore : ((app).protocol (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨(rightRest + n) + 1, none, right⟩) := by
      simpa only [Nat.add_assoc] using rightCurrentTrace
    have unfinished : ¬ BlockDone finish left.application.config := running
    obtain ⟨anchor, owner, payload, anchorReady, outputEq⟩ :=
      exists_ready_binding_of_block_pending start finish commits.bindings left.application.config
        (currentLeftInside running) unfinished
    have rightReady : right.application.config.cut.Ready anchor := by
      rw [← cut_eq_of_publicView_eq publics]
      exact anchorReady
    exact bindingWindow_round_opacity (turns := turns) relaxed scheduler bound outputEq
      leftReference rightReference leftSubmits rightSubmits focal deviation equal leftBefore
      rightBefore anchorReady rightReady currentLeftCanonical currentRightCanonical
  · intro n current valid notStopped next reached
    exact advance leftReference n current valid
      (fun completed => notStopped (completedStops current completed)) next reached
  · intro n current valid notStopped next reached
    exact advance rightReference n current valid
      (fun completed => notStopped (completedStops current completed)) next reached
  · exact ⟨⟨leftRemaining, ⟨leftTrace⟩⟩, fun _ => leftInside, leftCanonical⟩
  · exact ⟨⟨rightRemaining, ⟨rightTrace⟩⟩, fun _ => rightInside, rightCanonical⟩
  · exact same

end Vegas
