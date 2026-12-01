module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.Factorization
public import Vegas.Pending.ReactiveRuntime

@[expose] public section

/-! # Accepted handles belong to the owner of their binding

Every handle the supplied runtime accepts at a field belongs to the owner of that
field's binding (`Vegas.accepted_owner_of_trace`). Initially only binding inputs
accept their initial handles; a commitment is accepted only from the owner of the
binding event it fills; every other operation leaves the table unchanged
(`Vegas.acceptedOwned_invariant`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

omit [Fintype Player] in
variable (setup timeouts leaks) in
/-- **Accepted handles are owned** by the owner of their field's binding, at
every state of the supplied runtime. -/
theorem acceptedOwned_invariant :
    (application setup timeouts leaks).Invariant (fun state => ∀ field handle,
      state.accepted field = some handle →
        ∃ payload, setup.informationGraph.layout field = .binding handle.1 payload) where
  submit state who material held field handle accepted := by
    change (submitStep (material.call.register state who) who
      material.call.packet).accepted field = _ at accepted
    rw [submitStep_accepted, Submission.register_accepted] at accepted
    exact held field handle accepted
  handle state message next held handled field handle accepted := by
    obtain ⟨native, call, nextEq⟩ := reactiveHandle_call handled
    rw [← nextEq, native.drain_tables.1] at accepted
    cases packet : message.payload.call with
    | malformed raw =>
        rw [packet] at call
        simp [EventGraphRuntime.handle] at call
    | opening named other raw =>
        rw [packet] at call
        have tables := handle_resolution_tables timeouts state native _
          (fun _ _ same => by cases same) call
        rw [tables.1] at accepted
        exact held field handle accepted
    | commitment named other =>
        rw [packet] at call
        obtain ⟨_, _, _, owner, payload, outputEq, _, _, _, candidateOwner, _, _, _⟩ :=
          (handle_commitment_iff timeouts state native message.id named other).mp call
        rw [(handle_commitment_tables timeouts state native message.id named other
          call).2.1] at accepted
        by_cases same : field = .inr named
        · subst same
          rw [Function.update_self] at accepted
          cases accepted
          exact ⟨payload, candidateOwner ▸ outputEq⟩
        · rw [Function.update_of_ne same] at accepted
          exact held field handle accepted
  environment state command next held reached field handle accepted := by
    rw [(reactiveApplication_environment_tables timeouts leaks state next command reached).1]
      at accepted
    exact held field handle accepted

/-- **Every accepted handle belongs to the owner** of its field's binding, along
every history of the one-packet game. -/
theorem accepted_owner_of_trace {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler} {control : (application setup
      timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    {field : setup.informationGraph.Field} {handle : Handle setup.informationGraph}
    (accepted : control.execution.application.accepted field = some handle) :
    ∃ payload, setup.informationGraph.layout field = .binding handle.1 payload := by
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  refine (acceptedOwned_invariant setup timeouts leaks).history
    (initialDistribution setup) horizon scheduler
    (fun state member => ?_) rawTrace field handle accepted
  rw [initialDistribution, serviceInitialDistribution, PMF.support_map] at member
  obtain ⟨_, _, rfl⟩ := member
  intro field handle initialAccepted
  obtain ⟨input, owner, payload, rfl, layoutEq, rfl⟩ :=
    State.initial_accepted_eq_some _ field handle initialAccepted
  exact ⟨payload, layoutEq⟩

end Vegas
