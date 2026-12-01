module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DirectedRepairResponse

@[expose] public section

/-! # Actual scheduler traces through directed binding repair

The repair frame preserves the scheduler's actual view and private command
recall. Therefore the same scheduler command remains supported. A paired actual
environment operation extends the repaired one-packet history, with the same
complete operational record when its delivered-value guard holds.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

private theorem environment_step_supported {Principal : Type} [DecidableEq Principal]
    (app : ReactiveApplication Principal) (menu : app.ResponseMenu) (initial : PMF app.State)
    (horizon : Nat) (scheduler : app.Scheduler) (remaining : Nat)
    (execution next : app.Execution) (command : app.Command)
    (joint : Principal → Option app.Action)
    (legal : (menu.protocol initial horizon scheduler).Legal
      (some ⟨remaining + 1, none, execution⟩) joint)
    (chosen : command ∈ (scheduler execution.environmentRecall
      (execution.observeEnvironment app)).support)
    (reached : next ∈ (execution.environmentStep app command).support) :
    some ⟨remaining, command.actor? app, next⟩ ∈
      ((menu.protocol initial horizon scheduler).step
        (some ⟨remaining + 1, none, execution⟩) ⟨joint, legal⟩).support := by
  change _ ∈ ((scheduler execution.environmentRecall
    (execution.observeEnvironment app)).bind _).support
  rw [PMF.support_bind]
  refine Set.mem_iUnion₂.mpr ⟨command, chosen, ?_⟩
  rw [PMF.support_map]
  exact ⟨next, reached, rfl⟩

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

namespace DirectedBindingFrame

variable {memory : BindingMemory timeouts leaks} {owner : Player}
  {original repaired nextOriginal nextRepaired : (application setup timeouts leaks).Execution}

/-- Supported scheduler commands transport through actual repaired environment
operations. Both executions retain the same command, remaining horizon, and
activation target, rather than an independently selected delivery schedule. -/
theorem environment_trace (frame : DirectedBindingFrame (timeouts := timeouts) memory owner original
  repaired)
    (remaining : Nat)
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some ⟨remaining + 1, none, original⟩))
    (imagePrior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some ⟨remaining + 1, none, repaired⟩))
    (records : operationalRecord setup timeouts leaks bounds horizon scheduler prior =
      operationalRecord setup timeouts leaks bounds horizon scheduler imagePrior)
    (command : (application setup timeouts leaks).Command)
    (chosen : command ∈ (scheduler original.environmentRecall
      (original.observeEnvironment (application setup timeouts leaks))).support)
    (left : nextOriginal ∈ (original.environmentStep (application setup timeouts leaks)
      command).support)
    (right : nextRepaired ∈ (repaired.environmentStep (application setup timeouts leaks)
      command).support)
    (after : BindingMemory.Frame timeouts leaks memory owner nextOriginal nextRepaired)
    (delivered : deliveredValue setup timeouts leaks owner
        (nextOriginal.observe (application setup timeouts leaks) owner) =
      deliveredValue setup timeouts leaks owner (nextRepaired.observe (application setup timeouts
        leaks) owner)) :
    DirectedBindingFrame (timeouts := timeouts) memory owner nextOriginal nextRepaired ∧
      ∃ trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
          (some ⟨remaining, command.actor? (application setup timeouts leaks), nextRepaired⟩),
        operationalRecord setup timeouts leaks bounds horizon scheduler trace =
          operationalState setup timeouts leaks
              (some ⟨remaining, command.actor? (application setup timeouts leaks), nextOriginal⟩) ::
            operationalRecord setup timeouts leaks bounds horizon scheduler prior := by
  have repairedFrame := frame.environmentStep command nextOriginal
    nextRepaired left right after
  refine ⟨repairedFrame, ?_⟩
  let joint : Player → Option (application setup timeouts leaks).Action := fun _ => none
  have legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal
      (some ⟨remaining + 1, none, repaired⟩) joint := by
    constructor
    · simp [onePacketProtocol, ReactiveApplication.ResponseMenu.protocol,
        ReactiveApplication.terminal]
    · intro actor
      simp [joint, onePacketProtocol, ReactiveApplication.ResponseMenu.protocol,
        ReactiveApplication.actor]
  have chosenRepair : command ∈ (scheduler repaired.environmentRecall
      (repaired.observeEnvironment (application setup timeouts leaks))).support := by
    rw [← frame.service, ← frame.toFrame.environment]
    exact chosen
  have realized : some ⟨remaining, command.actor? (application setup timeouts leaks),
    nextRepaired⟩ ∈
      ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step
        (some ⟨remaining + 1, none, repaired⟩) ⟨joint, legal⟩).support := by
    exact environment_step_supported (application setup timeouts leaks)
      (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler remaining
      repaired nextRepaired command joint legal chosenRepair right
  refine ⟨imagePrior.extend joint legal realized, ?_⟩
  change operationalState setup timeouts leaks
      (some ⟨remaining, command.actor? (application setup timeouts leaks), nextRepaired⟩) ::
        operationalRecord setup timeouts leaks bounds horizon scheduler imagePrior = _
  rw [← records, ← after.operationalState repairedFrame.recalled delivered]

end DirectedBindingFrame

end Vegas
