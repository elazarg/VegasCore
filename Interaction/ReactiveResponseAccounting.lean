module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveHistory

@[expose] public section

/-! # Response counts in actual reactive histories

Every scheduler activation either awaits its one response or has added that
response to the player's recall. This conservation law counts the commands in
the actual environment transcript and permits arbitrary conditional scheduling.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

theorem environmentStep_environmentRecall (execution next : app.Execution) (command : app.Command)
    (reached : next ∈ (execution.environmentStep app command).support) :
    next.environmentRecall = execution.environmentRecall ++
      [⟨execution.observeEnvironment app, command⟩] := by
  obtain ⟨updated, _, rfl⟩ := PMF.support_map .. ▸ reached
  rfl

end Interaction.ReactiveApplication
