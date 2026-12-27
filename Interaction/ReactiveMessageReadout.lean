module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecall
public import GameTheory.Math.Probability.ConditionalObservation
public import GameTheory.Math.Probability.ExpectationConditioning

@[expose] public section

/-! # The message readout of a reactive execution

The readout retains message observations, responses and emitted envelopes,
including unpublished ones. Private application fields are absent. It is an
auxiliary proof readout, not a public observation or new state.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

theorem respond_viewer_recall_eq (left right : app.Execution) (who viewer : Principal)
    (action : app.Action) (networks : left.network = right.network)
    (before : left.observe app viewer = right.observe app viewer)
    (logs : left.logs viewer = right.logs viewer)
    (packet : ∀ submission, action.transmission = some submission →
      app.packet (app.submit left.application who submission) who
        (left.network.known who) submission =
      app.packet (app.submit right.application who submission) who
        (right.network.known who) submission) :
    (left.respond app who action).logs viewer =
      (right.respond app who action).logs viewer := by
  by_cases active : viewer = who
  · subst viewer
    rcases action with ⟨transmission⟩
    cases transmission with
    | none => simp only [Execution.respond, ↓reduceIte, logs, before]
    | some submission =>
        have payload := packet submission rfl
        rw [networks] at payload
        simp only [Execution.respond, ↓reduceIte, logs, before,
          MessageNetwork.submit, payload, networks]
  · rw [app.respond_recall_other left who viewer active action,
      app.respond_recall_other right who viewer active action, logs]

/-- The deterministic branch of the existing activation transition for one
sample of pending identifiers. -/
def Execution.sampledActivation (execution : app.Execution) (who : Principal)
    (selected : Finset (MessageId Principal)) : app.Execution :=
  { execution with
    network := execution.network.learn who selected
    environmentRecall := execution.environmentRecall ++
      [⟨execution.observeEnvironment app, .activate who⟩] }

theorem Execution.activation_samples (execution : app.Execution) (who : Principal) :
    execution.environmentStep app (.activate who) =
      (app.observePending who (execution.observationContext _)).map
        (execution.sampledActivation app who) := by
  simp only [Execution.environmentStep, PMF.map_comp]
  rfl

end Interaction.ReactiveApplication
