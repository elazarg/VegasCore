module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecall
public import Interaction.ReactiveEnvironmentStep
public import Interaction.ReactiveServiceInvariant

@[expose] public section

/-! # Envelope serials count fresh own submissions

The network counter is determined by existing player recall. Silence,
passive reads and inclusion do not allocate a serial. This holds for arbitrary
raw responses and schedulers, independently of packet conformance.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} (app : ReactiveApplication Principal)

def Action.isSubmission (action : app.Action) : Bool :=
  match action.transmission with
  | some _ => true
  | none => false

def submissionCount (past : List app.PlayerEntry) : Nat :=
  past.countP fun entry => entry.action.isSubmission app

def Execution.SerialRecall (execution : app.Execution) : Prop :=
  ∀ who, execution.network.nextSerial who = app.submissionCount (execution.logs who)

theorem initial_serialRecall (state : app.State) :
    (Execution.initial app state).SerialRecall app := fun _ => rfl

variable [DecidableEq Principal]

theorem respond_serialRecall (execution : app.Execution) (who : Principal)
    (action : app.Action) (valid : execution.SerialRecall app) :
    (execution.respond app who action).SerialRecall app := by
  intro observer
  have earlier := valid observer
  rcases action with ⟨transmission⟩
  cases transmission with
  | none =>
      by_cases same : observer = who
      · subst observer
        simpa [Execution.respond, submissionCount, Action.isSubmission] using earlier
      · simpa [Execution.respond, same] using earlier
  | some submission =>
      by_cases same : observer = who
      · subst observer
        simpa [Execution.respond, MessageNetwork.submit, submissionCount,
          Action.isSubmission] using earlier
      · simpa [Execution.respond, MessageNetwork.submit, same] using earlier

theorem environment_serialRecall (execution next : app.Execution) (command : app.Command)
    (valid : execution.SerialRecall app)
    (reached : next ∈ (execution.environmentStep app command).support) :
    next.SerialRecall app := by
  apply app.environmentStep_cases execution next command reached
    (predicate := fun _ next => next.SerialRecall app)
  · exact valid
  · exact fun _ _ _ => valid
  · intro id
    cases found : execution.network.lookup id <;>
      simpa [Execution.SerialRecall, Execution.includePending,
        MessageNetwork.includePending, found] using valid
  · exact fun _ _ _ => valid

theorem serialRecallInvariant (scheduler : app.Scheduler) :
    app.ServiceInvariant scheduler (fun execution => execution.SerialRecall app) where
  respond := app.respond_serialRecall
  environment execution next command valid _ reached :=
    app.environment_serialRecall execution next command valid reached

theorem serialRecall_history (scheduler : app.Scheduler) (initial : PMF app.State)
    (horizon : Nat) {state : app.ProtocolState}
    (trace : (app.protocol initial horizon scheduler).Trace state) :
    serviceInvariant (fun execution => execution.SerialRecall app) state :=
  (app.serialRecallInvariant scheduler).history initial horizon
    (fun state _ => app.initial_serialRecall state) trace

theorem environmentStep_nextSerial (execution next : app.Execution) (command : app.Command)
    (reached : next ∈ (execution.environmentStep app command).support) :
    next.network.nextSerial = execution.network.nextSerial := by
  apply app.environmentStep_cases execution next command reached
    (predicate := fun _ next => next.network.nextSerial = execution.network.nextSerial)
  · rfl
  · intros; rfl
  · intro id
    cases found : execution.network.lookup id <;>
      simp [Execution.includePending, MessageNetwork.includePending, found]
  · intros; rfl

end Interaction.ReactiveApplication
