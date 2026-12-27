module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessageNetworkCounters
public import Interaction.ReactiveEnvironmentStep
public import Interaction.ReactivePublication

@[expose] public section

/-! # Every legal reactive prefix retains a fresh envelope identifier -/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

theorem serialsBeforeNextInvariant (builder : app.Builder) :
    app.RunInvariant builder (fun execution => execution.network.SerialsBeforeNext) where
  respond execution who action valid := by
    rcases action with ⟨transmission⟩
    cases transmission with
    | none => exact valid
    | some submission =>
        exact valid.submit who
          (app.packet (app.submit execution.application who submission) who
            (execution.network.known who) submission)
  environment execution next command valid _ reached := by
    apply app.environmentStep_cases execution next command reached
      (predicate := fun _ next => next.network.SerialsBeforeNext)
    · exact valid
    · exact fun who selected _ => valid.learn who selected
    · intro id
      change (execution.includePending app id).network.SerialsBeforeNext
      rw [app.includePending_network]
      exact valid.includePending id
    · exact fun _ _ _ => valid

theorem serialsBeforeNext_history (builder : app.Builder)
    (initial : PMF app.State) (horizon : Nat) {state : app.ProtocolState}
    (trace : (app.protocol initial horizon builder).Trace state) :
    runInvariant (fun execution => execution.network.SerialsBeforeNext) state :=
  (app.serialsBeforeNextInvariant builder).history initial horizon
    (fun _ _ => MessageNetwork.SerialsBeforeNext.empty) trace

end Interaction.ReactiveApplication
