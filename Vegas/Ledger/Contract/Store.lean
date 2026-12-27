module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Progress

@[expose] public section

/-! # Immutable event-store prefixes

Once a typed field is available, no native action changes its value. This
includes arbitrary player commands, malformed traffic, and expiry.
Endpoint-conditioned replay may therefore read an earlier public result from
a later observation without adding that observation to a runtime policy.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

namespace EventGraphRuntime

/-- Any accepted packet retains every already stored typed value. -/
theorem handle_store_of_some (timeouts : EventTimeouts graph)
    (state next : State graph) (message : Message Player (Payload graph))
    (accepted : handle timeouts state message = some next)
    (field : graph.Field) (value : (graph.layout field).Value)
    (stored : state.config.store field = some value) :
    next.config.store field = some value := by
  obtain ⟨event, _, ready, action, member⟩ :=
    handle_config_mem_step timeouts state next message accepted
  exact state.config.step_store_of_some next.config event ready action member field value stored

/-- Chance, clocks, and expiry preserve every field already present. -/
theorem environmentStep_store_of_some (timeouts : EventTimeouts graph)
    (state next : State graph) (command : EnvironmentCommand graph)
    (member : next ∈ (environmentStep timeouts state command).support)
    (field : graph.Field) (value : (graph.layout field).Value)
    (stored : state.config.store field = some value) :
    next.config.store field = some value := by
  cases command with
  | advanceClock =>
      simp only [environmentStep, PMF.mem_support_pure_iff _ _] at member
      subst next
      exact stored
  | executeSample event =>
      obtain ⟨_, stutter | step⟩ :=
        environmentStep_executeSample_config_activated timeouts state next event member
      · rw [stutter.1]
        exact stored
      · obtain ⟨ready, action, member, _⟩ := step
        exact state.config.step_store_of_some next.config event ready action member
          field value stored
  | expire event =>
      obtain ⟨_, stutter | step⟩ :=
        environmentStep_expire_config_activated timeouts state next event member
      · rw [stutter.1]
        exact stored
      · obtain ⟨ready, action, member, _⟩ := step
        exact state.config.step_store_of_some next.config event ready action member
          field value stored

end EventGraphRuntime
end Vegas
