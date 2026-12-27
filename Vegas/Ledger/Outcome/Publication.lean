module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Outcome.KeyPublication
public import Vegas.EventGraph.DecisionTwin
public import Vegas.Ledger.Outcome.EffectiveOpening

@[expose] public section

/-! # Canonical outcome law across publication rounds

The canonical outcome law observes the final configuration through a readout.
Equality of full key laws suffices for every key-determined readout. When the
reference never disqualifications, protected publication rounds can also be classified
by the exact sets of disqualifications permitted as exceptions.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- The canonical run law of a profile from a configuration, read through `read`. -/
def outcomeDistribution {Outcome : Type*} (profile : graph.BehavioralProfile)
    (read : graph.Config → Outcome) (config : graph.Config) : PMF Outcome :=
  (graph.runPlan (graph.policyPlan profile graph.canonicalScheduler) config.remaining config).map
    read

/-- A publication's binding holds a value. -/
def BindingHolds (config : graph.Config) (event : graph.EventId) : Prop :=
  match nodeView graph event with
  | .resolve _ _ binding _ _ _ => ∃ value, binding.get? config.store = some (.success value)
  | _ => True

/-- A key-determined readout has the same law wherever the canonical key law is
the same. -/
theorem outcomeDistribution_eq_of_canonicalDistribution_eq {Outcome : Type*}
    {profile : graph.BehavioralProfile}
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    {left right : graph.Config} (same : canonicalDistribution profile left = canonicalDistribution
      profile right) :
    outcomeDistribution profile read left = outcomeDistribution profile read right := by
  classical
  let key : _ → Outcome := fun value =>
    if found : ∃ config : graph.Config, runKey config = value then read (Classical.choose found)
    else read left
  have factor : read = key ∘ runKey := by
    funext config
    have found : ∃ other : graph.Config, runKey other = runKey config := ⟨config, rfl⟩
    simp only [Function.comp_apply, key, dite_eq_left found]
    exact (keyed _ _ (Classical.choose_spec found)).symm
  unfold outcomeDistribution
  rw [factor, ← PMF.map_comp, ← PMF.map_comp]
  exact congrArg (PMF.map key) same

/-- Automatic completion preserves the outcome law of a
ready-independent profile through a key-determined readout. -/
theorem outcomeDistribution_drain {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (state : EventGraphRuntime.State graph) :
    outcomeDistribution profile read state.drain.config = outcomeDistribution profile read
      state.config :=
  outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
    (EventGraphRuntime.State.drain_canonicalDistribution independent state)

/-- An initial segment of the canonical executor preserves its terminal continuation law. -/
theorem runPlan_bind_outcomeDistribution {Outcome : Type*} (profile : graph.BehavioralProfile)
    (read : graph.Config → Outcome) :
    ∀ count config,
      (graph.runPlan (graph.policyPlan profile graph.canonicalScheduler) count config).bind
        (outcomeDistribution profile read) = outcomeDistribution profile read config := by
  let plan := graph.policyPlan profile graph.canonicalScheduler
  have head (config : graph.Config) (pending : ¬ config.cut.Terminal) :
      (plan config pending).bind (fun choice =>
        (config.step choice.1.1 choice.1.2 choice.2).bind (outcomeDistribution profile read)) =
          outcomeDistribution profile read config := by
    obtain ⟨remaining, fuel⟩ : ∃ remaining, config.remaining = remaining + 1 := by
      have nonzero : config.remaining ≠ 0 := by
        intro zero
        exact pending (config.terminal_iff_remaining_zero.mpr zero)
      exact Nat.exists_eq_succ_of_ne_zero nonzero
    unfold outcomeDistribution
    conv_rhs => rw [fuel, EventGraph.runPlan, dite_eq_right pending, PMF.map_bind]
    apply bind_congr_on_support _
    intro choice _
    rw [PMF.map_bind]
    apply bind_congr_on_support _
    intro next reached
    have progress := config.remaining_step choice.1.1 choice.1.2 choice.2 next reached
    rw [show next.remaining = remaining by omega]
  intro count
  induction count with
  | zero => intro config; exact PMF.pure_bind _ _
  | succ count ih =>
      intro config
      by_cases terminal : config.cut.Terminal
      · rw [EventGraph.runPlan, dite_eq_left terminal, PMF.pure_bind]
      · rw [EventGraph.runPlan, dite_eq_right terminal, PMF.bind_bind]
        calc
          _ = (plan config terminal).bind (fun choice =>
              (config.step choice.1.1 choice.1.2 choice.2).bind
                (outcomeDistribution profile read)) := by
            apply bind_congr_on_support _
            intro choice _
            rw [PMF.bind_bind]
            exact bind_congr_on_support _ (fun next _ => ih next)
          _ = _ := head config terminal

/-- A continuation supported on empty disqualifications has no current disqualification.
This uses only the absorbing graph semantics. -/
theorem disqualified_eq_empty_of_outcomeDistribution
    (profile : graph.BehavioralProfile) (config : graph.Config)
    (clean : outcomeDistribution profile Config.disqualified config = PMF.pure ∅) :
    config.disqualified = ∅ := by
  obtain ⟨final, selected⟩ := (graph.runPlan (graph.policyPlan profile graph.canonicalScheduler)
    config.remaining config).support_nonempty
  have observed : final.disqualified ∈ (outcomeDistribution profile Config.disqualified
      config).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, selected, rfl⟩
  rw [clean, PMF.mem_support_pure_iff] at observed
  have growing := Config.Step.path_disqualified_mono
    (runPlan_graph_steps (graph.policyPlan profile graph.canonicalScheduler)
      config.remaining config final selected)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro who member
  have later := growing member
  simp only [observed, Finset.notMem_empty] at later

private theorem disqualificationDistribution_eq_of_canonicalDistribution_eq
    {profile : graph.BehavioralProfile}
    {left right : graph.Config}
    (same : canonicalDistribution profile left = canonicalDistribution profile right) :
    outcomeDistribution profile Config.disqualified left = outcomeDistribution profile
      Config.disqualified right :=
  outcomeDistribution_eq_of_canonicalDistribution_eq Config.disqualified
    (fun _ _ equal => disqualified_eq_of_completionOf_eq (congrArg (fun key => key.2.2) equal)) same

/-- If an ordinary-opening continuation never disqualifications, every ready publication
has an accepted opening. This is a property of the semantic continuation law. -/
theorem openingAccepted_of_disqualificationDistribution
    {profile : graph.BehavioralProfile} (independent : ReadyIndependent profile)
    (opens : OpensPublications profile) (config : graph.Config)
    (law : outcomeDistribution profile Config.disqualified config = PMF.pure ∅)
    (event : graph.EventId) (ready : config.cut.Ready event)
    (publication : (graph.outputLayout event).IsPublication) :
    openingAccepted event config.store = true := by
  have clear := disqualified_eq_empty_of_outcomeDistribution profile config law
  obtain ⟨owner, payload, binding, checks, outputEq, codeEq, node⟩ :=
    exists_resolve_of_publication publication
  have owned := nodeView_resolve_actor outputEq codeEq
  have active : owner ∉ config.disqualified := by rw [clear]; simp
  by_contra different
  have rejected : openingAccepted event config.store = false := Bool.eq_false_iff.mpr different
  let action := cast (congrArg EventField.Action outputEq.symm) true
  let failed := config.complete event ready action
    (cast (congrArg EventField.Value outputEq.symm) .failure)
  have member : failed ∈ (config.step event ready action).support := by
    rw [step_of_opening_rejected config event ready node rejected action]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have prescribed : actionDistribution profile config event = PMF.pure action := by
    rw [actionDistribution_of_actor profile config owned, dite_eq_right active,
      opens config event owner owned publication active,
      openAction_eq_cast_true outputEq publication]
  have same := State.canonicalDistribution_of_mem_step_of_actionDistribution independent config
    failed event ready
    owner owned action prescribed member
  have failedClear := disqualified_eq_empty_of_outcomeDistribution profile failed
    ((disqualificationDistribution_eq_of_canonicalDistribution_eq same).trans law)
  have inactive : owner ∈ failed.disqualified := by
    change owner ∈ (config.complete event ready action _).disqualifications.disqualified
    rw [EventGraph.Config.complete_disqualifications,
      config.completion_resolve_newlyDisqualified event owner
      payload binding checks outputEq codeEq true .failure, ite_eq_right active]
    simp only [PublicationResult.isFailure, ite_true, Disqualifications.disqualified_record_some,
      Finset.mem_insert, true_or]
  rw [failedClear] at inactive
  simp at inactive

/-- When the reference never disqualifications, a round preserves its full key law outside
a specified set of exceptional sets of disqualified players exactly when each due owner is an
allowed singleton. No restriction is placed on the client responses. -/
theorem reactive_round_publication_disqualifications_iff
    {profile : graph.BehavioralProfile} (independent : ReadyIndependent profile)
    (opens : OpensPublications profile) (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (players : Player → (reactiveApplication timeouts leaks).Policy)
    (execution : (reactiveApplication timeouts leaks).Execution)
    (law : outcomeDistribution profile Config.disqualified execution.application.config = PMF.pure
      ∅)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (exception : Finset Player → Prop) :
    (∀ scheduler next, next ∈ ((reactiveApplication timeouts leaks).round scheduler players
      execution).support →
      exception next.application.config.disqualified ∨
        (next.application.config.disqualified = ∅ ∧ canonicalDistribution profile
          next.application.config = canonicalDistribution profile execution.application.config)) ↔
    ∀ event owner, execution.application.Due timeouts event →
      graph.actor? event = some owner → exception {owner} := by
  have clear := disqualified_eq_empty_of_outcomeDistribution profile execution.application.config
      law
  rw [reactive_round_publication_iff independent opens timeouts leaks players execution publications
    (fun config => exception config.disqualified ∨ (config.disqualified = ∅ ∧
      canonicalDistribution profile config =
        canonicalDistribution profile execution.application.config))
    (fun config same => Or.inr ⟨disqualified_eq_empty_of_outcomeDistribution profile config
      ((disqualificationDistribution_eq_of_canonicalDistribution_eq same).trans law), same⟩)
    (fun state => by rw [state.drain_disqualified, State.drain_canonicalDistribution independent])]
  constructor
  · intro checked event owner due actor
    have result := checked event owner due actor (by rw [clear]; simp)
    rw [State.completeFailure_disqualified _ _ _ owner actor, clear] at result
    exact result.resolve_right (fun h => (Finset.singleton_nonempty owner).ne_empty h.1)
  · intro allowed event owner due actor _
    left
    rw [State.completeFailure_disqualified _ _ _ owner actor, clear]
    exact allowed event owner due actor

end Vegas.EventGraphRuntime
