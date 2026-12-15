module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalKeyPublication
public import Vegas.EventGraph.DecisionTwin
public import Vegas.Pending.EffectiveOpening

@[expose] public section

/-! # Canonical outcome law across publication rounds

The canonical outcome law observes the final configuration through a readout.
Equality of full key laws suffices for every key-determined readout. When the
reference never defaults, protected publication rounds can also be classified
by the exact sets of defaults permitted as exceptions.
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

/-- A publication's binding holds a failure. -/
def BindingFails (config : graph.Config) (event : graph.EventId) : Prop :=
  match nodeView graph event with
  | .resolve _ _ binding _ _ _ => binding.get? config.store = some .failure
  | _ => False

omit [DecidableEq Player] in
/-- A ready publication's binding holds a value or a failure. -/
theorem bindingHolds_or_fails (config : graph.Config) (event : graph.EventId)
    (ready : config.cut.Ready event) (publication : (graph.outputLayout event).IsPublication) :
    BindingHolds config event ∨ BindingFails config event := by
  unfold BindingHolds BindingFails
  cases view : nodeView graph event with
  | bind owner payload outputEq codeEq =>
      have impossible := publication
      rw [outputEq] at impossible
      exact impossible.elim
  | sample payload law outputEq codeEq =>
      have impossible := publication
      rw [outputEq] at impossible
      exact impossible.elim
  | resolve owner payload binding checks outputEq codeEq =>
      have footprint := EventCode.readFields_cast outputEq (graph.nodes event)
      rw [codeEq] at footprint
      have present := binding.get?_isSome config.store
        (config.read_available ready (by
          rw [← footprint]
          exact Finset.mem_insert_self _ _))
      cases stored : binding.get? config.store with
      | none =>
          rw [stored] at present
          cases present
      | some result =>
          cases result with
          | failure => exact Or.inr stored
          | success value => exact Or.inl ⟨value, stored⟩

omit [DecidableEq Player] in
theorem BindingHolds.not_fails {config : graph.Config} {event : graph.EventId}
    (holds : BindingHolds config event) : ¬ BindingFails config event := by
  intro failed
  unfold BindingHolds at holds
  unfold BindingFails at failed
  cases view : nodeView graph event with
  | resolve owner payload binding checks outputEq codeEq =>
      rw [view] at holds failed
      obtain ⟨value, stored⟩ := holds
      change binding.get? config.store = some .failure at failed
      rw [stored] at failed
      cases failed
  | bind owner payload outputEq codeEq =>
      rw [view] at failed
      exact failed
  | sample payload law outputEq codeEq =>
      rw [view] at failed
      exact failed

omit [DecidableEq Player] in
/-- A failed binding stays failed while stored fields are kept. -/
theorem BindingFails.keep {before after : graph.Config} {event : graph.EventId}
    (kept : ∀ field value, before.store field = some value → after.store field = some value)
    (failed : BindingFails before event) : BindingFails after event := by
  unfold BindingFails at failed ⊢
  split at failed
  · exact FieldRef.get?_preserved _ _ _ kept _ failed
  · exact failed.elim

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

/-- Automatic default completion preserves the outcome law of a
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

/-- A continuation supported on empty public defaults has no current default.
This uses only the absorbing graph semantics. -/
theorem defaulted_eq_empty_of_outcomeDistribution
    (profile : graph.BehavioralProfile) (config : graph.Config)
    (clean : outcomeDistribution profile Config.defaulted config = PMF.pure ∅) :
    config.defaulted = ∅ := by
  obtain ⟨final, selected⟩ := (graph.runPlan (graph.policyPlan profile graph.canonicalScheduler)
    config.remaining config).support_nonempty
  have observed : final.defaulted ∈ (outcomeDistribution profile Config.defaulted config).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, selected, rfl⟩
  rw [clean, PMF.mem_support_pure_iff] at observed
  have growing := Config.Step.path_defaulted_mono
    (runPlan_graph_steps (graph.policyPlan profile graph.canonicalScheduler)
      config.remaining config final selected)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro who member
  have later := growing member
  simp only [observed, Finset.notMem_empty] at later

private theorem defaultDistribution_eq_of_canonicalDistribution_eq
    {profile : graph.BehavioralProfile}
    {left right : graph.Config}
    (same : canonicalDistribution profile left = canonicalDistribution profile right) :
    outcomeDistribution profile Config.defaulted left = outcomeDistribution profile
      Config.defaulted right :=
  outcomeDistribution_eq_of_canonicalDistribution_eq Config.defaulted
    (fun _ _ equal => defaulted_eq_of_completionOf_eq (congrArg (fun key => key.2.2) equal)) same

/-- If an ordinary-opening continuation never defaults, every ready publication
has an accepted opening. This is a property of the semantic continuation law. -/
theorem openingAccepted_of_defaultDistribution
    {profile : graph.BehavioralProfile} (independent : ReadyIndependent profile)
    (opens : OpensPublications profile) (config : graph.Config)
    (law : outcomeDistribution profile Config.defaulted config = PMF.pure ∅)
    (event : graph.EventId) (ready : config.cut.Ready event)
    (publication : (graph.outputLayout event).IsPublication) :
    openingAccepted event config.store = true := by
  have clear := defaulted_eq_empty_of_outcomeDistribution profile config law
  obtain ⟨owner, payload, binding, checks, outputEq, codeEq, node⟩ :=
    exists_resolve_of_publication publication
  have owned := nodeView_resolve_actor outputEq codeEq
  have active : owner ∉ config.defaulted := by rw [clear]; simp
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
  have failedClear := defaulted_eq_empty_of_outcomeDistribution profile failed
    ((defaultDistribution_eq_of_canonicalDistribution_eq same).trans law)
  have inactive : owner ∈ failed.defaulted := by
    change owner ∈ (config.complete event ready action _).defaults.defaulted
    rw [EventGraph.Config.complete_defaults, config.completion_resolve_defaultEvent event owner
      payload binding checks outputEq codeEq true .failure, ite_eq_right active]
    simp only [PublicationResult.isFailure, ite_true, DefaultHistory.defaulted_record_some,
      Finset.mem_insert, true_or]
  rw [failedClear] at inactive
  simp at inactive

/-- When the reference never defaults, a round preserves its full key law outside
a specified set of exceptional default outcomes exactly when each due owner is an
allowed singleton. No restriction is placed on the client responses. -/
theorem reactive_round_publication_defaults_iff
    {profile : graph.BehavioralProfile} (independent : ReadyIndependent profile)
    (opens : OpensPublications profile) (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (players : Player → ((reactiveApplication timeouts) leaks).Policy)
    (execution : ((reactiveApplication timeouts) leaks).Execution)
    (law : outcomeDistribution profile Config.defaulted execution.application.config = PMF.pure ∅)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (exception : Finset Player → Prop) :
    (∀ scheduler next, next ∈ (((reactiveApplication timeouts) leaks).round scheduler players
      execution).support →
      exception next.application.config.defaulted ∨
        (next.application.config.defaulted = ∅ ∧ canonicalDistribution profile
          next.application.config = canonicalDistribution profile execution.application.config)) ↔
    ∀ event owner, execution.application.Due timeouts event →
      graph.actor? event = some owner → exception {owner} := by
  have clear := defaulted_eq_empty_of_outcomeDistribution profile execution.application.config law
  rw [reactive_round_publication_iff independent opens timeouts leaks players execution publications
    (fun config => exception config.defaulted ∨ (config.defaulted = ∅ ∧
      canonicalDistribution profile config =
        canonicalDistribution profile execution.application.config))
    (fun config same => Or.inr ⟨defaulted_eq_empty_of_outcomeDistribution profile config
      ((defaultDistribution_eq_of_canonicalDistribution_eq same).trans law), same⟩)
    (fun state => by rw [state.drain_defaulted, State.drain_canonicalDistribution independent])]
  constructor
  · intro checked event owner due actor
    have result := checked event owner due actor (by rw [clear]; simp)
    rw [State.completeFailure_defaulted _ _ _ owner actor, clear] at result
    exact result.resolve_right (fun h => (Finset.singleton_nonempty owner).ne_empty h.1)
  · intro allowed event owner due actor _
    left
    rw [State.completeFailure_defaulted _ _ _ owner actor, clear]
    exact allowed event owner due actor

end Vegas.EventGraphRuntime
