module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ExclusionPolicyDistribution
public import Vegas.EventGraph.SchedulerErasure

@[expose] public section

/-! # Canonical key distribution under native automatic completion

For a ready-independent reference profile the canonical law of the final store
and completion records can step any ready event first. Automatic completion of a
defaulted owner's ready event executes that owner's forced failure, which is the
profile's own action law there, so draining preserves the canonical key law on
every graph, without a sequential ordering premise.
-/

noncomputable section

namespace Vegas.EventGraphRuntime.State

open EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A step of an owned ready event with the action the profile prescribes there
deterministically preserves the canonical key law of a ready-independent
profile. -/
theorem canonicalDistribution_of_mem_step_of_actionDistribution {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (config next : graph.Config)
    (event : graph.EventId) (ready : config.cut.Ready event) (owner : Player)
    (acting : graph.actor? event = some owner) (action : graph.Action event)
    (prescribed : actionDistribution profile config event = PMF.pure action)
    (member : next ∈ (config.step event ready action).support) :
    canonicalDistribution profile next = canonicalDistribution profile config := by
  obtain ⟨result, law⟩ := config.step_eq_pure_of_actor event ready action owner acting
  rw [law, PMF.mem_support_pure_iff] at member
  subst next
  have stepLaw : eventStep profile config event ready = PMF.pure result := by
    unfold eventStep
    rw [prescribed, PMF.pure_bind, law]
  rw [← independent.eventStep_bind_canonicalDistribution _ config rfl event ready, stepLaw,
    PMF.pure_bind]

/-- A step of a defaulted owner's ready event preserves the canonical key law of
a ready-independent profile, whatever action it is given. -/
theorem canonicalDistribution_of_mem_step_defaulted {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (config next : graph.Config)
    (event : graph.EventId) (ready : config.cut.Ready event) (owner : Player)
    (acting : graph.actor? event = some owner) (inactive : owner ∈ config.defaulted)
    (action : graph.Action event) (member : next ∈ (config.step event ready action).support) :
    canonicalDistribution profile next = canonicalDistribution profile config := by
  obtain ⟨result, law⟩ := config.step_eq_pure_of_actor event ready action owner acting
  rw [law, PMF.mem_support_pure_iff] at member
  subst next
  have stepLaw : eventStep profile config event ready = PMF.pure result := by
    unfold eventStep
    rw [actionDistribution_of_actor profile config acting, dite_eq_left inactive, PMF.pure_bind,
      config.step_eq_of_defaulted event ready owner acting inactive _ action, law]
  rw [← independent.eventStep_bind_canonicalDistribution _ config rfl event ready, stepLaw,
    PMF.pure_bind]

/-- One automatic completion preserves the canonical key law of a
ready-independent profile. -/
theorem completeAutomatic_canonicalDistribution {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    canonicalDistribution profile (state.completeAutomatic event eligible).config =
      canonicalDistribution profile state.config := by
  obtain ⟨owner, acting, inactive⟩ := eligible.owned
  obtain ⟨action, supported⟩ := state.completeAutomatic_step event eligible
  exact canonicalDistribution_of_mem_step_defaulted independent _ _ event eligible.1 owner acting
    inactive
    action supported

/-- Bounded automatic draining preserves the canonical key law of a
ready-independent profile. -/
theorem drain_canonicalDistribution {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (state : State graph) :
    canonicalDistribution profile state.drain.config = canonicalDistribution profile state.config :=
  drainFuel_induction (fun current => canonicalDistribution profile current.config =
      canonicalDistribution profile state.config)
    (fun before event eligible previous =>
      (completeAutomatic_canonicalDistribution independent before event eligible).trans previous)
    state.config.remaining state rfl

end Vegas.EventGraphRuntime.State

namespace Vegas.EventGraphRuntime

open EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

end Vegas.EventGraphRuntime
