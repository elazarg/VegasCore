module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalOutcomePublication
public import Vegas.Pending.EffectiveOpening

@[expose] public section

/-! # Publication rounds when only accepted openings are timely

Effective-opening clients open a publication only when the opening would be
accepted; at a rejected opening they stay silent and the publication may
expire. Expiry withholds, which publishes a failure and defaults the owner,
exactly as the rejected opening of an always-open reference does. This leaves
only accepted openings to check when the readout ignores defaulters' decisions.
If it can also distinguish success from failure, every due accepted opening
of an active owner is an obstruction.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- An expiry at a rejected opening of an active owner preserves the outcome
law of an opening reference. -/
theorem outcomeDistribution_of_rejected_expiry {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (config next : graph.Config) (event : graph.EventId) (ready : config.cut.Ready event)
    {owner : Player} {payload : L.Ty} {binding : FieldRef graph.layout (.binding owner payload)}
    {checks : List (GuardCheck graph.layout payload)}
    {outputEq : graph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks}
    (node : nodeView graph event = .resolve owner payload binding checks outputEq codeEq)
    (rejected : openingAccepted event config.store = false)
    (active : owner ∉ config.defaulted) (action : graph.Action event)
    (member : next ∈ (config.step event ready action).support) :
    outcomeDistribution profile read next = outcomeDistribution profile read config := by
  have owned : graph.actor? event = some owner := nodeView_resolve_actor outputEq codeEq
  have publication : (graph.outputLayout event).IsPublication := by
    rw [outputEq]
    trivial
  let opening := EventField.openAction _ publication
  rw [step_of_opening_rejected config event ready node rejected action,
    PMF.mem_support_pure_iff] at member
  subst next
  have openedMember : config.complete event ready opening
      (cast (congrArg EventField.Value outputEq.symm) .failure) ∈
        (config.step event ready opening).support := by
    rw [step_of_opening_rejected config event ready node rejected opening]
    exact PMF.mem_support_pure_iff _ _ |>.mpr rfl
  have prescribed : actionDistribution profile config event = PMF.pure opening := by
    rw [actionDistribution_of_actor profile config owned, dite_eq_right active]
    exact opens config event owner owned publication active
  rw [← outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
    (State.canonicalDistribution_of_mem_step_of_actionDistribution independent _ _ event ready
      owner owned opening
      prescribed openedMember)]
  unfold outcomeDistribution
  exact runPlan_map_of_failed_publication profile graph.canonicalScheduler read invariant _
    config event ready outputEq codeEq active action opening

/-- On erasure-invariant readouts, the only possible obstructions to preserving
the outcome law are due publications that would actually succeed. The readout
may give failure and opening the same law. -/
theorem reactive_round_outcome_iff {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (players : Player → ((reactiveApplication timeouts) leaks).Policy)
    (execution : ((reactiveApplication timeouts) leaks).Execution)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication) :
    (∀ scheduler next, next ∈ (((reactiveApplication timeouts) leaks).round scheduler players
      execution).support → outcomeDistribution profile read next.application.config =
        outcomeDistribution profile read execution.application.config) ↔
    ∀ event owner (due : execution.application.Due timeouts event),
      graph.actor? event = some owner → owner ∉ execution.application.config.defaulted →
      openingAccepted event execution.application.config.store = true →
        outcomeDistribution profile read (execution.application.completeFailure event
          due.ready).config = outcomeDistribution profile read execution.application.config := by
  rw [reactive_round_publication_iff independent opens timeouts leaks players execution publications
    (fun config => outcomeDistribution profile read config =
      outcomeDistribution profile read execution.application.config)
    (fun _ => outcomeDistribution_eq_of_canonicalDistribution_eq read keyed)
    (fun state => by rw [outcomeDistribution_drain independent read keyed])]
  refine ⟨fun checked event owner due actor active _ => checked event owner due actor active, ?_⟩
  intro checked event owner due actor active
  cases accepted : openingAccepted event execution.application.config.store with
  | true => exact checked event owner due actor active accepted
  | false =>
    obtain ⟨who, _, _, _, outputEq, codeEq, node⟩ :=
      exists_resolve_of_publication (publications event due.ready)
    obtain rfl := Option.some.inj (actor.symm.trans (nodeView_resolve_actor outputEq codeEq))
    obtain ⟨action, step⟩ := execution.application.completeFailure_step event due.ready actor
    exact outcomeDistribution_of_rejected_expiry independent opens read keyed invariant _ _
      event due.ready node accepted active action step

/-- Stored event outputs persist. If a readout separates two such outputs,
the continuation laws have disjoint supports, even under different profiles. -/
theorem outcomeDistribution_disjoint_of_outputs {Outcome : Type*} (read : graph.Config → Outcome)
    (event : graph.EventId) {left right : graph.Config}
    {first second : (graph.outputLayout event).Value}
    (stored : left.outputs event = some first) (other : right.outputs event = some second)
    (separate : ∀ a b : graph.Config, a.outputs event = some first →
      b.outputs event = some second → read a ≠ read b)
    (one two : graph.BehavioralProfile) :
    Disjoint (outcomeDistribution one read left).support
      (outcomeDistribution two read right).support := by
  have fixed (profile : graph.BehavioralProfile) (config : graph.Config)
      (value : (graph.outputLayout event).Value) (known : config.outputs event = some value)
      (outcome : Outcome) (member : outcome ∈ (outcomeDistribution profile read config).support) :
      ∃ final, read final = outcome ∧ final.outputs event = some value := by
    obtain ⟨final, reached, rfl⟩ := PMF.support_map .. ▸ member
    refine ⟨final, rfl, ?_⟩
    exact Config.Step.path_store_of_some
      (runPlan_graph_steps (graph.policyPlan profile graph.canonicalScheduler)
        _ config final reached) (.inr event) value known
  apply Set.disjoint_left.mpr
  intro outcome seen shared
  obtain ⟨a, aRead, aValue⟩ := fixed one left first stored outcome seen
  obtain ⟨b, bRead, bValue⟩ := fixed two right second other outcome shared
  exact separate a b aValue bValue (aRead.trans bRead.symm)

/-- Observing success versus failure suffices. The payload can remain private. -/
def DistinguishesPublicationFailure {Outcome : Type*} (read : graph.Config → Outcome)
    (event : graph.EventId) : Prop :=
  ∀ {payload : L.Ty} (kind : graph.outputLayout event = .publication payload)
    (value : L.Val payload) (left right : graph.Config),
    left.outputs event = some (cast (congrArg EventField.Value kind.symm) .failure) →
    right.outputs event = some (cast (congrArg EventField.Value kind.symm) (.success value)) →
    read left ≠ read right

/-- For a readout that distinguishes failure from success, expiring an accepted
opening leaves no possible outcome in common with the reference. -/
theorem State.completeFailure_disjoint {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (state : State graph) (event : graph.EventId) (ready : state.config.cut.Ready event)
    (visible : DistinguishesPublicationFailure read event)
    (owner : Player) (actor : graph.actor? event = some owner)
    (active : owner ∉ state.config.defaulted)
    (accepted : openingAccepted event state.config.store = true) :
    Disjoint (outcomeDistribution profile read (state.completeFailure event ready).config).support
      (outcomeDistribution profile read state.config).support := by
  unfold openingAccepted at accepted
  cases node : nodeView graph event with
  | bind | sample => rw [node] at accepted; cases accepted
  | resolve who payload binding checks outputEq codeEq =>
    obtain rfl := Option.some.inj (actor.symm.trans (nodeView_resolve_actor outputEq codeEq))
    rw [node] at accepted
    dsimp only at accepted
    obtain ⟨value, result⟩ : ∃ value,
        EventCode.resolveOutput? binding checks true state.config.store =
          some (.success value) := by
      cases evaluated : EventCode.resolveOutput? binding checks true state.config.store with
      | none => rw [evaluated] at accepted; cases accepted
      | some output =>
        cases output with
        | failure => rw [evaluated] at accepted; cases accepted
        | success value => exact ⟨value, rfl⟩
    let action := cast (congrArg EventField.Action outputEq.symm) true
    let output := cast (congrArg EventField.Value outputEq.symm) (.success value)
    have publication : (graph.outputLayout event).IsPublication := by rw [outputEq]; trivial
    have prescribed : actionDistribution profile state.config event = PMF.pure action := by
      rw [actionDistribution_of_actor profile state.config actor, dite_eq_right active,
        opens state.config event owner actor publication active,
        openAction_eq_cast_true outputEq publication]
    have member : state.config.complete event ready action output ∈
        (state.config.step event ready action).support := by
      unfold action output
      rw [state.config.step_eq_map_of_code event ready outputEq
        (.resolve owner payload binding checks) codeEq true (PMF.pure (.success value))]
      · simp
      · change (EventCode.resolveOutput? binding checks
          (if owner ∈ state.config.defaulted then false else true) state.config.store).map
          PMF.pure = _
        rw [ite_eq_right active, result]
        rfl
    have law := outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
      (State.canonicalDistribution_of_mem_step_of_actionDistribution independent _ _
        event ready owner actor action prescribed member)
    rw [← law]
    unfold State.completeFailure
    rw [node]
    exact outcomeDistribution_disjoint_of_outputs read event
      (state.config.complete_output_same event ready _ _) (state.config.complete_output_same
        event ready action output) (visible outputEq value) profile profile

/-- **Sharp visibility criterion.** For a key-determined readout ignoring the decisions
of defaulters and detecting publication failures, universal preservation is
equivalent to the absence of due, accepted openings of active owners. -/
theorem reactive_round_visible_iff {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (players : Player → ((reactiveApplication timeouts) leaks).Policy)
    (execution : ((reactiveApplication timeouts) leaks).Execution)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (visible : ∀ event, execution.application.Due timeouts event →
      DistinguishesPublicationFailure read event) :
    (∀ scheduler next, next ∈ (((reactiveApplication timeouts) leaks).round scheduler players
      execution).support → outcomeDistribution profile read next.application.config =
        outcomeDistribution profile read execution.application.config) ↔
    ∀ event owner, execution.application.Due timeouts event → graph.actor? event = some owner →
      owner ∉ execution.application.config.defaulted →
        openingAccepted event execution.application.config.store = false := by
  rw [reactive_round_outcome_iff independent opens read keyed invariant timeouts leaks players
    execution publications]
  constructor
  · intro checked event owner due actor active
    apply Bool.eq_false_iff.mpr
    intro accepted
    have apart := execution.application.completeFailure_disjoint independent opens read keyed
      event due.ready (visible event due) owner actor active accepted
    rw [checked event owner due actor active accepted] at apart
    obtain ⟨value, member⟩ :=
      (outcomeDistribution profile read execution.application.config).support_nonempty
    exact Set.disjoint_left.mp apart member member
  · intro rejected event owner due actor active accepted
    rw [rejected event owner due actor active] at accepted
    contradiction

end Vegas.EventGraphRuntime
