module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Outcome.Publication
public import Vegas.Ledger.Outcome.EffectiveOpening

@[expose] public section

/-! # Publication rounds when only accepted openings are timely

A client that opens a publication only when the opening would be accepted stays silent at a rejected
one, and the publication may expire. The expiry publishes a failure and disqualifies the owner,
exactly as the rejected opening of a reference that always opens. An observable that ignores the
decisions of disqualified players therefore keeps its law, and only accepted openings remain to be
checked.
-/

noncomputable section

namespace Vegas.Ledger

open EventGraph GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- An expiry at a rejected opening of an active owner preserves the outcome
law of an opening reference. -/
theorem outcomeDistribution_of_rejected_expiry {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : graph.OpensPublications profile)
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
    (active : owner ∉ config.disqualified) (action : graph.Action event)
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
    exact opens owner event owned publication (graph.playerObserve owner config) active
  rw [← outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
    (State.canonicalDistribution_of_mem_step_of_actionDistribution independent _ _ event ready
      owner owned opening
      prescribed openedMember)]
  unfold outcomeDistribution
  exact runPlan_map_of_failed_publication profile graph.canonicalScheduler read invariant _
    config event ready outputEq codeEq active action opening

/-- On erasure-invariant observables, the only possible obstructions to preserving
the outcome law are due publications that would actually succeed. The observable
may give failure and opening the same law. -/
theorem reactive_round_outcome_iff {Outcome : Type*} {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : graph.OpensPublications profile)
    (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (execution : (reactiveApplication deadlines leaks).Execution)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication) :
    (∀ builder next, next ∈ ((reactiveApplication deadlines leaks).round builder players
      execution).support → outcomeDistribution profile read next.application.config =
        outcomeDistribution profile read execution.application.config) ↔
    ∀ event owner (due : execution.application.Due deadlines event),
      graph.actor? event = some owner → owner ∉ execution.application.config.disqualified →
      openingAccepted event execution.application.config.store = true →
        outcomeDistribution profile read (execution.application.completeFailure event
          due.ready).config = outcomeDistribution profile read execution.application.config := by
  rw [reactive_round_publication_iff independent opens deadlines leaks players execution
    publications (fun config => outcomeDistribution profile read config =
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
    exact outcomeDistribution_of_rejected_expiry independent opens read keyed invariant _ _
      event due.ready node accepted active _
        (execution.application.completeFailure_step event due.ready actor)

end Vegas.Ledger
