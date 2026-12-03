module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.CanonicalKeyDistribution
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.EventGraph.PublicationDecision

@[expose] public section

/-! # Canonical key law across publication rounds

While every ready event is a publication, a ledger round changes the
configuration only by an accepted opening, which executes the `true` action, or
by native service: clock advances, idle expiries, and automatic completion of
defaulted owners. For a ready-independent reference that opens every active
publication, each of these preserves the canonical key law at every supported
successor, provided no active owner's ready publication has passed its
deadline.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

omit [DecidableEq Player] in
/-- A publication has an owner. -/
theorem actor_of_publication {event : graph.EventId}
    (publication : (graph.outputLayout event).IsPublication) :
    ∃ owner, graph.actor? event = some owner := by
  cases view : nodeView graph event with
  | bind owner payload outputEq codeEq =>
      rw [outputEq] at publication
      exact publication.elim
  | sample payload law outputEq codeEq =>
      rw [outputEq] at publication
      exact publication.elim
  | resolve owner payload binding checks outputEq codeEq =>
      exact ⟨owner, nodeView_resolve_actor outputEq codeEq⟩

omit [DecidableEq Player] in
/-- The opening action of a publication is the cast `true` action. -/
theorem openAction_eq_cast_true {event : graph.EventId} {payload : L.Ty}
    (outputEq : graph.outputLayout event = .publication payload)
    (publication : (graph.outputLayout event).IsPublication) :
    EventField.openAction _ publication = cast (congrArg EventField.Action outputEq.symm) true := by
  generalize graph.outputLayout event = field at outputEq publication ⊢
  subst outputEq
  rfl

/-- A profile opens every publication of an active owner as a point mass. -/
def OpensPublications (profile : graph.BehavioralProfile) : Prop :=
  ∀ (config : graph.Config) (event : graph.EventId) (who : Player)
    (actor : graph.actor? event = some who)
    (publication : (graph.outputLayout event).IsPublication)
    (active : who ∉ config.defaulted),
    profile who event actor (graph.playerObserve who config) active =
      PMF.pure (EventField.openAction _ publication)

/-- An accepted call at a publication-only configuration preserves the
canonical key law of a ready-independent opening profile. -/
theorem handle_canonicalDistribution_of_publications {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (timeouts : EventTimeouts graph) (state next : State graph)
    (message : Message Player (Payload graph))
    (publications : ∀ event, state.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (accepted : handle timeouts state message = some next) :
    canonicalDistribution profile next.config = canonicalDistribution profile state.config := by
  rcases message with ⟨id, packet⟩
  cases packet with
  | malformed raw => simp [handle] at accepted
  | commitment event candidate =>
      obtain ⟨_, ready, _, owner, payload, outputEq, _⟩ :=
        (handle_commitment_iff timeouts state next id event candidate).mp accepted
      have publication := publications event ready
      rw [outputEq] at publication
      exact publication.elim
  | opening event candidate raw =>
      obtain ⟨ready, action, stepped, _, _, owner, payload, binding, checks, outputEq, codeEq, _,
        actionEq⟩ := handle_opening_config_step timeouts state next id event candidate raw accepted
      have acting := nodeView_resolve_actor outputEq codeEq
      by_cases inactive : owner ∈ state.config.defaulted
      · exact State.canonicalDistribution_of_mem_step_defaulted independent _ _ event ready
          owner acting inactive action stepped
      · apply State.canonicalDistribution_of_mem_step_of_actionDistribution independent _ _ event
          ready owner acting action _ stepped
        rw [actionDistribution_of_actor profile state.config acting, dite_eq_right inactive,
          opens state.config event owner acting (publications event ready) inactive, actionEq,
          openAction_eq_cast_true outputEq]

end Vegas.EventGraphRuntime

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A publication step that keeps all owners active executes the unique opening
prescribed by an ordinary opening profile, even when the actor is arbitrary. -/
theorem canonicalDistribution_eq_of_clear_publication_step
    {profile : graph.BehavioralProfile} (independent : ReadyIndependent profile)
    (opens : EventGraphRuntime.OpensPublications profile)
    (before after : graph.Config) (event : graph.EventId) (ready : before.cut.Ready event)
    (publication : (graph.outputLayout event).IsPublication) (action : graph.Action event)
    (moved : after ∈ (before.step event ready action).support)
    (clear : after.defaulted = ∅) :
    canonicalDistribution profile after = canonicalDistribution profile before := by
  obtain ⟨owner, owned⟩ := EventGraphRuntime.actor_of_publication publication
  have active : owner ∉ before.defaulted := by
    intro inactive
    have persists := before.defaulted_step event ready action after moved inactive
    rw [clear] at persists
    simp at persists
  obtain ⟨opened, prescribed, defaults⟩ :=
    opensDecisively_of_opens owner (profile owner)
      (fun config selected actor kind live => opens config selected owner actor kind live)
      before event ready owned publication active
  have actionEq : action = opened := by
    by_contra different
    have inactive := defaults action different after moved
    rw [clear] at inactive
    simp at inactive
  apply EventGraphRuntime.State.canonicalDistribution_of_mem_step_of_actionDistribution independent
    before after event ready owner owned action _ moved
  rw [actionDistribution_of_actor profile before owned, dite_eq_right active, actionEq]
  exact prescribed

end Vegas.EventGraph
