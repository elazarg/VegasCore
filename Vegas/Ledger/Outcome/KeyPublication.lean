module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Outcome.KeyDistribution
public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.EventGraph.PublicationDecision
public import Vegas.EventGraph.PrefixRestriction

@[expose] public section

/-! # Canonical outcome law across publication rounds

While every ready event is a publication, a ledger round changes the configuration only by an
accepted opening or by the service: clock advances, expiries, and automatic completion of the
events of disqualified players. For a ready-independent reference that opens every active
publication, all schedulers preserve the canonical law exactly when each due failure of an active
player does.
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
    (active : who ∉ config.disqualified),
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
      by_cases inactive : owner ∈ state.config.disqualified
      · exact State.canonicalDistribution_of_mem_step_disqualified independent _ _ event ready
          owner acting inactive action stepped
      · apply State.canonicalDistribution_of_mem_step_of_actionDistribution independent _ _ event
          ready owner acting action _ stepped
        rw [actionDistribution_of_actor profile state.config acting, dite_eq_right inactive,
          opens state.config event owner acting (publications event ready) inactive, actionEq,
          openAction_eq_cast_true outputEq]

/-- **Exact publication criterion.** For any property admitting the reference key law
and invariant under automatic service, all schedulers preserve it exactly when each
due active failure satisfies it. Every local obstruction has a deterministic command. -/
theorem reactive_round_publication_iff {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : OpensPublications profile)
    (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (players : Player → (reactiveApplication timeouts leaks).Policy)
    (execution : (reactiveApplication timeouts leaks).Execution)
    (publications : ∀ event, execution.application.config.cut.Ready event →
      (graph.outputLayout event).IsPublication)
    (P : graph.Config → Prop)
    (same : ∀ config, canonicalDistribution profile config =
      canonicalDistribution profile execution.application.config → P config)
    (drain : ∀ state : State graph, P state.drain.config ↔ P state.config) :
    (∀ scheduler next, next ∈ ((reactiveApplication timeouts leaks).round scheduler players
      execution).support → P next.application.config) ↔
    ∀ event owner (due : execution.application.Due timeouts event),
      graph.actor? event = some owner → owner ∉ execution.application.config.disqualified →
        P (execution.application.completeFailure event due.ready).config := by
  have owned event (ready : execution.application.config.cut.Ready event) :=
    actor_of_publication (publications event ready)
  rw [reactive_round_owned_iff timeouts leaks players execution owned P (same _ rfl) drain
    (fun native message handled => same _ (handle_canonicalDistribution_of_publications
      independent opens timeouts _ native message publications handled))]
  refine ⟨fun checked event _ due _ _ => checked event due, ?_⟩
  intro expiry event due
  obtain ⟨owner, actor⟩ := owned event due.ready
  by_cases inactive : owner ∈ execution.application.config.disqualified
  · exact same _ (State.canonicalDistribution_of_mem_step_disqualified independent _ _ event
      due.ready owner actor inactive _
        (execution.application.completeFailure_step event due.ready actor))
  · exact expiry event owner due actor inactive

end Vegas.EventGraphRuntime
