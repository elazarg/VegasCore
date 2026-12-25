module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourcePrefixPublications
public import Vegas.Pending.ReactiveCompletion

@[expose] public section

/-! # Why an event of a player is complete

At every legal history of the runtime, under arbitrary responses and every scheduler, a completed
event of a player was completed by an accepted packet of that player, or the player owes a failure
at the decoded point (`Vegas.actorRecord_history`). A scheduler command completes the event either
way (`Vegas.actor_completion_cause`): it includes the player's packet, or it lets the event expire,
which stands for a failing action of the program.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- An expired owned completion has a failing source action. -/
theorem expiredAction_failing {event : setup.informationGraph.EventId}
    {action : setup.informationGraph.Action event} (expired : ExpiredAction event action) :
    Failing (decodeEventAction setup.program event action) := by
  cases expired with
  | binding owner payload outputEq =>
      exact decodeEventAction_failing_binding setup.program event.val event.isLt outputEq none rfl
  | publication payload outputEq =>
      exact decodeEventAction_failing_publication setup.program event.val event.isLt outputEq

/-- Suppressing an expired action contributes no successful binding or disclosure. -/
theorem expired_record_failing (config : setup.informationGraph.Config)
    {event : setup.informationGraph.EventId} {action : setup.informationGraph.Action event}
    (expired : ExpiredAction event action) :
    Failing ((config.actualDecision event action).bind
      (decodeEventAction setup.program event)) := by
  unfold EventGraph.Config.actualDecision EventGraph.EventCode.actualDecision
  cases (setup.informationGraph.nodes event).actor with
  | none => simp [Failing, OwnAction.disclosure]
  | some owner =>
      by_cases inactive : owner ∈ config.defaulted
      · simp [inactive, Failing, OwnAction.disclosure]
      · simpa only [ite_eq_right inactive, Option.bind_some] using expiredAction_failing expired

/-- **How an event with an actor completes.** When a scheduler command completes
an event with an actor, either an included packet of that actor naming the
event was accepted, or the decoded action of the completion is failing, as at an
expired binding or reveal. -/
theorem actor_completion_cause (execution next : (application setup timeouts leaks).Execution)
    (command : (application setup timeouts leaks).Command)
    (reached : next ∈ (execution.environmentStep (application setup timeouts leaks)
      command).support)
    (record : setup.informationGraph.Completion) (fresh : record ∉
      execution.application.config.history)
    (present : record ∈ next.application.config.history)
    {actor : Player} (acts : setup.informationGraph.actor? record.event = some actor) :
    (∃ message ∈ next.network.ledger, (message.id, true) ∈ next.receipts ∧
        message.payload.call.event? setup.informationGraph = some record.event ∧ message.sender =
          actor) ∨
      Failing (record.decision.bind (decodeEventAction setup.program record.event)) := by
  rcases reactive_new_completion_cases timeouts leaks execution next command reached record fresh
    present with accepted | expired | ownerless | automatic
  · obtain ⟨message, _, _, ledger, receipt, named, sender, _⟩ := accepted
    exact Or.inl ⟨message, ledger, receipt, named, Option.some.inj (sender.symm.trans acts)⟩
  · obtain ⟨_, _, _, _, action, value, expires, recorded⟩ := expired
    have decision := eq_of_heq (EventCompletion.mk.inj recorded).2.1
    rw [decision]
    exact Or.inr (expired_record_failing execution.application.config expires)
  · rw [acts] at ownerless
    cases ownerless
  · obtain ⟨_, _, _, _, silent, _⟩ := automatic
    right
    simp only [silent, Option.bind_none]
    simp [Failing, OwnAction.disclosure]

/-- **The actor record.** The configuration decodes at a prefix, and every
completed event with an actor was completed by an accepted packet of that actor
naming it, or that actor owes a failure at the decoded point. -/
def ActorRecord (profile : BehavioralProfile setup.program)
    (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∃ rank, Nonempty (SourceResidual setup profile rank execution.application.config) ∧
    ∀ event ∈ execution.application.config.cut.completed, ∀ actor,
      setup.informationGraph.actor? event = some actor →
        (∃ message ∈ execution.network.ledger, (message.id, true) ∈ execution.receipts ∧
          message.payload.call.event? setup.informationGraph = some event ∧ message.sender = actor)
            ∨
        DecodedHolds (ProtocolState.OwesFailure actor setup.program) rank
          execution.application.config

private theorem SourceResidual.debt_of_failing_record_path
    {profile : BehavioralProfile setup.program}
    {before after : setup.informationGraph.Config}
    (path : Relation.ReflTransGen EventGraph.Config.Step before after) :
    ∀ {rank}, SourceResidual setup profile rank before → ∀ record :
      setup.informationGraph.Completion,
      record ∉ before.history → record ∈ after.history → ∀ {actor},
      setup.informationGraph.actor? record.event = some actor →
      Failing (record.decision.bind (decodeEventAction setup.program record.event)) →
      ∃ nextRank, Nonempty (SourceResidual setup profile nextRank after) ∧
        DecodedHolds (ProtocolState.OwesFailure actor setup.program) nextRank after := by
  induction path using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro rank residual record fresh present actor owned failed
      exact (fresh present).elim
  | @head current middle moved rest ih =>
      intro rank residual record fresh present actor owned failed
      obtain ⟨event, ready, action, supported⟩ := moved
      by_cases primary : record ∈ middle.history
      · obtain ⟨value, _output, history⟩ :=
          current.step_completion event ready action middle supported
        rw [history] at primary
        have recorded := List.mem_singleton.mp ((List.mem_append.mp primary).resolve_left fresh)
        have eventEq : record.event = event := congrArg EventCompletion.event recorded
        subst event
        have failingStep : ∃ choice : setup.informationGraph.Action record.event,
            middle ∈ (current.step record.event ready choice).support ∧
              Failing (decodeEventAction setup.program record.event choice) := by
          by_cases inactive : actor ∈ current.defaulted
          · have expires : ∃ choice : setup.informationGraph.Action record.event,
                ExpiredAction record.event choice := by
              cases view : nodeView setup.informationGraph record.event with
              | bind owner payload outputEq codeEq =>
                  exact ⟨_, .binding owner payload outputEq⟩
              | resolve owner payload binding checks outputEq codeEq =>
                  exact ⟨_, .publication payload outputEq⟩
              | sample payload law outputEq codeEq =>
                  rw [nodeView_sample_actor outputEq codeEq] at owned
                  cases owned
            obtain ⟨choice, expired⟩ := expires
            refine ⟨choice, ?_, expiredAction_failing expired⟩
            rw [← current.step_eq_of_defaulted record.event ready actor owned inactive
              action choice]
            exact supported
          · rw [current.actualDecision_of_active record.event actor owned inactive] at recorded
            have decision := eq_of_heq (EventCompletion.mk.inj recorded).2.1
            exact ⟨action, supported, by
              simpa only [decision, Option.bind_some] using failed⟩
        obtain ⟨choice, supportedChoice, failing⟩ := failingStep
        obtain ⟨next, reachedPoint⟩ :=
          residual.step record.event ready choice middle supportedChoice
        have rankEq : record.event.val = rank := by
          have actual : current.cut.IsPrefix record.event.val :=
            ⟨record.event.isLt.le, fun query =>
              setup.informationGraph.sequentialize_mem_completed_iff_lt_of_ready _ ready⟩
          exact actual.unique residual.checkpoint.ordered
        have debt : DecodedHolds (ProtocolState.OwesFailure actor setup.program)
            (rank + 1) middle := by
          intro source decoded
          rw [next.decode] at decoded
          obtain rfl := Option.some.inj decoded
          have decodedBefore := residual.decode
          generalize residual.lift (ProtocolState.entry residual.program residual.source) =
            point at decodedBefore reachedPoint
          rw [← rankEq] at decodedBefore
          unfold sourceServicePrefix? serviceSourcePrefix? at decodedBefore
          have sourceActor : eventOwner? setup.program record.event = some actor :=
            (eventOwner?_eq_actor setup.program record.event).trans owned
          exact ProtocolState.owesFailure_of_decode_failing setup.program setup.namesNodup
            record.event.val _ _ _ _ _ _ _ point record.event.isLt actor _ _ decodedBefore
            sourceActor failing reachedPoint
        exact next.decodedHolds_path (owesFailure_stepClosed actor) debt rest
      · obtain ⟨next, _reachedPoint⟩ := residual.step event ready action middle supported
        exact ih next record primary present owned failed

/-- The actor record holds at every legal history of the supplied runtime, under
arbitrary responses and every scheduler. -/
theorem actorRecord_serviceInvariant (profile : BehavioralProfile setup.program)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    (application setup timeouts leaks).ServiceInvariant scheduler (ActorRecord (timeouts :=
      timeouts)
      profile) where
  respond execution who action valid := by
    have configEq := ((reactive_respond_application timeouts) leaks execution who action).1
    have ledgerEq := (application setup timeouts leaks).respond_ledger execution who action
    have receiptsEq := (application setup timeouts leaks).respond_receipts execution who action
    unfold ActorRecord at valid ⊢
    rw [configEq, ledgerEq, receiptsEq]
    exact valid
  environment execution next command valid _ reached := by
    let app := application setup timeouts leaks
    obtain ⟨rank, ⟨residual⟩, record⟩ := valid
    have path := ((reactiveApplication_graphSteps timeouts) leaks).environmentStep
      execution next command reached
    obtain ⟨nextRank, ⟨successor⟩⟩ := residual.path path
    have ledger : execution.network.ledger ⊆ next.network.ledger := by
      apply app.environmentStep_cases execution next command reached
        (predicate := fun _ next => execution.network.ledger ⊆ next.network.ledger)
      · exact List.Subset.refl _
      · intros; exact List.Subset.refl _
      · intro id
        change execution.network.ledger ⊆ (execution.includePending app id).network.ledger
        rw [app.includePending_network]
        cases found : execution.network.lookup id with
        | none =>
            simp only [MessageNetwork.includePending, found]
            exact List.Subset.refl _
        | some message =>
            simp only [MessageNetwork.includePending, found]
            exact List.subset_append_left _ _
      · intros; exact List.Subset.refl _
    have receipts := app.environmentStep_receipts_prefix execution next command reached
    refine ⟨nextRank, ⟨successor⟩, fun event completed actor acts => ?_⟩
    by_cases prior : event ∈ execution.application.config.cut.completed
    · rcases record event prior actor acts with accepted | owed
      · obtain ⟨message, present, receipt, named, sender⟩ := accepted
        exact Or.inl ⟨message, ledger present, receipts.subset receipt, named, sender⟩
      · obtain ⟨owedRank, ⟨owedResidual⟩, holds⟩ :=
          residual.decodedHolds_path (owesFailure_stepClosed actor) owed path
        have same := owedResidual.checkpoint.ordered.unique successor.checkpoint.ordered
        exact Or.inr (by simpa only [same] using holds)
    · obtain ⟨completion, present, eventEq⟩ :=
        List.mem_map.mp ((next.application.config.history_exact event).mpr completed)
      have fresh : completion ∉ execution.application.config.history := by
        intro old
        apply prior
        rw [← eventEq]
        exact (execution.application.config.history_exact completion.event).mp
          (List.mem_map_of_mem old)
      have owned : setup.informationGraph.actor? completion.event = some actor := eventEq ▸ acts
      rcases actor_completion_cause execution next command reached completion fresh present owned
        with accepted | failed
      · exact Or.inl (by simpa only [eventEq] using accepted)
      · obtain ⟨owedRank, ⟨owedResidual⟩, holds⟩ :=
          SourceResidual.debt_of_failing_record_path path residual completion fresh present
            owned failed
        have same := owedResidual.checkpoint.ordered.unique successor.checkpoint.ordered
        exact Or.inr (by simpa only [same] using holds)

/-- The actor record holds at every legal history of the supplied runtime from
its initial law. -/
theorem actorRecord_history (profile : BehavioralProfile setup.program) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler)
    {control : (application setup timeouts leaks).Control}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some control)) :
    ActorRecord (timeouts := timeouts) profile control.execution :=
  (actorRecord_serviceInvariant (timeouts := timeouts) profile scheduler).history
    (initialDistribution setup)
    horizon
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      let residual := SourceResidual.initial setup profile initial
      refine ⟨0, ⟨residual⟩, fun event completed => ?_⟩
      have below := (residual.checkpoint.ordered.2 event).mp completed
      exact absurd below (Nat.not_lt_zero _)) trace

end Vegas
