module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.FailureEvidence
public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Vegas.Ledger.Contract.EventOwnership
public import Vegas.Ledger.Contract.CommandFrame
public import Interaction.Packet.Identity

@[expose] public section

/-! # Factual origins of ledger completion records

An environment command first includes a packet or executes its ledger operation,
then drains ready events of disqualified owners. Newly recorded completions retain
that distinction, including their actual decisions and disqualification metadata.
-/

noncomputable section

namespace Vegas

open Interaction Ledger GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

/-- Completing a ready event changes the configuration. -/
theorem config_ne_of_step {config next : graph.Config} {event : graph.EventId}
    {ready : config.cut.Ready event} {action : graph.Action event}
    (member : next ∈ (config.step event ready action).support) : next ≠ config := by
  intro same
  have completed : event ∈ next.cut.completed := by
    rw [config.step_cut event ready action next member]
    exact (EventOrder.Cut.mem_complete _ _ _ _).mpr (Or.inl rfl)
  rw [same] at completed
  exact ready.1 completed

private theorem completion_eq_of_new_step {config next : graph.Config}
    {event : graph.EventId} {ready : config.cut.Ready event} {action : graph.Action event}
    (member : next ∈ (config.step event ready action).support) (record : graph.Completion)
    (fresh : record ∉ config.history) (present : record ∈ next.history) :
    ∃ value, record = EventGraph.completion graph event
      (config.actualDecision event action) value := by
  obtain ⟨value, _output, history⟩ := config.step_completion event ready action next member
  rw [history] at present
  exact ⟨value, List.mem_singleton.mp ((List.mem_append.mp present).resolve_left fresh)⟩

namespace Ledger

/-- The typed requested failure action used by ledger expiry. -/
inductive ExpiredAction (event : graph.EventId) : graph.Action event → Prop
  | binding (owner : Player) (payload : L.Ty)
      (outputEq : graph.outputLayout event = .binding owner payload) :
      ExpiredAction event (cast (congrArg EventGraph.EventField.Action outputEq.symm)
        (none : Option (PublicationResult (L.Val payload))))
  | publication (payload : L.Ty) (outputEq : graph.outputLayout event = .publication payload) :
      ExpiredAction event (cast (congrArg EventGraph.EventField.Action outputEq.symm) false)

/-- Automatic completion appends chronology without an actual decision or a new disqualification. -/
theorem State.completeAutomatic_history (state : State graph) (event : graph.EventId)
    (eligible : state.AutomaticReady event) :
    (state.completeAutomatic event eligible).config.history =
      state.config.history ++ [⟨event, none, none⟩] := by
  obtain ⟨owner, acting, inactive⟩ := eligible.owned
  obtain ⟨action, supported⟩ := state.completeAutomatic_step event eligible
  obtain ⟨value, _output, history⟩ := state.config.step_completion event eligible.1 action
    (state.completeAutomatic event eligible).config supported
  rw [state.config.actualDecision_of_disqualified event owner acting inactive action] at history
  exact history

/-- Every new record in the actual automatic drain has no decision and no new
disqualification, and belongs to an owner disqualified before that drain began. -/
theorem State.drain_new_completion (state : State graph) (record : graph.Completion)
    (fresh : record ∉ state.config.history) (present : record ∈ state.drain.config.history) :
    record.decision = none ∧ record.newlyDisqualified = none ∧
      ∃ owner, graph.actor? record.event = some owner ∧ owner ∈ state.config.disqualified := by
  have origin : ∀ {before after : State graph},
      Relation.ReflTransGen State.AutomaticStep before after →
      record ∉ before.config.history → record ∈ after.config.history →
      record.decision = none ∧ record.newlyDisqualified = none ∧
        ∃ owner, graph.actor? record.event = some owner ∧ owner ∈ before.config.disqualified := by
    intro before after path
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun absent inside => (absent inside).elim
    | @head before middle moved _ ih =>
        obtain ⟨event, eligible, rfl⟩ := moved
        intro absent inside
        by_cases recorded : record ∈ (before.completeAutomatic event eligible).config.history
        · rw [before.completeAutomatic_history event eligible] at recorded
          have same := List.mem_singleton.mp
            ((List.mem_append.mp recorded).resolve_left absent)
          subst record
          exact ⟨rfl, rfl, eligible.owned⟩
        · obtain ⟨silent, unchanged, owner, acting, inactive⟩ := ih recorded inside
          exact ⟨silent, unchanged, owner, acting, by
            simpa only [before.completeAutomatic_disqualified event eligible] using inactive⟩
  exact origin state.drain_trace fresh present

/-- A record newly appended by a ledger environment command comes from a due expiry
or from chance. -/
theorem ledger_new_completion_cases (deadlines : EventDeadlines graph)
    (state onLedger : State graph) (command : EnvironmentCommand graph)
    (supported : onLedger ∈ (environmentStep deadlines state command).support)
    (record : graph.Completion) (fresh : record ∉ state.config.history)
    (present : record ∈ onLedger.config.history) :
    (command = .expire record.event ∧
      ∃ entered, state.readySince record.event = some entered ∧
        deadlines.duration record.event ≤ state.clock - entered ∧
        ∃ (action : graph.Action record.event) (value : (graph.outputLayout record.event).Value),
          ExpiredAction record.event action ∧ record = EventGraph.completion graph
            record.event (state.config.actualDecision record.event action) value) ∨
      graph.actor? record.event = none := by
  rcases completionStep_environmentStep deadlines state onLedger command supported with
    ⟨same, _⟩ | ⟨event, ready, action, member, _⟩
  · exact (fresh (by simpa only [same] using present)).elim
  obtain ⟨value, recorded⟩ := completion_eq_of_new_step member record fresh present
  have same : record.event = event := congrArg EventCompletion.event recorded
  subst event
  cases acting : graph.actor? record.event with
  | none => exact Or.inr rfl
  | some owner =>
      have expired : command = .expire record.event := by
        by_contra other
        have kept := environmentStep_owned_completed_iff deadlines state onLedger command
          record.event owner acting other supported
        have completed : record.event ∈ onLedger.config.cut.completed :=
          (onLedger.config.history_exact record.event).mp (List.mem_map.mpr ⟨record, present, rfl⟩)
        exact ready.1 (kept.mp completed)
      subst command
      have stutter : onLedger.config = state.config → False := config_ne_of_step member
      have timed : ∃ entered, state.readySince record.event = some entered ∧
          deadlines.duration record.event ≤ state.clock - entered := by
        cases activated : state.readySince record.event with
        | none =>
            rw [environmentStep_expire_of_readySince_none deadlines state record.event ready
              activated, PMF.mem_support_pure_iff] at supported
            exact (stutter (congrArg State.config supported)).elim
        | some entered =>
            by_cases due : deadlines.duration record.event ≤ state.clock - entered
            · exact ⟨entered, rfl, due⟩
            · rw [environmentStep_expire_of_not_due deadlines state record.event ready entered
                activated due, PMF.mem_support_pure_iff] at supported
              exact (stutter (congrArg State.config supported)).elim
      obtain ⟨entered, activated, due⟩ := timed
      left
      refine ⟨rfl, entered, activated, due, ?_⟩
      cases view : nodeView graph record.event with
      | sample payload law outputEq codeEq =>
          rw [nodeView_sample_actor outputEq codeEq] at acting
          cases acting
      | bind bindingOwner payload outputEq codeEq =>
          rw [environmentStep_expire_bind_eq deadlines state record.event ready entered activated
            due bindingOwner payload outputEq codeEq view, PMF.mem_support_pure_iff] at supported
          rw [supported] at present
          refine ⟨_, cast (congrArg EventGraph.EventField.Value outputEq.symm)
            (PublicationResult.failure : PublicationResult (L.Val payload)),
            .binding bindingOwner payload outputEq, ?_⟩
          exact List.mem_singleton.mp ((List.mem_append.mp present).resolve_left fresh)
      | resolve bindingOwner payload binding checks outputEq codeEq =>
          rw [environmentStep_expire_resolve_eq deadlines state record.event ready entered activated
            due bindingOwner payload binding checks outputEq codeEq view,
            PMF.mem_support_pure_iff] at supported
          rw [supported] at present
          refine ⟨_, cast (congrArg EventGraph.EventField.Value outputEq.symm)
            (PublicationResult.failure : PublicationResult (L.Val payload)),
            .publication payload outputEq, ?_⟩
          exact List.mem_singleton.mp ((List.mem_append.mp present).resolve_left fresh)

/-- Every newly appended ledger record comes from the actual accepted packet,
due expiry, chance event, or automatic completion after the actual primitive result.
Automatic records retain their inherited disqualified actor and both silent metadata fields. -/
theorem reactive_new_completion_cases (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (reached : next ∈
      (execution.environmentStep (reactiveApplication deadlines leaks) command).support)
    (record : graph.Completion) (fresh : record ∉ execution.application.config.history)
    (present : record ∈ next.application.config.history) :
    (∃ message ∈ execution.network.pending, ∃ onLedger,
      message ∈ next.network.ledger ∧ (message.id, true) ∈ next.receipts ∧
      message.payload.packet.event? graph = some record.event ∧
      graph.actor? record.event = some message.sender ∧
      handle deadlines execution.application ⟨message.id, message.payload.packet⟩ = some onLedger ∧
      onLedger.drain = next.application ∧ record ∈ onLedger.config.history) ∨
    (command = .application (.expire record.event) ∧
      ∃ entered, execution.application.readySince record.event = some entered ∧
        deadlines.duration record.event ≤ execution.application.clock - entered ∧
        ∃ (action : graph.Action record.event) (value : (graph.outputLayout record.event).Value),
          ExpiredAction record.event action ∧ record = EventGraph.completion graph
            record.event (execution.application.config.actualDecision record.event action) value) ∨
    graph.actor? record.event = none ∨
    (∃ onLedger, onLedger.drain = next.application ∧ record ∉ onLedger.config.history ∧
      ((∃ message ∈ execution.network.pending, command = .include message.id ∧
          handle deadlines execution.application ⟨message.id, message.payload.packet⟩ = some
            onLedger) ∨
        ∃ operation, command = .application operation ∧
          onLedger ∈ (environmentStep deadlines execution.application operation).support) ∧
      record.decision = none ∧ record.newlyDisqualified = none ∧
        ∃ owner, graph.actor? record.event = some owner ∧ owner ∈ onLedger.config.disqualified) :=
          by
  cases command with
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨_, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact (fresh present).elim
  | wait =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      cases (PMF.mem_support_pure_iff _ _).mp supported
      exact (fresh present).elim
  | «include» id =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      cases (PMF.mem_support_pure_iff _ _).mp supported
      cases found : execution.network.lookup id with
      | none =>
          have unchanged : (execution.includePending (reactiveApplication deadlines leaks)
              id).application = execution.application := by
            simp only [ReactiveApplication.Execution.includePending,
              MessageNetwork.includePending, found]
          exact (fresh (by simpa only [unchanged] using present)).elim
      | some message =>
          have identified : message.id = id := by
            have same := (List.find?_eq_some_iff_append.mp found).1
            simpa only [decide_eq_true_eq] using same
          have pending := List.mem_of_find?_eq_some found
          cases accepted : (reactiveApplication deadlines leaks).handle execution.application
              message with
          | none =>
              have unchanged : (execution.includePending (reactiveApplication deadlines leaks)
                  id).application = execution.application := by
                simp only [ReactiveApplication.Execution.includePending,
                  MessageNetwork.includePending, found, accepted, Option.getD_none]
              exact (fresh (by simpa only [unchanged] using present)).elim
          | some after =>
              have applicationEq : (execution.includePending (reactiveApplication deadlines leaks)
                  id).application = after := by
                simp only [ReactiveApplication.Execution.includePending,
                  MessageNetwork.includePending, found, accepted, Option.getD_some]
              obtain ⟨onLedger, handled, drained⟩ := reactiveHandle_packet accepted
              have recordAfter : record ∈ onLedger.drain.config.history := by
                simpa only [applicationEq, ← drained] using present
              by_cases primary : record ∈ onLedger.config.history
              · obtain ⟨event, named, ready, action, moved⟩ :=
                  handle_config_mem_step deadlines execution.application onLedger _ handled
                obtain ⟨value, same⟩ := completion_eq_of_new_step moved record fresh primary
                have namedRecord : record.event = event := congrArg EventCompletion.event same
                obtain ⟨other, otherNamed, actor⟩ :=
                  handle_event_actor deadlines execution.application onLedger _ handled
                have sameEvent : other = event := Option.some.inj (otherNamed.symm.trans named)
                subst other
                change graph.actor? event = some message.sender at actor
                left
                refine ⟨message, pending, onLedger, ?_, ?_, ?_, ?_, handled, ?_, primary⟩
                · have network := (reactiveApplication deadlines leaks).includePending_network
                    execution id
                  rw [network]
                  simp only [MessageNetwork.includePending, found]
                  exact List.mem_append_right _ (List.mem_singleton_self _)
                · rw [show (execution.includePending (reactiveApplication deadlines leaks)
                      id).receipts = execution.receipts ++ [(id, true)] by
                    simp only [ReactiveApplication.Execution.includePending,
                      MessageNetwork.includePending, found, accepted, Option.isSome_some],
                    identified]
                  exact List.mem_append_right _ (List.mem_singleton_self _)
                · simpa only [namedRecord] using named
                · simpa only [namedRecord] using actor
                · exact drained.trans applicationEq.symm
              · right; right; right
                refine ⟨onLedger, drained.trans applicationEq.symm, primary, ?_,
                  onLedger.drain_new_completion record primary recordAfter⟩
                exact Or.inl ⟨message, pending, by rw [identified], handled⟩
  | application operation =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      change state ∈ ((Ledger.environmentStep deadlines execution.application
        operation).map State.drain).support at changed
      obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ changed
      by_cases primary : record ∈ onLedger.config.history
      · rcases ledger_new_completion_cases deadlines execution.application onLedger operation
          moved record fresh primary with expired | ownerless
        · obtain ⟨same, timed⟩ := expired
          subst operation
          exact Or.inr (Or.inl ⟨rfl, timed⟩)
        · exact Or.inr (Or.inr (Or.inl ownerless))
      · right; right; right
        exact ⟨onLedger, rfl, primary, Or.inr ⟨operation, rfl, moved⟩,
          onLedger.drain_new_completion record primary present⟩

end Ledger
end Vegas

namespace Vegas.Ledger.DisqualificationEvidence

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

private theorem failed_primary (before onLedger : State graph)
    (evidence : DisqualificationEvidence 0 ∅ before)
    (ledgerEvidence : DisqualificationEvidence 0 ∅ onLedger)
    (event : graph.EventId) (ready : before.config.cut.Ready event)
    (action : graph.Action event)
    (supported : onLedger.config ∈ (before.config.step event ready action).support)
    (footprint : CompletionStep before onLedger)
    (owner : Player) (active : owner ∉ before.config.disqualified)
    (introduced : owner ∈ onLedger.config.disqualified) : onLedger.PublicFailure event := by
  obtain ⟨query, owned, failed⟩ := (ledgerEvidence.disqualified_zero owner).mp introduced
  rcases footprint with ⟨same, _accepted, _activated⟩ |
      ⟨named, namedReady, chosen, moved, _activated, acceptedOnly⟩
  · exact (config_ne_of_step supported same).elim
  · have namedCompleted : named ∈ onLedger.config.cut.completed := by
      rw [before.config.step_cut named namedReady chosen _ moved]
      exact Finset.mem_insert_self _ _
    have same := State.completed_event_eq_of_step supported namedReady.1 namedCompleted
    subst named
    by_cases same : query = event
    · simpa only [same] using failed
    · have failedBefore := (State.PublicFailure.of_step_of_ne supported
        (fun field changed => (acceptedOnly field changed).2) same).mp failed
      exact (active ((evidence.disqualified_zero owner).mpr ⟨query, owned, failedBefore⟩)).elim

/-- A newly disqualified owner is attributed to the primary owned event of the
actual command. Automatic completions introduce no new disqualification. -/
theorem newlyDisqualified_origin (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support)
    (owner : Player) (active : owner ∉ execution.application.config.disqualified)
    (introduced : owner ∈ next.application.config.disqualified)
    (evidence : DisqualificationEvidence 0 ∅ execution.application) :
    ∃ event, graph.actor? event = some owner ∧ execution.application.config.cut.Ready event ∧
      next.application.PublicFailure event ∧
      ((∃ message ∈ execution.network.pending, command = .include message.id ∧
        message.sender = owner ∧ message.payload.packet.event? graph = some event) ∨
      (command = .application (.expire event) ∧
        ∃ entered, execution.application.readySince event = some entered ∧
          deadlines.duration event ≤ execution.application.clock - entered)) := by
  cases command with
  | wait =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
        PMF.mem_support_pure_iff] at reached
      subst next
      exact (active introduced).elim
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact (active introduced).elim
  | «include» id =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
        PMF.mem_support_pure_iff] at reached
      subst next
      cases found : execution.network.lookup id with
      | none =>
          simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
            found] at introduced
          exact (active introduced).elim
      | some message =>
          cases accepted : (reactiveApplication deadlines leaks).handle execution.application
              message with
          | none =>
              simp only [ReactiveApplication.Execution.includePending,
                MessageNetwork.includePending, found, accepted, Option.getD_none] at introduced
              exact (active introduced).elim
          | some state =>
              have stateMember : owner ∈ state.config.disqualified := by
                simpa only [ReactiveApplication.Execution.includePending,
                  MessageNetwork.includePending, found, accepted, Option.getD_some] using introduced
              obtain ⟨onLedger, handled, drained⟩ := reactiveHandle_packet accepted
              have ledgerMember : owner ∈ onLedger.config.disqualified := by
                rw [← onLedger.drain_disqualified, drained]
                exact stateMember
              obtain ⟨event, named, ready, action, moved⟩ :=
                handle_config_mem_step deadlines execution.application onLedger _ handled
              have owned := EventGraph.Config.step_newlyDisqualified_actor
                execution.application.config onLedger.config event ready action moved owner active
                ledgerMember
              have authored := handle_sender_actor deadlines execution.application onLedger _
                handled event named
              have failed := failed_primary execution.application onLedger evidence
                (evidence.handle deadlines _ onLedger handled) event ready action moved
                (completionStep_handle deadlines _ _ _ handled) owner active ledgerMember
              have finalFailed : State.PublicFailure
                  (execution.includePending (reactiveApplication deadlines leaks) id).application
                  event := by
                simp only [ReactiveApplication.Execution.includePending,
                  MessageNetwork.includePending, found, accepted, Option.getD_some]
                rw [← drained]
                exact failed.of_completionPath onLedger.drain_completionPath
              refine ⟨event, owned, ready, finalFailed,
                Or.inl ⟨message, List.mem_of_find?_eq_some found, ?_,
                  Option.some.inj (authored.symm.trans owned), named⟩⟩
              have identified : message.id = id := by simpa using List.find?_some found
              rw [identified]
  | application operation =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      change state ∈ ((Ledger.environmentStep deadlines execution.application
        operation).map State.drain).support at changed
      obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ changed
      have ledgerMember : owner ∈ onLedger.config.disqualified := by
        rw [← onLedger.drain_disqualified]
        exact introduced
      rcases completionStep_environmentStep deadlines execution.application onLedger operation moved
        with ⟨same, _, _⟩ | ⟨event, ready, action, sampled, _, _⟩
      · rw [same] at ledgerMember
        exact (active ledgerMember).elim
      · have owned := EventGraph.Config.step_newlyDisqualified_actor
          execution.application.config onLedger.config event ready action sampled owner active
          ledgerMember
        have expired : operation = .expire event := by
          by_contra different
          apply ready.1
          apply (environmentStep_owned_completed_iff deadlines execution.application onLedger
            operation event owner owned different moved).mp
          rw [execution.application.config.step_cut event ready action onLedger.config sampled]
          exact Finset.mem_insert_self _ _
        subst operation
        have timed : ∃ entered, execution.application.readySince event = some entered ∧
            deadlines.duration event ≤ execution.application.clock - entered := by
          cases activated : execution.application.readySince event with
          | none =>
              rw [environmentStep_expire_of_readySince_none deadlines execution.application event
                ready activated, PMF.mem_support_pure_iff] at moved
              exact (config_ne_of_step sampled (congrArg State.config moved)).elim
          | some entered =>
              by_cases due : deadlines.duration event ≤ execution.application.clock - entered
              · exact ⟨entered, rfl, due⟩
              · rw [environmentStep_expire_of_not_due deadlines execution.application event ready
                  entered activated due, PMF.mem_support_pure_iff] at moved
                exact (config_ne_of_step sampled (congrArg State.config moved)).elim
        have failed := failed_primary execution.application onLedger evidence
          (evidence.environmentStep deadlines (.expire event) onLedger moved) event ready action
          sampled (completionStep_environmentStep deadlines _ _ (.expire event) moved)
          owner active ledgerMember
        exact ⟨event, owned, ready, failed.of_completionPath onLedger.drain_completionPath,
          Or.inr ⟨rfl, timed⟩⟩

end Vegas.Ledger.DisqualificationEvidence
