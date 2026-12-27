module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.PacketSettlement
public import Vegas.Ledger.Outcome.DrainContinuation
public import Vegas.Ledger.Execution.SignedCommitments
public import Interaction.Trace.RawRoundTrace
public import Interaction.Trace.Stopping

@[expose] public section

/-! # Graph continuation after acceptance of a protected packet -/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  {inputs : PMF graph.Inputs}

private theorem recorded_fresh_packet
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    {horizon : Nat} {builder : (reactiveApplication deadlines leaks).Builder}
    {control : (reactiveApplication deadlines leaks).Control}
    (trace : ((reactiveApplication deadlines leaks).protocol (inputs.map State.initial)
      horizon builder).Trace (some control))
    (owner : Player) (event : graph.EventId) (bound :
      graph.EventId → Nat)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (recorded : entry ∈ control.execution.logs owner)
    (call : FreshPacket deadlines leaks owner event bound entry message) :
    (submittedEvent? deadlines) leaks entry.action = some event := by
  have signed := signedCommitments_history deadlines leaks (inputs.map State.initial)
    (fun state supported => by
      obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact ⟨_, rfl⟩) horizon builder trace
  obtain ⟨_sender, material, transmitted, packet⟩ :=
    signed.emissions owner entry recorded message call.emitted
  simp only [Ledger.submittedEvent?, transmitted]
  rw [← packet]
  exact call.addressed

private theorem respond_sole_packet
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (owner : Player) (event : graph.EventId)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry) (id : MessageId Player)
    (submitted : (submittedEvent? deadlines) leaks entry.action = some event)
    (noRepeat : ∀ past view response,
      response ∈ (players owner past view).support →
      eventRecorded deadlines leaks past event = true →
      (submittedEvent? deadlines) leaks response ≠ some event)
    (execution : (reactiveApplication deadlines leaks).Execution) (actor : Player)
    (response : (reactiveApplication deadlines leaks).Action)
    (member : response ∈ (players actor (execution.logs actor)
      (execution.observe (reactiveApplication deadlines leaks) actor)).support)
    (recorded : entry ∈ execution.logs owner)
    (sole : ∀ other ∈ execution.logs owner, ¬ EmitsOtherFor deadlines leaks other event id) :
    ∀ other ∈
      (execution.respond (reactiveApplication deadlines leaks) actor response).logs owner,
      ¬ EmitsOtherFor deadlines leaks other event id := by
  let app := reactiveApplication deadlines leaks
  by_cases same : actor = owner
  · subst actor
    intro other present emits
    rw [respond_recall deadlines leaks] at present
    simp only [↓reduceIte] at present
    rcases List.mem_append.mp present with old | new
    · exact sole other old emits
    · obtain rfl := List.mem_singleton.mp new
      have forbidden := noRepeat _ _ response member
        ((eventRecorded_iff deadlines leaks _ event).mpr ⟨entry, recorded, submitted⟩)
      obtain ⟨message, emitted, _sender, named, _different⟩ := emits
      rcases response with ⟨transmission⟩
      cases transmission with
      | none => cases emitted
      | some material =>
          cases Option.some.inj emitted
          exact forbidden named
  · rw [app.respond_recall_other execution actor owner (Ne.symm same) response]
    exact sole

private theorem settled_of_recorded
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (owner : Player) (event : graph.EventId) (bound :
      graph.EventId → Nat)
    (execution : (reactiveApplication deadlines leaks).Execution)
    (valid : SettlesFreshPackets deadlines leaks owner event bound execution)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (recorded : entry ∈ execution.logs owner)
    (call : FreshPacket deadlines leaks owner event bound entry message)
    (sole : ∀ other ∈ execution.logs owner,
      ¬ EmitsOtherFor deadlines leaks other event message.id) :
    Settled deadlines leaks event message.id execution := by
  obtain ⟨earlier, later, split⟩ := List.mem_iff_append.mp recorded
  apply valid earlier entry later message split call
  intro other member
  apply sole other
  rw [split]
  rcases List.mem_append.mp member with before | after
  · exact List.mem_append_left _ before
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)

private theorem round_accepted_result
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    {Result : Type*} (continuation : graph.Config → PMF Result)
    (drained : ∀ state : Ledger.State graph,
      continuation state.drain.config = continuation state.config)
    {horizon remaining : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (bound : graph.EventId → Nat)
    (inclusion : InclusionBound deadlines leaks
      (inputs.map State.initial) horizon builder bound)
    (event : graph.EventId) (solitary :
      graph.Solitary event) (owner : Player)
    (owned : graph.actor? event = some owner)
    (sent : graph.Config) (ready : sent.cut.Ready event)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (call : FreshPacket deadlines leaks owner event bound entry message)
    (submitted : (submittedEvent? deadlines) leaks entry.action = some event)
    (noRepeat : ∀ past view response,
      response ∈ (players owner past view).support →
      eventRecorded deadlines leaks past event = true →
      (submittedEvent? deadlines) leaks response ≠ some event)
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (trace : ((reactiveApplication deadlines leaks).protocol (inputs.map State.initial) horizon
      builder).Trace (some ⟨remaining + 1, none, execution⟩))
    (sameConfig : execution.application.config = sent)
    (recorded : entry ∈ execution.logs owner)
    (sole : ∀ other ∈ execution.logs owner,
      ¬ EmitsOtherFor deadlines leaks other event message.id)
    (witness : AcceptanceWitness event message sent action output execution.application)
    (reached : next ∈
      ((reactiveApplication deadlines leaks).round builder players execution).support) :
    (next.application.config = sent ∧ entry ∈ next.logs owner ∧
      (∀ other ∈ next.logs owner, ¬ EmitsOtherFor deadlines leaks other event message.id) ∧
      AcceptanceWitness event message sent action output next.application) ∨
    (event ∈ next.application.config.cut.completed ∧
      continuation next.application.config =
        (sent.step event ready action).bind fun after =>
          continuation after) := by
  let app := reactiveApplication deadlines leaks
  have facts := legalFacts deadlines leaks inputs horizon builder _ trace
  have readyBefore : execution.application.config.cut.Ready event := sameConfig ▸ ready
  have settledBefore := settled_of_recorded deadlines leaks owner event bound execution
    (settlesFreshPackets_history deadlines leaks
      inclusion owner event solitary.ownerSolitary owned trace) entry message
    recorded call sole
  have fresh : (message.id, true) ∉ execution.receipts := fun receipt =>
    readyBefore.1 (settledBefore.2.2 receipt)
  have input : message ∈ execution.network.inputs := by
    have recalled : message ∈ app.outputs (execution.logs owner) :=
      List.mem_filterMap.mpr ⟨entry, recorded, call.emitted⟩
    rw [← facts.inputs owner] at recalled
    exact (List.mem_filter.mp recalled).1
  obtain ⟨command, selected, dispatched⟩ :=
    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
  obtain ⟨middle, moved, resumed⟩ :=
    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ dispatched)
  obtain ⟨middleTrace⟩ := app.raw_trace_environment (inputs.map State.initial) horizon
    builder remaining execution middle command trace selected moved
  have recallEq := app.environmentStep_recall execution middle command moved
  have recordedMiddle : entry ∈ middle.logs owner := by rw [recallEq]; exact recorded
  have soleMiddle : ∀ other ∈ middle.logs owner,
      ¬ EmitsOtherFor deadlines leaks other event message.id := by rw [recallEq]; exact sole
  have witnessMiddle := witness.keep
    ((keepsFixedCandidates_step deadlines leaks).environmentStep execution middle command moved)
  by_cases completed : event ∈ middle.application.config.cut.completed
  · have receipt := (settled_of_recorded deadlines leaks owner event bound middle
      (settlesFreshPackets_history deadlines leaks
        inclusion owner event solitary.ownerSolitary owned middleTrace) entry message
      recordedMiddle call soleMiddle).1 completed
    obtain ⟨state, handled, stateEq⟩ := app.environmentStep_newly_accepted execution middle
      command facts.unique moved input fresh receipt
    rw [← stateEq] at handled
    have noActor : command.actor? app = none := by
      cases command with
      | wait | «include» | application => rfl
      | activate who =>
          obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ moved
          obtain ⟨seen, _, rfl⟩ := PMF.support_map .. ▸ supported
          exact (readyBefore.1 completed).elim
    change next ∈ (app.resume players (command.actor? app) middle).support at resumed
    rw [noActor] at resumed
    cases (PMF.mem_support_pure_iff _ _).mp resumed
    refine Or.inr ⟨completed, ?_⟩
    obtain ⟨actualReady, _decision, continuation⟩ :=
      witness.reactive_continuation deadlines leaks continuation drained sameConfig handled
    have active : owner ∉ sent.disqualified := by
      rw [← sameConfig]
      exact execution.application.active_of_ready_owned facts.quiescent readyBefore owned
    have supported := witness.complete_mem_step sameConfig ready owner owned active
    obtain ⟨target, law⟩ := sent.step_eq_pure_of_actor event ready action owner owned
    rw [law, PMF.mem_support_pure_iff] at supported
    rw [law, PMF.pure_bind, ← supported]
    exact continuation
  · have sameMiddle : middle.application.config = sent :=
      (EventGraph.Config.Step.path_eq_of_ready_of_not_completed event
        (fun _ otherReady => solitary _ otherReady readyBefore)
        completed ((reactiveApplication_graphSteps deadlines leaks).environmentStep
          execution middle command moved)).trans sameConfig
    change next ∈ (app.resume players (command.actor? app) middle).support at resumed
    cases actor : command.actor? app with
    | none =>
        rw [actor] at resumed
        cases (PMF.mem_support_pure_iff _ _).mp resumed
        exact Or.inl ⟨sameMiddle, recordedMiddle, soleMiddle, witnessMiddle⟩
    | some who =>
        rw [actor] at resumed
        obtain ⟨response, member, rfl⟩ := PMF.support_map .. ▸ resumed
        refine Or.inl
          ⟨((reactive_respond_application deadlines leaks middle who response).1).trans
            sameMiddle, app.respond_recall_mono middle who owner response recordedMiddle, ?_, ?_⟩
        · exact respond_sole_packet deadlines leaks players owner event entry message.id submitted
            noRepeat middle who response member recordedMiddle soleMiddle
        · exact witnessMiddle.keep
            ((keepsFixedCandidates_step deadlines leaks).respond middle who response)

private theorem runUntil_accepted_result
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    {Result : Type*} (continuation : graph.Config → PMF Result)
    (drained : ∀ state : Ledger.State graph,
      continuation state.drain.config = continuation state.config)
    {horizon : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (bound : graph.EventId → Nat)
    (inclusion : InclusionBound deadlines leaks
      (inputs.map State.initial) horizon builder bound)
    (event : graph.EventId) (solitary :
      graph.Solitary event) (owner : Player)
    (owned : graph.actor? event = some owner)
    (sent : graph.Config) (ready : sent.cut.Ready event)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (call : FreshPacket deadlines leaks owner event bound entry message)
    (submitted : (submittedEvent? deadlines) leaks entry.action = some event)
    (noRepeat : ∀ past view response,
      response ∈ (players owner past view).support →
      eventRecorded deadlines leaks past event = true →
      (submittedEvent? deadlines) leaks response ≠ some event) :
    ∀ (count remaining : Nat) (execution stopped : ((reactiveApplication deadlines)
      leaks).Execution),
      count ≤ remaining →
      ((reactiveApplication deadlines leaks).protocol
        (inputs.map State.initial) horizon builder).Trace
        (some ⟨remaining, none, execution⟩) →
      execution.application.config = sent →
      entry ∈ execution.logs owner →
      (∀ other ∈ execution.logs owner,
        ¬ EmitsOtherFor deadlines leaks other event message.id) →
      AcceptanceWitness event message sent action output execution.application →
      stopped ∈ ((reactiveApplication deadlines leaks).runUntil builder players
        (fun final => event ∈ final.application.config.cut.completed) count execution).support →
      event ∈ stopped.application.config.cut.completed →
      continuation stopped.application.config =
        (sent.step event ready action).bind fun after =>
          continuation after := by
  let app := reactiveApplication deadlines leaks
  intro count
  induction count with
  | zero =>
      intro remaining execution stopped _ _ sameConfig _ _ _ reached completed
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact (ready.1 (sameConfig ▸ completed)).elim
  | succ count ih =>
      intro remaining execution stopped enough trace sameConfig recorded sole witness reached done
      cases remaining with
      | zero => omega
      | succ remaining =>
          have pending : ¬ event ∈ execution.application.config.cut.completed := by
            rw [sameConfig]
            exact ready.1
          simp only [ReactiveApplication.runUntil, pending, ↓reduceIte] at reached
          obtain ⟨middle, moved, rest⟩ :=
            Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
          rcases round_accepted_result deadlines leaks continuation drained builder
              players bound
              inclusion event solitary owner owned sent ready action output entry message call
                submitted noRepeat
              execution middle trace sameConfig recorded sole witness moved with
            ⟨sameMiddle, recordedMiddle, soleMiddle, witnessMiddle⟩ |
              ⟨completed, continuation⟩
          · obtain ⟨middleTrace⟩ := app.raw_trace_round (inputs.map State.initial) horizon
              builder players remaining execution middle trace moved
            exact ih remaining middle stopped (by omega) middleTrace sameMiddle recordedMiddle
              soleMiddle witnessMiddle rest done
          · rw [app.runUntil_of_stop builder players _ count middle completed,
              PMF.mem_support_pure_iff] at rest
            subst stopped
            exact continuation

/-- A protected recorded packet has the continuation of its fixed graph action,
including a failed result and subsequent automatic completions, for every
continuation that automatic completion leaves unchanged. -/
theorem FreshPacket.accepted_continuation
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    {Result : Type*} (continuation : graph.Config → PMF Result)
    (drained : ∀ state : Ledger.State graph,
      continuation state.drain.config = continuation state.config)
    {horizon remaining : Nat} (builder : (reactiveApplication deadlines leaks).Builder)
    (players : Player → (reactiveApplication deadlines leaks).Policy)
    (bound : graph.EventId → Nat)
    (inclusion : InclusionBound deadlines leaks
      (inputs.map State.initial) horizon builder bound)
    (complete : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder)
    (event : graph.EventId) (solitary :
      graph.Solitary event) (owner : Player)
    (owned : graph.actor? event = some owner)
    (execution : (reactiveApplication deadlines leaks).Execution)
    (trace : ((reactiveApplication deadlines leaks).protocol (inputs.map State.initial) horizon
      builder).Trace (some ⟨remaining, none, execution⟩))
    (ready : execution.application.config.cut.Ready event)
    (action : graph.Action event)
    (output : (graph.outputLayout event).Value)
    (entry : (reactiveApplication deadlines leaks).PlayerEntry)
    (message : Message Player (EnvelopeContent graph))
    (recorded : entry ∈ execution.logs owner)
    (call : FreshPacket deadlines leaks owner event bound entry message)
    (sole : ∀ other ∈ execution.logs owner,
      ¬ EmitsOtherFor deadlines leaks other event message.id)
    (witness : AcceptanceWitness event message execution.application.config action output
      execution.application)
    (noRepeat : ∀ past view response,
      response ∈ (players owner past view).support →
      eventRecorded deadlines leaks past event = true →
      (submittedEvent? deadlines) leaks response ≠ some event) :
    (((reactiveApplication deadlines leaks).runUntilHorizon builder players
        (fun final => event ∈ final.application.config.cut.completed) horizon execution).bind
      fun stopped =>
        continuation stopped.application.config) =
      (execution.application.config.step event ready action).bind fun after =>
        continuation after := by
  let app := reactiveApplication deadlines leaks
  have accounted : execution.environmentRecall.length + remaining = horizon :=
    app.raw_trace_horizon (inputs.map State.initial) horizon builder trace
  have countEq : horizon - execution.environmentRecall.length = remaining := by omega
  have submitted := recorded_fresh_packet deadlines leaks trace owner event bound entry message
    recorded call
  apply (bind_congr_on_support _ fun stopped reached => ?_).trans (PMF.bind_const _ _)
  change stopped ∈ (app.runUntil builder players
    (fun final => event ∈ final.application.config.cut.completed)
    (horizon - execution.environmentRecall.length) execution).support at reached
  rw [countEq] at reached
  apply runUntil_accepted_result deadlines leaks continuation drained builder players bound
    inclusion event solitary owner owned execution.application.config ready action output entry
      message call submitted
    noRepeat remaining remaining execution stopped le_rfl trace rfl recorded sole witness reached
  rcases app.runUntil_stopped builder players _ remaining execution stopped reached with
    done | spent
  · exact done
  · obtain ⟨used, enough, rounds, lengthEq⟩ := app.runUntil_runRounds builder players _
      remaining execution stopped reached
    obtain ⟨stoppedTrace⟩ := app.raw_trace_runRounds
      (inputs.map State.initial) horizon builder players
      (remaining - used) used execution stopped (by
        simpa only [Nat.sub_add_cancel enough] using trace) rounds
    have terminal := complete _ stoppedTrace (by
      change remaining - used = 0 ∧ _
      exact ⟨by omega, rfl⟩)
    change stopped.application.config.cut.completed = Finset.univ at terminal
    rw [terminal]
    exact Finset.mem_univ _

end Vegas.Ledger
