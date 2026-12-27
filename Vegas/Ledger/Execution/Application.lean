module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Recall.Basic
public import Vegas.Ledger.Execution.OpeningCertificate
public import Vegas.Ledger.Contract.AutomaticCompletion

@[expose] public section

/-! # The event application under explicit network scheduling

One activation optionally transmits one packet. Private strategy memory is
absent from game actions. Fresh commitment material is fixed by submission. The
builder receives the authored envelope, while the player retains its own output.
No private staging command is a strategic action of this protocol.
Disqualification triggers bounded automatic completion in the same transition;
the graph configuration is the sole authority for disqualification status.
An independent leak rule supplies partial knowledge of foreign pending
packets at activation; its samples are hidden from scheduling.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def reactiveApplication (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) : ReactiveApplication
      Player where
  State := State graph
  Payload := EnvelopeContent graph
  Submission := Submission graph
  EnvironmentCommand := EnvironmentCommand graph
  LocalObservation := PlayerView graph
  PublicObservation := PublicView graph
  packet state who known submission := submission.emit state who known
  submit state who submission :=
    submitStep (submission.prepared.register state who) who submission.prepared.packet
  handle state message := if message.payload.credentialValid then
      (handle deadlines state ⟨message.id, message.payload.packet⟩).map State.drain else none
  environment state command := (environmentStep deadlines state command).map State.drain
  observePlayer := State.playerView
  observePublic := State.publicView
  networkClock := PublicView.clock
  observePending := leaks

/-- Pending observation samples change only private network knowledge. Every
supported activation has the same builder observation and recall entry. -/
theorem reactiveApplication_activation_schedulerInput (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (supported : next ∈ (execution.environmentStep
      (reactiveApplication deadlines leaks) (.activate who)).support) :
    (next.environmentRecall, next.observeEnvironment (reactiveApplication deadlines leaks)) =
      (execution.environmentRecall ++
        [⟨execution.observeEnvironment (reactiveApplication deadlines leaks), .activate who⟩],
        execution.observeEnvironment (reactiveApplication deadlines leaks)) := by
  obtain ⟨updated, sampled, rfl⟩ := PMF.support_map .. ▸ supported
  obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ sampled
  rfl

/-- Scheduling after an activation cannot distinguish its private pending
observation samples, for any builder law. -/
theorem reactiveApplication_activation_builder (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (builder : (reactiveApplication deadlines leaks).Builder)
    (execution left right : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (leftSupported : left ∈ (execution.environmentStep
      (reactiveApplication deadlines leaks) (.activate who)).support)
    (rightSupported : right ∈ (execution.environmentStep
      (reactiveApplication deadlines leaks) (.activate who)).support) :
    builder left.environmentRecall (left.observeEnvironment ((reactiveApplication deadlines)
      leaks)) =
      builder right.environmentRecall
        (right.observeEnvironment (reactiveApplication deadlines leaks)) := by
  have same := (reactiveApplication_activation_schedulerInput deadlines leaks execution left who
    leftSupported).trans (reactiveApplication_activation_schedulerInput deadlines leaks execution
      right who rightSupported).symm
  exact congrArg (fun input => builder input.1 input.2) same

/-- Inclusion first checks the packet's readiness credential, then runs the
contract's handler. A missing or foreign credential is rejected. -/
theorem reactiveApplication_handle (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (message : Message Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).handle state message =
      if message.payload.credentialValid then
        (handle deadlines state ⟨message.id, message.payload.packet⟩).map State.drain else none :=
          rfl

theorem reactiveApplication_handle_of_credentialValid (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (message : Message Player (EnvelopeContent graph))
    (valid : message.payload.credentialValid = true) :
    (reactiveApplication deadlines leaks).handle state message =
      (handle deadlines state ⟨message.id, message.payload.packet⟩).map State.drain := by
  simp only [reactiveApplication_handle, valid, ite_true]

theorem reactiveApplication_handle_eq_some (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state next : State graph) (message : Message Player (EnvelopeContent graph))
    (accepted : (reactiveApplication deadlines leaks).handle state message = some next) :
    message.payload.credentialValid = true ∧
      ∃ onLedger, handle deadlines state ⟨message.id, message.payload.packet⟩ = some onLedger ∧
        onLedger.drain = next := by
  rw [reactiveApplication_handle] at accepted
  split at accepted
  · exact ⟨by assumption, Option.map_eq_some_iff.mp accepted⟩
  · cases accepted

/-- An accepted inclusion runs the handler followed by automatic completion. -/
theorem reactiveHandle_packet {deadlines : EventDeadlines graph}
    {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
    {state next : State graph} {message : Message Player (EnvelopeContent graph)}
    (accepted : (reactiveApplication deadlines leaks).handle state message = some next) :
    ∃ onLedger, handle deadlines state ⟨message.id, message.payload.packet⟩ = some onLedger ∧
      onLedger.drain = next :=
  (reactiveApplication_handle_eq_some deadlines leaks state next message accepted).2

/-- A packet the contract rejects is rejected whatever its credential. -/
theorem reactiveHandle_none {deadlines : EventDeadlines graph}
    {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
    {state : State graph} {message : Message Player (EnvelopeContent graph)}
    (rejected : handle deadlines state ⟨message.id, message.payload.packet⟩ = none) :
    (reactiveApplication deadlines leaks).handle state message = none := by
  rw [reactiveApplication_handle]
  split
  · simp only [rejected, Option.map_none]
  · rfl

/-- Automatic completion preserves both tables after a command of the builder. -/
theorem reactiveApplication_environment_tables (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state next : State graph) (command : EnvironmentCommand graph)
    (supported : next ∈ ((reactiveApplication deadlines leaks).environment state
      command).support) :
    next.accepted = state.accepted ∧ next.candidates = state.candidates := by
  change next ∈ ((environmentStep deadlines state command).map State.drain).support at supported
  obtain ⟨onLedger, moved, rfl⟩ := PMF.support_map .. ▸ supported
  have prior := environmentStep_tables deadlines state onLedger command moved
  exact ⟨onLedger.drain_tables.1.trans prior.1, onLedger.drain_tables.2.1.trans prior.2⟩

/-- A clock tick preserves a quiescent graph and its ready times. -/
theorem reactiveApplication_tick_eq_pure (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (quiescent : ∀ query, ¬ state.AutomaticReady query) :
    (reactiveApplication deadlines leaks).environment state .advanceClock =
      PMF.pure { state with clock := state.clock + 1 } := by
  change (environmentStep deadlines state .advanceClock).map State.drain = _
  rw [environmentStep, PMF.pure_map]
  rw [State.drain_eq_of_clear]
  exact quiescent

/-- Submission does not change the public contract state, so the emitted
credential is the one issued in the state the sender saw. -/
theorem reactiveApplication_submit_publicView (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (who : Player) (submission : Submission graph) :
    ((reactiveApplication deadlines leaks).submit state who submission).publicView =
      state.publicView := by
  change (submitStep (submission.prepared.register state who) who
    submission.prepared.packet).publicView = _
  rw [submitStep_publicView]
  exact (PreparedPacket.register_facts _ who state).2

theorem reactiveApplication_packet_credential (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) :
    ((reactiveApplication deadlines leaks).packet
      ((reactiveApplication deadlines leaks).submit state who submission) who known
        submission).credential = state.publicView.credentialFor submission.prepared.packet := by
  change (submission.emit _ who known).credential = _
  rw [Submission.emit_credential, reactiveApplication_submit_publicView]

/-- A submission without a certificate request emits its packet with the credential issued in the
state the sender saw. -/
theorem reactiveApplication_packet_none (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) (call : PreparedPacket graph) :
    (reactiveApplication deadlines leaks).packet
      ((reactiveApplication deadlines leaks).submit state who ⟨call, .none⟩) who known
        ⟨call, .none⟩ = ⟨call.packet, none, state.publicView.credentialFor call.packet⟩ := by
  have credential := reactiveApplication_packet_credential deadlines leaks state who known
    ⟨call, .none⟩
  change EnvelopeContent.mk _ _ _ = _
  exact congrArg _ credential

/-- A finitely branching leak rule makes every reactive environment law finite:
the graph's own environment steps already are. -/
instance reactiveApplication_finiteEnvironment (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) [leaks.FiniteSupport] :
    (reactiveApplication deadlines leaks).FiniteEnvironment where
  observePending_finite :=
    MessageNetwork.LeakRule.FiniteSupport.support_finite (leaks := leaks)
  environment_finite state command := by
    change ((environmentStep deadlines state command).map State.drain).support.Finite
    rw [PMF.support_map]
    exact (environmentStep_support_finite deadlines state command).image _

omit [DecidableEq Player] in
abbrev bindingSubmission (who : Player) (event : graph.EventId) (payload : L.Ty)
    (result : PublicationResult (L.Val payload)) (serial : Nat) : Submission graph :=
  ⟨⟨.commitment event (who, .prepared serial), match result with
    | .failure => none
    | .success value => some ⟨payload, value⟩⟩, .none⟩

/-- Atomically fix a fresh candidate and transmit its handle. Only the packet
field enters the network; the opening is private submission material. -/
def reactiveBinding (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player) (event : graph.EventId)
    (payload : L.Ty) (result : PublicationResult (L.Val payload)) (serial : Nat) :
    (reactiveApplication deadlines leaks).Action where
  transmission := some (bindingSubmission who event payload result serial)

theorem submit_commitment_bindingResult (state : State graph) (who : Player)
    (event : graph.EventId) (payload : L.Ty) (result : PublicationResult (L.Val payload))
    (serial : Nat) (fresh : state.candidates.lookup (who, .prepared serial) = .fresh) :
    let call := (bindingSubmission who event payload result serial).prepared
    (submitStep (call.register state who) who call.packet).bindingResult
      (who, .prepared serial) payload = result := by
  cases result with
  | failure =>
      change (submitStep state who
        (.commitment event (who, .prepared serial))).bindingResult _ _ = _
      rw [submitStep_bindingResult]
      simp only [State.bindingResult, fresh]
  | success value =>
      change (submitStep
        (PreparedPacket.register ⟨.commitment event (who, .prepared serial), some ⟨payload, value⟩⟩
          state who) who (.commitment event (who, .prepared
            serial))).bindingResult
            (who, .prepared serial) payload = .success value
      simp only [PreparedPacket.register, ↓reduceIte]
      rw [submitStep_bindingResult]
      simp only [State.bindingResult, CommitmentCandidates.lookup_prepare_self,
        fresh, Raw.as?_mk, Option.elim_some]

theorem reactiveBinding_result (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (who : Player)
    (event : graph.EventId) (payload : L.Ty) (result : PublicationResult (L.Val payload))
    (serial : Nat) (execution : (reactiveApplication deadlines leaks).Execution)
    (fresh : execution.application.candidates.lookup (who, .prepared serial) = .fresh) :
    let next := execution.respond (reactiveApplication deadlines leaks) who
      (reactiveBinding deadlines leaks who event payload result serial)
    next.application.bindingResult (who, .prepared serial) payload = result :=
  submit_commitment_bindingResult execution.application who event payload result serial fresh

/-- **Complete play.** Every legal terminal state has completed every event:
the builder eventually samples, includes or expires each one. -/
def CompletesPlay (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (initial : PMF (reactiveApplication deadlines leaks).State) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder) : Prop :=
  ∀ (control : (reactiveApplication deadlines leaks).Control),
    ((reactiveApplication deadlines leaks).protocol initial horizon builder).Trace
      (some control) →
    ((reactiveApplication deadlines leaks).protocol initial horizon builder).terminal
      (some control) →
    control.execution.application.config.cut.Terminal

end Vegas.Ledger
