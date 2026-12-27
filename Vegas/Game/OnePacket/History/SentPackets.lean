module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Execution.GraphSteps
public import Vegas.Ledger.Audit.OnePacketMenu
public import Vegas.Ledger.Execution.SignedCommitments

@[expose] public section

/-! # What the packets of a history certify

An envelope that a player sent in the one-packet game carries exactly the certificate that the
response asked for (`Vegas.ownedRequestsEmitted_history`), and it is an input of the network
(`Vegas.output_mem_inputs_of_trace`). A commitment names a prepared handle of its sender
(`Vegas.commitment_facts_of_trace`), and two commitments never name the same handle
(`Vegas.commitment_unique_of_trace`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable (setup deadlines leaks) in
/-- **Owned requests are emitted.** Every recalled transmission emitted an
envelope; when it requested its own certificate, the envelope carries exactly that
certificate; and the direct predecessors of the event its credential names have
completed. -/
def OwnedRequestsEmitted (execution : (application setup deadlines leaks).Execution) : Prop :=
  ∀ who, ∀ recalled ∈ execution.logs who, ∀ submission,
    recalled.action.transmission = some submission →
    ∃ message, recalled.emitted = some message ∧
      (∀ fact, submission.certificate = .owned fact → message.payload.certificate = some fact) ∧
      ∀ event, message.payload.credential = some ⟨event⟩ →
        setup.programOrderGraph.order.predecessors event ⊆
        execution.application.config.cut.completed

/-- A normal owned request resolves to its fact. -/
private theorem resolve_owned_of_normalize {who : Player}
    {candidates : CandidateSlot setup.programOrderGraph → CommitmentCandidate (Raw L)}
    {known : List (Message Player (EnvelopeContent setup.programOrderGraph))}
    {fact : OpeningCertificate setup.programOrderGraph}
    (normal : (CertificateRequest.owned fact).normalize who candidates known = .owned fact) :
    (CertificateRequest.owned fact).resolve who candidates known = some fact := by
  cases resolved : (CertificateRequest.owned fact).resolve who candidates known with
  | none =>
      rw [CertificateRequest.normalize, resolved] at normal
      cases normal
  | some found =>
      have selected := resolved
      simp only [CertificateRequest.resolve] at selected
      split at selected
      · exact selected.symm ▸ rfl
      · cases selected

/-- An issued credential names an event whose direct predecessors have completed. -/
private theorem predecessors_completed_of_credentialFor (state : Ledger.State
  setup.programOrderGraph)
    (packet : Packet setup.programOrderGraph) (event : setup.programOrderGraph.EventId)
    (issued : state.publicView.credentialFor packet = some ⟨event⟩) :
    setup.programOrderGraph.order.predecessors event ⊆ state.config.cut.completed := by
  unfold PublicView.credentialFor at issued
  obtain ⟨named, _, credential⟩ := Option.bind_eq_some_iff.mp issued
  obtain ⟨same, complete⟩ := (state.publicView.readinessCredential?_eq_some_iff named ⟨event⟩).mp
    credential
  cases same
  intro predecessor member
  exact (state.config.history_exact predecessor).mp (complete predecessor member)

variable (leaks) in
/-- Owned requests stay emitted along every environment step. -/
theorem ownedRequestsEmitted_environment
    (execution next : (application setup deadlines leaks).Execution)
    (command : (application setup deadlines leaks).Command)
    (valid : OwnedRequestsEmitted setup deadlines leaks execution)
    (reached : next ∈ (execution.environmentStep (application setup deadlines leaks)
      command).support) :
    OwnedRequestsEmitted setup deadlines leaks next := by
  have path := (reactiveApplication_graphSteps deadlines leaks).environmentStep
    execution next command reached
  have historyPrefix := (EventGraph.Config.Step.path_history_prefix path).map
    EventCompletion.event
  intro who recalled member submission sent
  rw [(application setup deadlines leaks).environmentStep_recall
    execution next command reached] at member
  obtain ⟨message, emitted, evidence, credential⟩ := valid who recalled member submission sent
  refine ⟨message, emitted, evidence, fun event named predecessor completed => ?_⟩
  exact (next.application.config.history_exact predecessor).mp
    (historyPrefix.subset ((execution.application.config.history_exact predecessor).mpr
      (credential event named completed)))

variable [Fintype Player] (bounds : MessageBounds setup.programOrderGraph)

/-- Owned requests stay emitted along every one-packet response. -/
theorem ownedRequestsEmitted_respond (execution : (application setup deadlines leaks).Execution)
    (valid : OwnedRequestsEmitted setup deadlines leaks execution) (who : Player)
    (action : (application setup deadlines leaks).Action)
    (member : action ∈ (bounds.onePacketMenu deadlines leaks).actions who
      (execution.logs who) (execution.observe (application setup deadlines leaks) who)) :
    OwnedRequestsEmitted setup deadlines leaks (execution.respond (application setup deadlines
      leaks) who action) := by
  let app := application setup deadlines leaks
  have configEq := (reactive_respond_application deadlines leaks execution who action).1
  intro observer recalled entryMember submission sent
  rw [respond_recall deadlines leaks] at entryMember
  split at entryMember
  · rename_i same
    subst same
    rcases List.mem_append.mp entryMember with old | new
    · obtain ⟨message, emitted, evidence, credential⟩ := valid observer recalled old submission sent
      exact ⟨message, emitted, evidence, fun event named => by
        rw [configEq]
        exact credential event named⟩
    · obtain rfl := List.mem_singleton.mp new
      rcases action with ⟨transmission⟩
      change transmission = some submission at sent
      subst sent
      have normal := ((bounds.menu_mem deadlines leaks observer _ _ _).mp
        ((bounds.mem_onePacketActions deadlines leaks observer _ _ _).mp member).1).2
      have normalCertificate := congrArg (fun response : app.Action =>
        response.transmission.map Submission.certificate) normal
      simp only [ReactiveApplication.SubmissionNormalization.action,
        Option.map_some] at normalCertificate
      refine ⟨_, rfl, fun fact owned => ?_, fun event named => ?_⟩
      · have request := Option.some.inj normalCertificate
        change submission.certificate.normalize observer (submission.prepared.candidateAfter
          observer (fun slot => execution.application.candidates.lookup (observer, slot)))
            (ReactiveApplication.ResponseMenu.knownPackets (execution.logs observer)
              (execution.observe app observer)) = submission.certificate at request
        rw [owned] at request
        have resolved := resolve_owned_of_normalize request
        change (submission.emit (submitStep (submission.prepared.register execution.application
          observer) observer submission.prepared.packet) observer
            (execution.network.known observer)).certificate = some fact
        rw [Submission.emit_eq_resolve, owned,
          funext (submission.prepared.candidateAfter_eq observer execution.application)]
        exact resolved
      · rw [configEq]
        apply predecessors_completed_of_credentialFor execution.application
          submission.prepared.packet
        rw [← reactiveApplication_packet_credential deadlines leaks execution.application
          observer (execution.network.known observer) submission]
        exact named
  · obtain ⟨message, emitted, evidence, credential⟩ :=
      valid observer recalled entryMember submission sent
    exact ⟨message, emitted, evidence, fun event named => by
      rw [configEq]
      exact credential event named⟩

/-- **Owned requests are emitted along every history** of the one-packet game. -/
theorem ownedRequestsEmitted_history {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control)) :
    OwnedRequestsEmitted setup deadlines leaks control.execution :=
  (show (bounds.onePacketMenu deadlines leaks).RunInvariant builder
      (OwnedRequestsEmitted setup deadlines leaks) from
    { respond := fun execution who action valid member =>
        ownedRequestsEmitted_respond (deadlines := deadlines) bounds execution
          valid who action member
      environment := fun execution next command valid _ reached =>
        ownedRequestsEmitted_environment (deadlines := deadlines) leaks execution next command valid
          reached }).history
    (initialDistribution setup) horizon (fun _ _ _ _ member => (List.not_mem_nil member).elim) trace

/-- Along every history of the one-packet game, every packet a player recalls
emitting is in the network. -/
theorem output_mem_inputs_of_trace {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (who : Player) (packet : Message Player (EnvelopeContent setup.programOrderGraph))
    (output : packet ∈ (application setup deadlines leaks).outputs (control.execution.logs who)) :
    packet ∈ control.execution.network.inputs := by
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  rw [← clean.1.1 who] at output
  exact (List.mem_filter.mp output).1

/-- **Commitments name fresh prepared handles of their sender.** Along every
history of the one-packet game, a commitment in the network names a prepared
handle of its sender that no earlier packet of the sender named. -/
theorem commitment_facts_of_trace {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (packet : Message Player (EnvelopeContent setup.programOrderGraph))
    (input : packet ∈ control.execution.network.inputs) (named : setup.programOrderGraph.EventId)
    (candidate : Handle setup.programOrderGraph)
    (call : packet.payload.packet = .commitment named candidate) :
    candidate.1 = packet.sender ∧ (∃ serial, candidate.2 = .prepared serial) ∧
      ∀ other, EarlierOwnPacket control.execution.network.inputs packet other →
        ∀ named', other.payload.packet ≠ .commitment named' candidate := by
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  have correct := ((countPermits_eq_true_iff _ _).mp (clean.2 packet input)).2.1
  unfold CountPacketCorrect at correct
  rw [call] at correct
  exact ⟨correct.2.2.1, correct.2.2.2.1, correct.2.2.2.2⟩

/-- **Commitments never share a handle.** Along every history of the one-packet
game, two commitments in the network never name one handle for two events. -/
theorem commitment_unique_of_trace {horizon : Nat}
    {builder : (application setup deadlines leaks).Builder}
    {control : (application setup deadlines leaks).Control}
    (trace : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).Trace (some control))
    (first : Message Player (EnvelopeContent setup.programOrderGraph))
    (firstInput : first ∈ control.execution.network.inputs)
    (second : Message Player (EnvelopeContent setup.programOrderGraph))
    (secondInput : second ∈ control.execution.network.inputs)
    (firstEvent secondEvent : setup.programOrderGraph.EventId) (candidate : Handle
      setup.programOrderGraph)
    (firstPacket : first.payload.packet = .commitment firstEvent candidate)
    (secondPacket : second.payload.packet = .commitment secondEvent candidate) :
    firstEvent = secondEvent := by
  have clean := (bounds.onePacketMenu_countClean deadlines leaks builder).history
    (initialDistribution setup) horizon (fun state _ => countClean_initial deadlines leaks state)
    trace
  obtain ⟨firstOwner, _, firstFresh⟩ :=
    commitment_facts_of_trace (deadlines := deadlines) bounds trace first firstInput firstEvent
      candidate firstPacket
  obtain ⟨secondOwner, _, secondFresh⟩ :=
    commitment_facts_of_trace (deadlines := deadlines) bounds trace second secondInput secondEvent
      candidate secondPacket
  have sameSender : first.sender = second.sender := firstOwner.symm.trans secondOwner
  rcases lt_trichotomy first.id.2 second.id.2 with lower | same | higher
  · exact absurd firstPacket (secondFresh first ⟨firstInput, sameSender, lower⟩ firstEvent)
  · have nodup := (clean.1.2.2 second.sender) ▸ List.nodup_range
    have equal : first = second := List.inj_on_of_nodup_map nodup
      (List.mem_filter.mpr ⟨firstInput, by simpa using sameSender⟩)
      (List.mem_filter.mpr ⟨secondInput, by simp⟩) same
    subst equal
    rw [firstPacket] at secondPacket
    cases secondPacket
    rfl
  · exact absurd secondPacket
      (firstFresh second ⟨secondInput, sameSender.symm, higher⟩ secondEvent)

end Vegas
