module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Submission

@[expose] public section

/-! # Certificates, credentials and the content of an envelope

An ideal opening certificate states the immutable value of one candidate.
Its public representation is separate from the packet and its
authorization. Certificates are issued from an owner's candidate catalogue or
copied from an envelope the sender already possesses. Requests with no available
certificate still transmit their packet as an unauthenticated claim.

Issuance runs after private registration in the same atomic response. Thus a
player can create a candidate and disclose its opening in one submission.
The public certificate is fixed in the emitted envelope: subsequent inclusion,
application rejection, forwarding, and candidate selection cannot change it.
This is an ideal capability, not a concrete cryptographic encoding.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- **A certificate** states that a handle opens to a value. It concerns a candidate, which need not
have won any game binding. -/
structure OpeningCertificate (graph : Vegas.EventGraph Player L) where
  handle : Handle graph
  raw : Raw L
  deriving DecidableEq

def OpeningCertificate.Holds (fact : OpeningCertificate graph) (state : State graph) : Prop :=
  state.candidates.lookup fact.handle = .openable fact.raw

inductive CertificateRequest (graph : Vegas.EventGraph Player L) where
  | none
  | owned (fact : OpeningCertificate graph)
  | forward (id : MessageId Player)
  deriving DecidableEq

/-- **What a signed envelope contains**: a packet, optionally a certificate, which can be checked
independently, and the readiness credential of the packet's event, attached at emission. The author
and the identifier belong to the message that carries it (`Interaction.Message`). -/
structure EnvelopeContent (graph : Vegas.EventGraph Player L) where
  packet : Packet graph
  certificate : Option (OpeningCertificate graph)
  credential : Option (ReadinessCredential graph)

/-- An envelope's credential is valid when it is present and names the packet's own
event. This reads the envelope alone. -/
def EnvelopeContent.credentialValid (content : EnvelopeContent graph) : Bool :=
  match content.packet.event? graph, content.credential with
  | some event, some credential => decide (credential.event = event)
  | _, _ => false

theorem EnvelopeContent.credentialValid_iff (content : EnvelopeContent graph) :
    content.credentialValid = true ↔
      ∃ event, content.packet.event? graph = some event ∧ content.credential = some ⟨event⟩ := by
  rcases content with ⟨call, evidence, credential⟩
  unfold credentialValid
  cases named : call.event? graph with
  | none => simp
  | some event =>
      cases credential with
      | none => simp
      | some credential =>
          rcases credential with ⟨credentialEvent⟩
          simp

theorem EnvelopeContent.credentialValid_of_event (call : Packet graph)
    (evidence : Option (OpeningCertificate graph)) (event : graph.EventId)
    (named : call.event? graph = some event) :
    (EnvelopeContent.mk call evidence (some ⟨event⟩)).credentialValid = true :=
  (EnvelopeContent.credentialValid_iff _).mpr ⟨event, named, rfl⟩

@[simp] theorem EnvelopeContent.credentialValid_commitment (event : graph.EventId)
    (handle : Handle graph) (evidence : Option (OpeningCertificate graph)) :
    (EnvelopeContent.mk (.commitment event handle) evidence (some ⟨event⟩)).credentialValid
      = true :=
  credentialValid_of_event _ evidence event rfl

@[simp] theorem EnvelopeContent.credentialValid_opening (event : graph.EventId)
    (handle : Handle graph) (raw : Raw L) (evidence : Option (OpeningCertificate graph)) :
    (EnvelopeContent.mk (.opening event handle raw) evidence (some ⟨event⟩)).credentialValid
      = true :=
  credentialValid_of_event _ evidence event rfl

@[simp] theorem EnvelopeContent.credentialValid_none (call : Packet graph)
    (evidence : Option (OpeningCertificate graph)) :
    (EnvelopeContent.mk call evidence none).credentialValid = false := by
  unfold credentialValid
  cases call.event? graph <;> rfl

/-- **A submission**: a packet, with the value that it prepares, and a request for a certificate.
The certificate is requested, never supplied as a freely forgeable authentic fact. -/
structure Submission (graph : Vegas.EventGraph Player L) where
  prepared : PreparedPacket graph
  certificate : CertificateRequest graph

variable [DecidableEq Player]

/-- Materialize an ideal certificate from an owned candidate or a received envelope.
The supplied state is the state after this submission's private registration. -/
def Submission.emit (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) : EnvelopeContent graph :=
  ⟨submission.prepared.packet, match submission.certificate with
    | .none => none
    | .owned fact =>
        if fact.handle.1 = who ∧ state.candidates.verify fact.handle fact.raw then
          some fact else none
    | .forward id =>
        (known.find? fun message => message.id = id).bind fun message =>
          message.payload.certificate,
    state.publicView.credentialFor submission.prepared.packet⟩

@[simp] theorem Submission.emit_packet (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) :
    (submission.emit state who known).packet = submission.prepared.packet := rfl

@[simp] theorem Submission.emit_credential (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) :
    (submission.emit state who known).credential =
      state.publicView.credentialFor submission.prepared.packet := rfl

@[simp] theorem Submission.emit_none (call : PreparedPacket graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) :
    (Submission.mk call .none |>.emit state who known).certificate = none := rfl

theorem Submission.emit_owned (call : PreparedPacket graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) (fact : OpeningCertificate graph)
    (owner : fact.handle.1 = who) (valid : fact.Holds state) :
    (Submission.mk call (.owned fact) |>.emit state who known).certificate =
      some fact := by
  have verified : state.candidates.verify fact.handle fact.raw = true :=
    (CommitmentCandidates.verify_eq_true_iff _ _ _).mpr valid
  simp [emit, owner, verified]

/-- Every emitted certificate was available by ownership or earlier observation. -/
theorem Submission.emit_origin (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) (fact : OpeningCertificate graph)
    (certified : (submission.emit state who known).certificate = some fact) :
    (fact.handle.1 = who ∧ fact.Holds state) ∨
      ∃ message ∈ known, message.payload.certificate = some fact := by
  cases request : submission.certificate with
  | none => simp [emit, request] at certified
  | owned selected =>
      simp only [emit, request] at certified
      split at certified
      · rename_i available
        cases Option.some.inj certified
        exact Or.inl ⟨available.1,
          (CommitmentCandidates.verify_eq_true_iff _ _ _).mp available.2⟩
      · cases certified
  | forward id =>
      cases found : known.find? (fun message => message.id = id) with
      | none => simp [emit, request, found] at certified
      | some message =>
          exact Or.inr ⟨message, List.mem_of_find?_eq_some found, by
            simpa [emit, request, found] using certified⟩

theorem Submission.emit_sound (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph)))
    (received : ∀ message ∈ known, ∀ fact,
      message.payload.certificate = some fact → fact.Holds state)
    (fact : OpeningCertificate graph)
    (certified : (submission.emit state who known).certificate = some fact) :
    fact.Holds state := by
  rcases submission.emit_origin state who known fact certified with own | forwarded
  · exact own.2
  · obtain ⟨message, member, evidence⟩ := forwarded
    exact received message member fact evidence

/-- Emission depends on the sender's own candidate meanings, possessed packets
and the public contract state. It cannot query another player's private
catalogue or private game state. -/
theorem Submission.emit_local (submission : Submission graph)
    (first second : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph)))
    (same : ∀ slot, first.candidates.lookup (who, slot) =
      second.candidates.lookup (who, slot))
    (publicEq : first.publicView = second.publicView) :
    submission.emit first who known = submission.emit second who known := by
  cases request : submission.certificate with
  | none | forward => simp only [emit, request, publicEq]
  | owned fact =>
      by_cases owner : fact.handle.1 = who
      · have lookup : first.candidates.lookup fact.handle =
            second.candidates.lookup fact.handle := by
          simpa only [← owner] using same fact.handle.2
        simp only [emit, request, CommitmentCandidates.verify, lookup, publicEq]
      · simp [emit, request, owner, publicEq]

end Vegas.Ledger
