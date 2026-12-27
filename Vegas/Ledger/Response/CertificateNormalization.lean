module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.OpeningCertificate

@[expose] public section

/-! # Canonical requests for the certificate actually disclosed

Successful requests first use an available forwarding reference, falling back
to owned issuance. Forwarding is resolved by the network's first-match lookup,
including on inconsistent lists that are not reachable network observations.
Choosing a known reference keeps normalization inside every bounded raw menu.
-/

noncomputable section

namespace Vegas.Ledger.CertificateRequest

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def forwardedCertificate (known : List (Message Player (EnvelopeContent graph)))
    (id : MessageId Player) : Option (OpeningCertificate graph) :=
  (known.find? fun message => message.id = id).bind fun message => message.payload.certificate

open Classical in
def resolve (who : Player) (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) :
    CertificateRequest graph → Option (OpeningCertificate graph)
  | .none => Option.none
  | .owned fact =>
      if fact.handle.1 = who ∧ candidates fact.handle.2 = .openable fact.raw then some fact
      else Option.none
  | .forward id => forwardedCertificate known id

open Classical in
def forwardingPacket (known : List (Message Player (EnvelopeContent graph)))
    (fact : OpeningCertificate graph) : Option (Message Player (EnvelopeContent graph)) :=
  known.find? fun message => forwardedCertificate known message.id = some fact

def canonical (known : List (Message Player (EnvelopeContent graph))) :
    Option (OpeningCertificate graph) → CertificateRequest graph
  | .none => .none
  | some fact => match forwardingPacket known fact with
    | some message => .forward message.id
    | .none => .owned fact

def normalize (who : Player) (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) (request : CertificateRequest graph) :
    CertificateRequest graph := canonical known (request.resolve who candidates known)

theorem forwardingPacket_mem (known : List (Message Player (EnvelopeContent graph)))
    (fact : OpeningCertificate graph) (message : Message Player (EnvelopeContent graph))
    (found : forwardingPacket known fact = some message) : message ∈ known :=
  List.mem_of_find?_eq_some found

theorem forwardingPacket_resolves (known : List (Message Player (EnvelopeContent graph)))
    (fact : OpeningCertificate graph) (message : Message Player (EnvelopeContent graph))
    (found : forwardingPacket known fact = some message) :
    forwardedCertificate known message.id = some fact := by
  have selected := List.find?_some found
  exact of_decide_eq_true selected

theorem forwardingPacket_exists (known : List (Message Player (EnvelopeContent graph)))
    (id : MessageId Player) (fact : OpeningCertificate graph)
    (available : forwardedCertificate known id = some fact) :
    ∃ message, forwardingPacket known fact = some message := by
  classical
  cases found : known.find? (fun message => message.id = id) with
  | none => simp [forwardedCertificate, found] at available
  | some message =>
      have selected := List.find?_some found
      have identified : message.id = id := of_decide_eq_true selected
      cases selected : forwardingPacket known fact with
      | some chosen => exact ⟨chosen, rfl⟩
      | none =>
          have disqualified := List.find?_eq_none.mp selected message
              (List.mem_of_find?_eq_some found)
          simp only [identified, available, decide_true] at disqualified
          contradiction

theorem resolve_owned_of_no_forward (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) (request : CertificateRequest graph)
    (fact : OpeningCertificate graph) (resolved : request.resolve who candidates known = some fact)
    (absent : forwardingPacket known fact = Option.none) :
    request = .owned fact ∧ fact.handle.1 = who ∧
      candidates fact.handle.2 = .openable fact.raw := by
  classical
  cases request with
  | none => cases resolved
  | owned selected =>
      simp only [resolve] at resolved
      split at resolved
      · cases Option.some.inj resolved
        exact ⟨rfl, by assumption⟩
      · cases resolved
  | forward id =>
      obtain ⟨message, found⟩ := forwardingPacket_exists known id fact resolved
      rw [absent] at found
      cases found

theorem resolve_normalize (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) (request : CertificateRequest graph) :
    (request.normalize who candidates known).resolve who candidates known =
      request.resolve who candidates known := by
  classical
  change (canonical known (request.resolve who candidates known)).resolve who candidates known = _
  cases resolved : request.resolve who candidates known with
  | none => rfl
  | some fact =>
      cases selected : forwardingPacket known fact with
      | some message =>
          simpa only [canonical, selected, resolve] using
            forwardingPacket_resolves known fact message selected
      | none =>
          have available := (resolve_owned_of_no_forward who candidates known request fact
            resolved selected).2
          simp [canonical, selected, resolve, available]

theorem normalize_idempotent (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) (request : CertificateRequest graph) :
    (request.normalize who candidates known).normalize who candidates known =
      request.normalize who candidates known := by
  change canonical known ((request.normalize who candidates known).resolve who candidates known) = _
  rw [resolve_normalize]
  rfl

@[simp] theorem normalize_none (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph))) :
    (CertificateRequest.none (graph := graph)).normalize who candidates known = .none := rfl

theorem normalize_owned_nil (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L)) (fact : OpeningCertificate
    graph) : (CertificateRequest.owned fact).normalize who candidates [] =
      if fact.handle.1 = who ∧ candidates fact.handle.2 = .openable fact.raw
      then .owned fact else .none := by
  classical
  by_cases available : fact.handle.1 = who ∧ candidates fact.handle.2 = .openable fact.raw <;>
    simp [normalize, resolve, available, canonical, forwardingPacket]

end Vegas.Ledger.CertificateRequest

namespace Vegas.Ledger

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem Submission.emit_eq_resolve (submission : Submission graph)
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph))) :
    submission.emit state who known =
      ⟨submission.prepared.packet, submission.certificate.resolve who
        (fun slot => state.candidates.lookup (who, slot)) known,
        state.publicView.credentialFor submission.prepared.packet⟩ := by
  classical
  cases request : submission.certificate with
  | none | forward =>
      simp only [Submission.emit, request, CertificateRequest.resolve,
        CertificateRequest.forwardedCertificate]
  | owned fact =>
      by_cases owner : fact.handle.1 = who
      · have handle : fact.handle = (who, fact.handle.2) := by rw [← owner]
        have localMeaning := congrArg state.candidates.lookup handle
        simp [Submission.emit, CertificateRequest.resolve, request,
          CommitmentCandidates.verify, owner, localMeaning]
      · simp [Submission.emit, CertificateRequest.resolve, request, owner]

end Vegas.Ledger
