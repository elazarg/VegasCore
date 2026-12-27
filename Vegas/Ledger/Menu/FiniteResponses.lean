module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.Normalization
public import Interaction.Menu.Restriction

@[expose] public section

/-! # Complete finite response syntax under explicit message bounds

Bounds specify a finite raw-value alphabet and a range of prepared handles.
Every packet constructor is included, for every address and principal, including
malformed packets and invalid packets. Every bounded certificate request and every
known forwarding reference are available, independently of the packet. Silent
responses are available. Only operationally ineffective
private distinctions are normalized.
These are explicit bounds on the modeled backend, not an EVM encoding theorem.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability

variable {Player : Type}
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

structure MessageBounds (graph : Vegas.EventGraph Player L) where
  candidateCount : Nat
  values : Finset (Raw L)

namespace MessageBounds

variable (bounds : MessageBounds graph)

def AllowsHandle (handle : Handle graph) : Prop :=
  match handle.2 with
  | .initial _ => True
  | .prepared serial => serial < bounds.candidateCount

def AllowsPacket : Packet graph → Prop
  | .commitment _ handle => bounds.AllowsHandle handle
  | .opening _ handle raw => bounds.AllowsHandle handle ∧ raw ∈ bounds.values
  | .malformed raw => raw ∈ bounds.values

def AllowsOpening : Option (Raw L) → Prop
  | none => True
  | some raw => raw ∈ bounds.values

variable [Fintype Player]

def handles : Finset (Handle graph) := by
  classical
  exact Finset.univ.biUnion fun who =>
    (Finset.univ.image fun input => (who, Slot.initial input)) ∪
      ((Finset.range bounds.candidateCount).image fun serial => (who, Slot.prepared serial))

theorem handles_mem (handle : Handle graph) :
    handle ∈ bounds.handles ↔ bounds.AllowsHandle handle := by
  classical
  rcases handle with ⟨owner, slot⟩
  cases slot <;> simp [handles, AllowsHandle]

def packets : Finset (Packet graph) := by
  classical
  exact ((Finset.univ ×ˢ bounds.handles).image fun pair => .commitment pair.1 pair.2) ∪
    (((Finset.univ ×ˢ bounds.handles) ×ˢ bounds.values).image fun pair =>
      .opening pair.1.1 pair.1.2 pair.2) ∪
    (bounds.values.image Packet.malformed)

theorem packets_mem (packet : Packet graph) :
    packet ∈ bounds.packets ↔ bounds.AllowsPacket packet := by
  classical
  cases packet <;> simp [packets, handles_mem, AllowsPacket]

def preparedPackets : Finset (PreparedPacket graph) := by
  classical
  exact bounds.packets.biUnion fun packet =>
    insert ⟨packet, none⟩ (bounds.values.image fun raw => ⟨packet, some raw⟩)

theorem preparedPackets_mem (submission : PreparedPacket graph) :
    submission ∈ bounds.preparedPackets ↔
      bounds.AllowsPacket submission.packet ∧ bounds.AllowsOpening submission.opening := by
  classical
  rcases submission with ⟨packet, opening⟩
  cases opening <;> simp [preparedPackets, packets_mem, AllowsOpening]

theorem normalize_packet_mem (who : Player) (view : PlayerView graph)
    (submission : PreparedPacket graph) (member : submission ∈ bounds.preparedPackets) :
    submission.normalizeReactive who view ∈ bounds.preparedPackets := by
  classical
  rw [preparedPackets_mem] at member ⊢
  refine ⟨member.1, ?_⟩
  change bounds.AllowsOpening (if openingEffective who view submission.packet then
    submission.opening else none)
  split
  · exact member.2
  · trivial

def AllowsCertificate (known : List (Message Player (EnvelopeContent graph))) :
    CertificateRequest graph → Prop
  | .none => True
  | .owned fact => bounds.AllowsHandle fact.handle ∧ fact.raw ∈ bounds.values
  | .forward id => ∃ message ∈ known, message.id = id

omit [Fintype Player] in
theorem allowsCertificate_mono
    {first second : List (Message Player (EnvelopeContent graph))}
    (included : first ⊆ second) (request : CertificateRequest graph)
    (allowed : bounds.AllowsCertificate first request) : bounds.AllowsCertificate second
      request := by
  cases request with
  | none | owned => exact allowed
  | forward id =>
      obtain ⟨message, member, same⟩ := allowed
      exact ⟨message, included member, same⟩

def facts : Finset (OpeningCertificate graph) := by
  classical
  exact (bounds.handles ×ˢ bounds.values).image (fun pair => ⟨pair.1, pair.2⟩)

theorem facts_mem (fact : OpeningCertificate graph) :
    fact ∈ bounds.facts ↔ bounds.AllowsHandle fact.handle ∧ fact.raw ∈ bounds.values := by
  classical
  rcases fact with ⟨handle, raw⟩
  simp [facts, handles_mem]

def requests (known : List (Message Player (EnvelopeContent graph))) :
    Finset (CertificateRequest graph) := by
  classical
  exact insert .none ((bounds.facts.image CertificateRequest.owned) ∪
    (known.map (fun message => CertificateRequest.forward message.id)).toFinset)

theorem requests_mem (known : List (Message Player (EnvelopeContent graph)))
    (request : CertificateRequest graph) :
    request ∈ bounds.requests known ↔ bounds.AllowsCertificate known request := by
  classical
  cases request <;> simp [requests, facts_mem, AllowsCertificate, eq_comm]

def submissions (known : List (Message Player (EnvelopeContent graph))) :
    Finset (Submission graph) := by
  classical
  exact (bounds.preparedPackets ×ˢ bounds.requests known).image (fun pair => ⟨pair.1, pair.2⟩)

theorem submissions_mem (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) :
    submission ∈ bounds.submissions known ↔
      (bounds.AllowsPacket submission.prepared.packet ∧ bounds.AllowsOpening
        submission.prepared.opening) ∧ bounds.AllowsCertificate known submission.certificate := by
  classical
  rcases submission with ⟨call, evidence⟩
  simp [submissions, preparedPackets_mem, requests_mem]

variable [DecidableEq Player]

omit [Fintype Player] in
theorem normalize_certificate_mem (who : Player)
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L))
    (known : List (Message Player (EnvelopeContent graph)))
    (request : CertificateRequest graph) (member : bounds.AllowsCertificate known request) :
    bounds.AllowsCertificate known (request.normalize who candidates known) := by
  classical
  unfold CertificateRequest.normalize
  cases resolved : request.resolve who candidates known with
  | none => trivial
  | some fact =>
      cases selected : CertificateRequest.forwardingPacket known fact with
      | some message =>
          simp only [CertificateRequest.canonical, selected, AllowsCertificate]
          exact ⟨message, CertificateRequest.forwardingPacket_mem known fact message selected, rfl⟩
      | none =>
          have original := (CertificateRequest.resolve_owned_of_no_forward who candidates known
            request fact resolved selected).1
          simpa only [CertificateRequest.canonical, selected, ← original] using member

theorem normalize_submission_mem (who : Player) (view : PlayerView graph)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) (member : submission ∈ bounds.submissions known) :
    submission.normalizeReactive who view known ∈ bounds.submissions known := by
  rw [submissions_mem] at member ⊢
  exact ⟨(bounds.preparedPackets_mem _).mp (bounds.normalize_packet_mem who view submission.prepared
    ((bounds.preparedPackets_mem _).mpr member.1)), bounds.normalize_certificate_mem who
      (submission.prepared.candidateAfter who view.candidates) known _ member.2⟩

def rawMenu (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).ResponseMenu :=
  ReactiveApplication.ResponseMenu.fromSubmissions (fun _ past view =>
    bounds.submissions (ReactiveApplication.ResponseMenu.knownPackets past view))

def menu (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).ResponseMenu :=
  (reactiveNormalization deadlines leaks).menu (bounds.rawMenu deadlines leaks)

theorem rawMenu_closed (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action)
    (member : response ∈ (bounds.rawMenu deadlines leaks).actions who past view) :
    (reactiveNormalization deadlines leaks).action who past view response ∈
      (bounds.rawMenu deadlines leaks).actions who past view := by
  classical
  rw [rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem] at member ⊢
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => trivial
  | some submission => exact bounds.normalize_submission_mem who view.application _ _ member

/-- Every complete effective response is a bounded raw response. The normal
form changes only private representations and remains within the same bounds. -/
theorem menu_in_raw (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (bounds.menu deadlines leaks).IncludedIn (bounds.rawMenu deadlines leaks) := by
  intro who past view response member
  obtain ⟨original, allowed, normal⟩ := (reactiveNormalization deadlines leaks).menu_mem
    (bounds.rawMenu deadlines leaks) who past view response |>.mp member
  rw [← normal]
  exact bounds.rawMenu_closed deadlines leaks who past view original allowed

/-- Exact completeness: every bounded normal response is admitted, including
all packet errors; every admitted response is bounded and normal. -/
theorem menu_mem (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action) :
    response ∈ (bounds.menu deadlines leaks).actions who past view ↔
      (match response.transmission with
      | none => True
      | some submission =>
          (bounds.AllowsPacket submission.prepared.packet ∧
            bounds.AllowsOpening submission.prepared.opening) ∧
            bounds.AllowsCertificate (ReactiveApplication.ResponseMenu.knownPackets past view)
              submission.certificate) ∧
      (reactiveNormalization deadlines leaks).action who past view response = response := by
  rw [menu, ReactiveApplication.SubmissionNormalization.menu_mem_iff_of_closed
    _ _ _ _ _ (bounds.rawMenu_closed deadlines leaks who past view), rawMenu,
    ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  cases response.transmission with
  | none => rfl
  | some submission => exact and_congr_left fun _ => bounds.submissions_mem _ submission

end MessageBounds
end Vegas.Ledger
