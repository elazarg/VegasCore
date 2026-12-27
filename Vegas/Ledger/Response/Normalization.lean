module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Response.CertificateNormalization
public import Interaction.Alias.Normalization

@[expose] public section

/-! # Semantic normal forms of event submissions

Opening material has an effect only when a submission fixes a fresh owned
prepared handle. Other opening material is a private representation artifact.
Successful certificate requests use the same representative exactly when they
issue the same certificate, whether by ownership or a known forwarding reference.
Normalization preserves the entire public packet, including malformed contents,
and changes no application or network effect. It uses only the sender's view.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type}
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def openingEffective (who : Player) (view : PlayerView graph) : Packet graph → Prop
  | .commitment _ (owner, .prepared serial) =>
      owner = who ∧ view.candidates (.prepared serial) = .fresh
  | _ => False

open Classical in
def PreparedPacket.normalizeReactive (who : Player) (view : PlayerView graph)
    (submission : PreparedPacket graph) : PreparedPacket graph :=
  ⟨submission.packet, if openingEffective who view submission.packet then submission.opening
    else none⟩

theorem PreparedPacket.normalizeReactive_packet (who : Player) (view : PlayerView graph)
    (submission : PreparedPacket graph) :
    (submission.normalizeReactive who view).packet = submission.packet := rfl

theorem PreparedPacket.normalizeReactive_idempotent (who : Player) (view : PlayerView graph)
    (submission : PreparedPacket graph) :
    (submission.normalizeReactive who view).normalizeReactive who view =
      submission.normalizeReactive who view := by
  classical
  simp only [normalizeReactive]
  split <;> rfl

theorem PreparedPacket.normalizeReactive_none (who : Player) (view : PlayerView graph)
    (packet : Packet graph) :
    (⟨packet, none⟩ : PreparedPacket graph).normalizeReactive who view = ⟨packet, none⟩ := by
  simp only [normalizeReactive, ite_self]

variable [DecidableEq Player]

theorem PreparedPacket.candidateAfter_opening (who : Player) (event : graph.EventId)
    (handle : Handle graph) (raw : Raw L) (material : Option (Raw L))
    (candidates : CandidateSlot graph → CommitmentCandidate (Raw L)) :
    (⟨.opening event handle raw, material⟩ : PreparedPacket graph).candidateAfter who candidates =
      candidates := by
  funext slot
  rfl

theorem PreparedPacket.normalizeReactive_candidateAfter (who : Player)
    (view : PlayerView graph) (submission : PreparedPacket graph)
    (slot : CandidateSlot graph) :
    (submission.normalizeReactive who view).candidateAfter who view.candidates slot =
      submission.candidateAfter who view.candidates slot := by
  classical
  rcases submission with ⟨packet, material⟩
  cases packet with
  | commitment event candidate =>
      rcases candidate with ⟨owner, selected⟩
      cases selected with
      | initial input =>
          simp only [normalizeReactive, openingEffective, ↓reduceIte, candidateAfter]
      | prepared serial =>
          by_cases owned : owner = who
          · subst owner
            by_cases fresh : view.candidates (.prepared serial) = .fresh
            · simp [normalizeReactive, openingEffective, fresh]
            · by_cases same : slot = .prepared serial
              · subst slot
                cases meaning : view.candidates (.prepared serial) <;>
                  simp_all [normalizeReactive, openingEffective, candidateAfter]
              · simp [normalizeReactive, openingEffective, fresh, candidateAfter, same]
          · simp [normalizeReactive, openingEffective, owned, candidateAfter]
  | opening | malformed => rfl

theorem PreparedPacket.normalizeReactive_register (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) (who : Player)
    (state : State graph) (submission : PreparedPacket graph) :
    (submission.normalizeReactive who
        ((reactiveApplication deadlines leaks).observePlayer state who)).register state who =
      submission.register state who := by
  classical
  rcases submission with ⟨packet, material⟩
  cases packet with
  | commitment event candidate =>
      rcases candidate with ⟨owner, slot⟩
      cases slot with
      | initial index => simp [normalizeReactive, openingEffective, register]
      | prepared serial =>
          by_cases same : owner = who
          · subst owner
            by_cases fresh : state.candidates.lookup (who, .prepared serial) = .fresh
            · simp [normalizeReactive, openingEffective, reactiveApplication, State.playerView,
                fresh]
            · cases material with
              | none =>
                  simp [normalizeReactive, openingEffective, reactiveApplication,
                    State.playerView, fresh]
              | some raw =>
                  simp [normalizeReactive, openingEffective, reactiveApplication,
                    State.playerView, fresh, register,
                    state.candidates.prepare_eq_self_of_not_fresh who (.prepared serial) raw fresh]
          · cases material <;> simp [normalizeReactive, openingEffective, register, same]
  | opening event candidate raw | malformed raw =>
      cases material <;> simp [normalizeReactive, openingEffective, register]

def Submission.normalizeReactive (who : Player) (view : PlayerView graph)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) : Submission graph :=
  ⟨submission.prepared.normalizeReactive who view,
    submission.certificate.normalize who (submission.prepared.candidateAfter
      who view.candidates) known⟩

theorem Submission.normalizeReactive_idempotent
    (who : Player) (view : PlayerView graph)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) :
    (submission.normalizeReactive who view known).normalizeReactive who view known =
      submission.normalizeReactive who view known := by
  have candidates : (submission.prepared.normalizeReactive who view).candidateAfter
      who view.candidates = submission.prepared.candidateAfter who view.candidates :=
    funext (PreparedPacket.normalizeReactive_candidateAfter who view submission.prepared)
  simp only [normalizeReactive, PreparedPacket.normalizeReactive_idempotent,
    candidates, CertificateRequest.normalize_idempotent]

theorem Submission.normalizeReactive_emit
    (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : State graph) (who : Player)
    (known : List (Message Player (EnvelopeContent graph)))
    (submission : Submission graph) :
    (submission.normalizeReactive who
      ((reactiveApplication deadlines leaks).observePlayer state who) known).emit
        (submitStep (submission.prepared.register state who) who submission.prepared.packet)
          who known =
      submission.emit
        (submitStep (submission.prepared.register state who) who submission.prepared.packet) who
        known := by
  have candidates := funext (submission.prepared.candidateAfter_eq who state)
  rw [emit_eq_resolve, emit_eq_resolve]
  simp only [normalizeReactive, PreparedPacket.normalizeReactive_packet]
  change EnvelopeContent.mk submission.prepared.packet
      (CertificateRequest.resolve who _ known (submission.certificate.normalize who
        (submission.prepared.candidateAfter who (fun slot => state.candidates.lookup (who, slot)))
          known)) _ = _
  rw [candidates, CertificateRequest.resolve_normalize]

def reactiveNormalization (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)) :
    (reactiveApplication deadlines leaks).SubmissionNormalization where
  normalize := Submission.normalizeReactive
  idempotent := Submission.normalizeReactive_idempotent
  packet := Submission.normalizeReactive_emit deadlines leaks
  submit state who known submission := by
    change submitStep _ who _ = submitStep _ who _
    dsimp only [Submission.normalizeReactive]
    rw [PreparedPacket.normalizeReactive_register, PreparedPacket.normalizeReactive_packet]

end Vegas.Ledger
