module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Policy.ScheduledOpening
public import Vegas.Ledger.Response.Decision
public import GameTheory.Math.Probability.ConditionalObservation
public import GameTheory.Math.Probability.ExpectationConditioning

@[expose] public section

/-! # Coupling scheduled openings through a finite observation window

The window uses the existing player instructions and passive sampler. The
current owner may emit its canonical opening at one selected response count;
other responses are silent. Pending observations are retained. Equal auxiliary
starts can be coupled without assuming the sampler ignores message identity.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

def windowOpening (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (event : graph.EventId) (candidate : Handle graph) (raw : Raw L) :
    (reactiveApplication deadlines leaks).Action :=
  ⟨some (attemptSubmission (.opening event candidate raw))⟩

theorem windowOpening_packet (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (owner : Player) (event : graph.EventId) (candidate : Handle graph) (raw : Raw L)
    (state : State graph) (known : List (Message Player (EnvelopeContent graph)))
    (owned : candidate.1 = owner) (valid : state.candidates.lookup candidate = .openable raw) :
    (reactiveApplication deadlines leaks).packet state owner known
      (attemptSubmission (.opening event candidate raw)) =
        ⟨.opening event candidate raw, some ⟨candidate, raw⟩,
          state.publicView.credentialFor (.opening event candidate raw)⟩ := by
  have verified : state.candidates.verify candidate raw = true :=
    (CommitmentCandidates.verify_eq_true_iff _ _ _).mpr valid
  simp only [reactiveApplication, attemptSubmission, Submission.emit,
    owned, verified, and_self, ↓reduceIte]

end Vegas.Ledger
