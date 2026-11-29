module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OrderedLedgerTransport
public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation

@[expose] public section

/-! # Publication requirements for ordered ledger targets -/

noncomputable section

namespace VegasExperiments.OrderedLedgerTransport

open Interaction GameTheory GameTheory.Math.Probability

variable {Principal Payload : Type} [DecidableEq Principal]

/-- Suppose a contract can realize the required outcome only by publishing
some qualifying envelope. If every candidate client policy can run into a
history in which every qualifying envelope misses every usable cutoff, any
compilation into that interface fails to implement the exact law. Qualifying
identities may depend on the candidate's actual sequence of requests. -/
theorem no_exact_implementation_of_missed_cutoffs {Clients Outcome : Type*}
    (builders : Principal → BuilderPolicy Principal Payload)
    (initial : MessagePool Principal Payload)
    (orders : Clients → PMF (List (LedgerEvent Principal Payload)))
    (readout : MessagePool Principal Payload → Outcome) (intended : PMF Outcome)
    (qualifies : List (LedgerEvent Principal Payload) → MessageId Principal → Prop)
    (requiresPublication : ∀ clients events, events ∈ (orders clients).support →
      readout (run builders initial events) ∈ intended.support →
      ∃ id, qualifies events id ∧ id ∈ (run builders initial events).ledger.map Message.id)
    (unavoidable : ∀ clients, ∃ events ∈ (orders clients).support,
      ∀ id, qualifies events id →
        id ∉ initial.ledger.map Message.id ∧ MissesCutoffs builders id initial events) :
    ¬ ∃ clients, (orders clients).map (fun events => readout (run builders initial events)) =
      intended := by
  apply no_exact_readout_of_unavoidable_failure
  intro clients
  obtain ⟨events, possible, misses⟩ := unavoidable clients
  refine ⟨events, possible, fun successful => ?_⟩
  obtain ⟨id, qualifying, published⟩ := requiresPublication clients events possible successful
  obtain ⟨unpublished, missed⟩ := misses id qualifying
  exact MissesCutoffs.no_publication builders missed unpublished published

end VegasExperiments.OrderedLedgerTransport
