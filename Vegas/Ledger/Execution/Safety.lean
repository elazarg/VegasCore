module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Contract.CommitmentBinding

@[expose] public section

/-! # Binding under arbitrary reactive continuations

Every player response and builder step retains every fixed candidate meaning.
The statements cover arbitrary policies and raw protocol states; no builder,
honesty, or eventual inclusion assumption is needed.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

theorem reactive_respond_candidate_fixed (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (action : (reactiveApplication deadlines leaks).Action) (candidate : Handle graph)
    (fixed : execution.application.candidates.lookup candidate ≠ .fresh) :
    (execution.respond (reactiveApplication deadlines leaks) who
      action).application.candidates.lookup
      candidate = execution.application.candidates.lookup candidate := by
  rcases action with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some submission =>
      have registered : (submission.prepared.register execution.application who).candidates.lookup
          candidate = execution.application.candidates.lookup candidate := by
        rw [submission.prepared.register_eq]
        cases submission.prepared.registrationCommand who with
        | none => rfl
        | some command => exact privateStep_lookup_of_not_fresh _ who command candidate fixed
      exact (submitStep_lookup_of_not_fresh _ who submission.prepared.packet candidate
        (by rwa [registered])).trans registered

end Vegas.Ledger
