module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PublicFailureEvidence
public import Interaction.ReactiveHistory

@[expose] public section

/-! # Native failure persistence and receipt provenance -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

/-- Every application operation preserves prior public default membership. -/
theorem reactiveApplication_defaulted_monotone :
    ((reactiveApplication timeouts) leaks).StepRelation
      (fun before after => before.config.defaulted ⊆ after.config.defaulted) where
  refl := fun _ => Finset.Subset.refl _
  submit := fun state who submission => CompletionStep.defaulted_mono_path
    ((reactiveApplication_completionPath timeouts leaks).submit state who submission)
  handle := fun state message next accepted => CompletionStep.defaulted_mono_path
    ((reactiveApplication_completionPath timeouts leaks).handle state message next accepted)
  environment := fun state command next reached => CompletionStep.defaulted_mono_path
    ((reactiveApplication_completionPath timeouts leaks).environment state command next reached)

/-- If a native transition ends without defaults, its predecessor also has none.
No initialization or receipt assumption is needed for this monotonicity fact. -/
theorem native_clear_before_transition (initial : PMF (State graph))
    (horizon : Nat) (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)
    {before after : ((reactiveApplication timeouts) leaks).ProtocolState}
    (joint : Player → Option ((reactiveApplication timeouts) leaks).Action)
    (realized : after ∈ (((reactiveApplication timeouts) leaks).transition initial horizon scheduler
      before joint).support)
    (clear : ∀ current, after = some current →
      current.execution.application.config.defaulted = ∅) :
    ∀ current, before = some current → current.execution.application.config.defaulted = ∅ := by
  cases before with
  | none => intro current impossible; cases impossible
  | some current =>
    intro found same
    cases Option.some.inj same
    obtain ⟨next, nextEq, _recall⟩ :=
      ((reactiveApplication timeouts) leaks).transition_recall_prefix initial horizon scheduler
        current after joint realized
    have persists := (reactiveApplication_defaulted_monotone timeouts leaks).transition initial
      horizon scheduler current next joint (nextEq ▸ realized)
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro who member
    have remaining := persists member
    rw [clear next nextEq] at remaining
    exact Finset.notMem_empty _ remaining

end Vegas.EventGraphRuntime
