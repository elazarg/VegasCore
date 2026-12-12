module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.EffectiveOpening

@[expose] public section

/-! # Publication policies that follow the acceptance test -/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- An active owner opens a publication exactly when it would be accepted at the current store. -/
def OpensAcceptedPublications (reference : graph.BehavioralProfile) : Prop :=
  ∀ (config : graph.Config) (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (outputEq : graph.outputLayout event = .publication payload)
    (codeEq : cast (congrArg (EventCode graph.layout) outputEq) (graph.nodes event) =
      .resolve owner payload binding checks),
    nodeView graph event = .resolve owner payload binding checks outputEq codeEq →
    ∀ (actor : graph.actor? event = some owner)
      (active : owner ∉ (graph.playerObserve owner config).defaulted),
      reference owner event actor (graph.playerObserve owner config) active =
        PMF.pure (cast (congrArg EventField.Action outputEq.symm)
          (openingAccepted event config.store))

/-- Effective opening satisfies the full-store acceptance test using the owner's observation. -/
theorem effectiveOpening_opensAccepted (base : graph.BehavioralProfile) :
    OpensAcceptedPublications (effectiveOpening base) := by
  intro config event owner payload binding checks outputEq codeEq node actor active
  rw [effectiveOpening_of_resolve base node actor]
  change PMF.pure (cast _ (openingAccepted event (graph.playerStore owner config.store))) = _
  rw [openingAccepted_playerStore event actor]

end Vegas.EventGraphRuntime
