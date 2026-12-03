module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Compile.EventGraphHistory
public import Vegas.EventGraph.SequentialDistribution
public import Vegas.Pending.ReactivePolicy
public import Vegas.Pending.TurnClient
public import Vegas.Pending.ReactiveSubmissionRecall
public import Vegas.Compile.EventGraphPolicyDistribution
public import Vegas.Game.SourceServiceFacts
public import GameTheoryExtensions.Math.Probability.Support

@[expose] public section

/-! # Source decisions at the audit's canonical slot

At an owned turn, the reference policy is silent after public default.
An active player samples the compiled callback on its graph observation
and realizes the chosen action through the canonical service decision
(`Vegas.sourceServiceCanonicalPolicy_at_event_reference`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

end Configured

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- At an owned turn, the total client is silent after public default and
otherwise realizes the active compiled callback. -/
theorem sourceServiceCanonicalPolicy_at_event_reference (reference :
    (serviceGraph setup deps).BehavioralProfile)
    (who : Player) (execution : (serviceApplication setup deps duration leaks).Execution)
    (event : (serviceGraph setup deps).EventId)
    (selected : execution.application.publicView.ownTurn? who = some event)
    (owned : (serviceGraph setup deps).actor? event = some who) :
    referencePolicy (serviceTimeouts setup deps duration) leaks reference who (execution.logs who)
        (execution.observe (serviceApplication setup deps duration leaks) who) =
      if inactive : who ∈ execution.application.config.defaulted then PMF.pure ⟨none⟩ else
        (reference who event owned
          (id
            ((serviceGraph setup deps).playerObserve who execution.application.config))
          inactive).map
          ((canonicalServiceDecision (serviceTimeouts setup deps duration)) leaks who
            (execution.logs who)
            (execution.observe (serviceApplication setup deps duration leaks) who) event) := by
  unfold EventGraphRuntime.referencePolicy
  rw [dite_eq_left
          (show (execution.observe (serviceApplication setup deps duration leaks)
          who).application.who = who from rfl)]
  have turn :
      (execution.observe (serviceApplication setup deps duration leaks)
          who).application.publicView.ownTurn? who = some event := selected
  rw [turn]
  simp only [dite_eq_left owned]
  rfl

end Generic

end Vegas
