module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceFirstTurnMixture
public import Vegas.Game.SourceServiceFacts
public import Vegas.Game.SourceServiceCompletion
public import Vegas.Pending.ReactiveAcceptedOutput
public import Vegas.Pending.TurnSubmissionDiscipline

@[expose] public section

/-! # Fresh submissions only at the author's own turn

The prescribed responses submit fresh packets only for the event that is the
responding player's own turn: the source decision is compiled at that event,
and every other response is silent. This is a property of play on the support
of the turn-counted policy, trembles included, and of the policies deciding
one fixed action at the first turn (`Vegas.SubmitsAtTurn`).

Every scheduler activation is answered within its round, so a player's recall
contains a response for every activation the environment recorded, at the same
public view (`Vegas.ActivationsAnswered`). Both facts hold along rounds of any
such players under every scheduler.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- A policy submits fresh packets only for the event that is its player's
own turn. -/
abbrev SubmitsAtTurn (policy : (serviceApplication setup deps duration leaks).Policy)
    (who : Player) :
    Prop := EventGraphRuntime.SubmitsAtTurn (serviceTimeouts setup deps duration) leaks policy who

theorem sourceServiceTurnPolicy_submitsAtTurn_reference (bound :
    (serviceGraph setup deps).EventId → Nat)
    (turns : Nat) (timing : TurnTiming setup turns deps)
    (reference : (serviceGraph setup deps).BehavioralProfile) (who : Player) :
    SubmitsAtTurn setup leaks
        (turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing reference who)
      who :=
  EventGraphRuntime.turnPolicy_submitsAtTurn (serviceTimeouts setup deps duration) leaks
    bound turns timing reference who

theorem sourceServiceTurnPolicy_submitsAtTurn (bound : (serviceGraph setup deps).EventId → Nat)
    (turns : Nat) (timing : TurnTiming setup turns deps)
    (profile : BehavioralProfile setup.program) (who : Player) :
    SubmitsAtTurn setup leaks
        (serviceTurnPolicy setup deps duration leaks bound turns timing profile who)
      who := by
  apply sourceServiceTurnPolicy_submitsAtTurn_reference (deps := deps) (duration := duration)
    (reference := compileEventProfile setup.program profile)

/-- Every initialized round preserves one player's submission discipline,
independently of the other players and the initial native law. -/
theorem SubmitsAtTurn.roundsFrom
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {players : Player → (serviceApplication setup deps duration leaks).Policy} {who : Player}
    (atTurn : SubmitsAtTurn setup leaks (players who) who)
    (initial : PMF (serviceApplication setup deps duration leaks).State) :
    ∀ (count : Nat) (execution : (serviceApplication setup deps duration leaks).Execution),
      execution ∈ ((serviceApplication setup deps duration leaks).roundsFrom initial
        scheduler players count).support → OwnSubmissionsAtTurn
          (serviceTimeouts setup deps duration) leaks execution who :=
  EventGraphRuntime.SubmitsAtTurn.roundsFrom (serviceTimeouts setup deps duration) leaks
    atTurn initial

end Vegas
