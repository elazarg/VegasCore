module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.TurnClient
public import Vegas.Game.RevealService
public import Vegas.Pending.TurnClientRecovery
public import Vegas.Game.RevealServicePayoffs
public import Interaction.ReactivePolicyMixture
public import Interaction.ReactiveRecovery
public import Interaction.ReactiveRoundReachability
public import Interaction.ScheduledOpening

@[expose] public section

/-! # Turn-counted prescribed policy for every scheduler

An owner's opportunities at its event are its turns: responses whose view had
the event as the player's own turn. A turn timing chooses, for each owned
event, the turn index at which the owner makes its source decision; every
other response is silent. The index is read from actual own recall, so the
policy needs no roster or scheduler cursor.

The source decision is the canonical one: a binding is submitted at the slot
the audit expects, and no fresh call is made once a packet included within the
inclusion bound `bound event` would miss the event's deadline.

Deciding at the first turn is the limiting policy. Fully mixed approximants
defer the decision with a small total weight, uniformly over later turns. A
later turn need not occur under an arbitrary scheduler, so the deferral weight
is the error by which an approximant may miss the source decision
(`Vegas.EventGraphRuntime.TurnTiming.deferral`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

/-- The turn-counted prescribed policy of the compiled source profile. -/
def serviceTurnPolicy (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) : (serviceApplication setup deps duration leaks).Policy :=
  turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

/-- **The client policy** of the compiled source profile. -/
def serviceClientPolicy (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) : (serviceApplication setup deps duration leaks).Policy :=
  clientPolicy (serviceTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

end Configured

section ClientRuns

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- Completing clients after their own off-policy responses preserves their run law. -/
theorem sourceServiceClientPolicy_roundsFrom
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (count : Nat) :
    (serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps)
      scheduler (serviceClientPolicy setup deps duration leaks bound turns timing profile) count =
      (serviceApplication setup deps duration leaks).roundsFrom
        (serviceInitialDistribution setup deps)
        scheduler (serviceTurnPolicy setup deps duration leaks bound turns timing profile)
        count :=
  EventGraphRuntime.clientPolicy_roundsFrom (serviceTimeouts setup deps duration) leaks
    (serviceInitialDistribution setup deps) scheduler bound turns timing
    (compileEventProfile setup.program profile) count

/-- Against a unilateral deviation, completing the other clients preserves the run law. -/
theorem sourceServiceClientPolicy_deviation_roundsFrom
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) (alternative : (serviceApplication setup deps duration leaks).Policy)
    (count : Nat) :
    (serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps)
      scheduler (Function.update
        (serviceClientPolicy setup deps duration leaks bound turns timing profile)
        who alternative) count =
      (serviceApplication setup deps duration leaks).roundsFrom
        (serviceInitialDistribution setup deps)
        scheduler (Function.update
          (serviceTurnPolicy setup deps duration leaks bound turns timing profile)
          who alternative) count := by
  let players := Function.update
    (serviceTurnPolicy setup deps duration leaks bound turns timing profile) who alternative
  have shape : Function.update
      (serviceClientPolicy setup deps duration leaks bound turns timing profile) who alternative =
      fun player => if player ≠ who then (players player).recover
        (serviceApplication setup deps duration leaks).silentPolicy else players player := by
    funext player
    by_cases same : player = who
    · subst player
      simp only [players, Function.update_self, ne_eq, not_true_eq_false, ↓reduceIte]
    · simp only [players, Function.update_of_ne same, ne_eq, same, not_false_eq_true, ↓reduceIte]
      rfl
  unfold ReactiveApplication.roundsFrom
  rw [shape]
  congr 1
  funext state
  exact ReactiveApplication.Policy.recoverWhere_runRounds players (fun player => player ≠ who)
    (fun _ => (serviceApplication setup deps duration leaks).silentPolicy) scheduler count
    (ReactiveApplication.Execution.initial (serviceApplication setup deps duration leaks) state)
      (fun _ _ => .nil)

end ClientRuns

/-- The first-turn clients of a source profile have, through the supplied reader,
the complete terminal configuration law of the profile's source run. -/
def FirstTurnReadoutAgreement (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (reader : (serviceApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (horizon : Nat) (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (profile : BehavioralProfile setup.program) : Prop :=
  ((serviceApplication setup deps duration leaks).roundsFrom (serviceInitialDistribution setup deps)
    scheduler (serviceTurnPolicy setup deps duration leaks bound turns
      firstTurnTiming profile) horizon).map
      (fun execution => reader ((serviceApplication setup deps duration leaks).finished
        execution)) =
    (setup.run profile).map some

/-- The first-turn clients of a source profile have the complete terminal
configuration law of the profile's source run. -/
def FirstTurnSourceAgreement (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (horizon : Nat) (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (profile : BehavioralProfile setup.program) : Prop :=
  ((serviceApplication setup deps duration leaks).roundsFrom (serviceInitialDistribution setup deps)
    scheduler (serviceTurnPolicy setup deps duration leaks bound turns
      firstTurnTiming profile) horizon).map
      (fun execution => serviceSourceReadout setup deps duration leaks
        ((serviceApplication setup deps duration leaks).finished execution)) =
    (setup.run profile).map some

variable (setup : Setup (Player := Player) (L := L))
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

section FirstTurn

variable {setup leaks}

end FirstTurn

end Generic

end Vegas

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

end Vegas
