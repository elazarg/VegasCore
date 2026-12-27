module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Client.Turn
public import Vegas.Game.Ledger.Basic
public import Vegas.Game.Ledger.Payoffs
public import Interaction.ReactivePolicyMixture
public import Interaction.ReactiveRecovery
public import Interaction.ReactiveRoundReachability
public import Interaction.ScheduledOpening

@[expose] public section

/-! # Turn-counted prescribed policy for every builder

An owner's opportunities at its event are its turns: responses whose view had
the event as the player's own turn. A turn timing chooses, for each owned
event, the turn index at which the owner makes its source decision; every
other response is silent. The index is read from actual own recall, so the
policy needs no roster or builder cursor.

The source decision is the canonical one: a binding is submitted at the slot
the audit expects, and no fresh call is made once a packet included within the
inclusion bound `bound event` would miss the event's deadline.

Deciding at the first turn is the limiting policy. Fully mixed approximants
defer the decision with a small total weight, uniformly over later turns. A
later turn need not occur under an arbitrary builder, so the deferral weight
is the error by which an approximant may miss the source decision
(`Vegas.Ledger.TurnTiming.deferral`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

section Configured

variable (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

/-- The turn-counted prescribed policy of the compiled source profile. -/
def compiledTurnPolicy (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) : (ledgerApplication setup deps duration leaks).Policy :=
  turnPolicy (ledgerTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

/-- **The client policy** of the compiled source profile. -/
def compiledClient (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) : (ledgerApplication setup deps duration leaks).Policy :=
  clientPolicy (ledgerTimeouts setup deps duration) leaks bound turns timing
    (compileEventProfile setup.program profile) who

end Configured

section ClientRuns

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}

/-- Completing clients after their own off-policy responses preserves their run law. -/
theorem compiledClient_roundsFrom
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (count : Nat) :
    (ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps)
      builder (compiledClient setup deps duration leaks bound turns timing profile) count =
      (ledgerApplication setup deps duration leaks).roundsFrom
        (ledgerInitialDistribution setup deps)
        builder (compiledTurnPolicy setup deps duration leaks bound turns timing profile)
        count :=
  Ledger.clientPolicy_roundsFrom (ledgerTimeouts setup deps duration) leaks
    (ledgerInitialDistribution setup deps) builder bound turns timing
    (compileEventProfile setup.program profile) count

/-- Against a unilateral deviation, completing the other clients preserves the run law. -/
theorem compiledClient_deviation_roundsFrom
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) (alternative : (ledgerApplication setup deps duration leaks).Policy)
    (count : Nat) :
    (ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps)
      builder (Function.update
        (compiledClient setup deps duration leaks bound turns timing profile)
        who alternative) count =
      (ledgerApplication setup deps duration leaks).roundsFrom
        (ledgerInitialDistribution setup deps)
        builder (Function.update
          (compiledTurnPolicy setup deps duration leaks bound turns timing profile)
          who alternative) count := by
  let players := Function.update
    (compiledTurnPolicy setup deps duration leaks bound turns timing profile) who alternative
  have shape : Function.update
      (compiledClient setup deps duration leaks bound turns timing profile) who alternative =
      fun player => if player ≠ who then (players player).recover
        (ledgerApplication setup deps duration leaks).silentPolicy else players player := by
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
    (fun _ => (ledgerApplication setup deps duration leaks).silentPolicy) builder count
    (ReactiveApplication.Execution.initial (ledgerApplication setup deps duration leaks) state)
      (fun _ _ => .nil)

end ClientRuns

/-- The first-turn clients of a source profile have, through the supplied reader,
the complete terminal configuration law of the profile's source run. -/
def FirstTurnReadoutAgreement (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (reader : (ledgerApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (horizon : Nat) (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (profile : BehavioralProfile setup.program) : Prop :=
  ((ledgerApplication setup deps duration leaks).roundsFrom (ledgerInitialDistribution setup deps)
    builder (compiledTurnPolicy setup deps duration leaks bound turns
      firstTurnTiming profile) horizon).map
      (fun execution => reader ((ledgerApplication setup deps duration leaks).finished
        execution)) =
    (setup.run profile).map some

/-- The first-turn clients of a source profile have the complete terminal
configuration law of the profile's source run. -/
def FirstTurnSourceAgreement (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (horizon : Nat) (builder : (ledgerApplication setup deps duration leaks).Builder)
    (bound : (compiledGraph setup deps).EventId → Nat) (turns : Nat)
    (profile : BehavioralProfile setup.program) : Prop :=
  ((ledgerApplication setup deps duration leaks).roundsFrom (ledgerInitialDistribution setup deps)
    builder (compiledTurnPolicy setup deps duration leaks bound turns
      firstTurnTiming profile) horizon).map
      (fun execution => ledgerReadout setup deps duration leaks
        ((ledgerApplication setup deps duration leaks).finished execution)) =
    (setup.run profile).map some

variable (setup : Setup (Player := Player) (L := L))
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

section FirstTurn

variable {setup leaks}

end FirstTurn

end Generic

end Vegas

namespace Vegas

open SourceProgram EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}

end Vegas
