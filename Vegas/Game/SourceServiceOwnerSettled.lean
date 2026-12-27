module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.OwnerSettled
public import Vegas.Game.SourceServiceTurnPolicy

@[expose] public section

/-! # Settled packet soundness for one prescribed owner

Only the selected owner follows the turn-counted source policy. Every other
player may use arbitrary raw responses. Protected sole calls settle with the
content checked by the actual contract record, and their content persists
through later service steps. No watcher sampling or collection assumption is
used. Silent deferrals may still cause public binding omissions.
-/

noncomputable section

namespace Vegas

open SourceProgram
open GameTheory.Math.Probability GameTheory.Protocol Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- Owner-local verdict soundness at every supported completed scheduler round.
No assumption constrains another player's response policy. -/
theorem sourceServiceTurnPolicy_owner_settled
    (serial : (serviceGraph setup deps).ActorSerial) {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
        (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (who : Player)
    {turns : Nat} (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (follows : players who = serviceTurnPolicy setup deps duration leaks bound turns timing
        profile who)
    (count : Nat) (within : count ≤ horizon)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (reached : execution ∈
        ((serviceApplication setup deps duration leaks).roundsFrom
          (serviceInitialDistribution setup deps)
        scheduler players count).support) :
    ∀ record ∈ (serviceApplication setup deps duration leaks).executionTraffic execution,
      record.envelope.sender = who →
        ((settledRecord (serviceTimeouts setup deps duration)) leaks execution).permits
        record.envelope = true := by
  exact turnPolicy_owner_settled serial contract players who timing
    (compileEventProfile setup.program profile) follows count within execution reached

end Vegas
