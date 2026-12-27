module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.TimingCoupling
public import Vegas.Game.SourceServiceTurnPolicy

@[expose] public section

/-! # Turn timings cost at most their deferral weight, in every dependency choice

A turn-counted client draws, for each of its owned events, the turn index at
which it makes its source decision. From initialization, where no player has
recorded anything, the client is the mixture over that index of the clients
whose timing fixes it (`Vegas.turnPolicy_eq_timingMixture`): the
index only changes responses at the owner's turns at the event. Fixing one
event's index at the first turn therefore moves the law of every run by at most
the event's deferral weight, and fixing all of them moves it by at most the
product deferral error. This holds for every scheduler, every initial law, every
dependency choice and deadline, and whatever policies some players follow
instead of their clients (`Vegas.overriddenTurnProfile_roundsFrom_bind_within`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- The turn-counted clients of a profile, with one player replaced. -/
abbrev deviatedTurnProfile (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (who : Player) (alternative : (serviceApplication setup deps duration leaks).Policy) :
    Player → (serviceApplication setup deps duration leaks).Policy :=
  Function.update (serviceTurnPolicy setup deps duration leaks bound turns timing profile) who
    alternative

local notation "graphClients" => turnPolicy (serviceTimeouts setup deps duration) leaks
local notation "graphFamily" => turnFamily (serviceTimeouts setup deps duration) leaks

end Vegas
