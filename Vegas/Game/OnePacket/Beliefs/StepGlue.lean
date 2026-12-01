module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.Factorization

@[expose] public section

/-! # Response steps of the one-packet game

A step of the one-packet game from a state where a player is activated is that
player's response (`Vegas.onePacket_response_step`): its legal choice is a
response the one-packet menu offers at its recall and view, the next execution
is the response applied, and the player's information is its recall and view.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **A response step.** A step of the one-packet game from a state where a
player is activated is its response: the legal choice is a response the
one-packet menu offers at its recall and view, the next execution is that
response applied, and the player's information is its recall and view. -/
theorem onePacket_response_step {before after : (application setup timeouts leaks).ProtocolState}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace before)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal before joint)
    (realized : after ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step
      before
      ⟨joint, legal⟩).support) (control next : (application setup timeouts leaks).Control)
    (initialized : before = some control) (reached : after = some next) {actor : Player}
    (acting : control.actor = some actor) :
    ∃ response, joint actor = some response ∧
      response ∈ bounds.onePacketActions timeouts leaks actor
        (control.execution.logs actor)
        (control.execution.observe (application setup timeouts leaks) actor) ∧
      next.execution = control.execution.respond (application setup timeouts leaks) actor response ∧
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf actor prior =
        some (control.execution.logs actor,
          control.execution.observe (application setup timeouts leaks) actor) := by
  subst initialized reached
  have localLegal := legal.2 actor
  cases chosen : joint actor with
  | none =>
      rw [chosen] at localLegal
      exact (localLegal acting).elim
  | some response =>
      rw [chosen] at localLegal
      refine ⟨response, rfl, localLegal.2, ?_, ?_⟩
      · change some next ∈ ((application setup timeouts leaks).transition
          (initialDistribution setup) horizon
          scheduler (some control) joint).support at realized
        rw [transition_respond (timeouts := timeouts) control acting joint] at realized
        have same := Option.some.inj ((PMF.mem_support_pure_iff _ _).mp realized)
        rw [same, chosen]
        rfl
      · change ((bounds.onePacketMenu timeouts leaks).signals (initialDistribution setup) horizon
          scheduler).infoOf actor prior = _
        rw [ReactiveApplication.ResponseMenu.info]
        change (if control.actor = some actor then some _ else none) = _
        rw [ite_eq_left acting]

end Vegas
