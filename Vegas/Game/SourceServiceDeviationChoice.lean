module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.ObservationRecall
public import Vegas.Compile.EventGraphStep
public import Vegas.Game.RevealService
public import Vegas.Pending.ReactiveGraphSteps
public import Vegas.Pending.ExclusionCompletion
public import GameTheoryExtensions.Math.Probability.ObservedChoice
public import Interaction.ReactiveRawRoundTrace
public import Vegas.Pending.FocalTraffic
public import Vegas.Game.SourceServiceTurnPolicy
public import Vegas.Game.SourceServiceCompletion
public import Interaction.ReactiveMixtureRounds

@[expose] public section

/-! # Turns and readiness at a sole ready event -/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr}

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- While an event is ready alone, no player but its actor has a turn. -/
theorem ownTurn?_none_of_alone {event : (serviceGraph setup deps).EventId}
    (alone : ∀ (cut : (serviceGraph setup deps).order.Cut) other, cut.Ready event →
      cut.Ready other → other = event)
    (state : EventGraphRuntime.State (serviceGraph setup deps))
    (ready : state.config.cut.Ready event) (player : Player)
    (other : (serviceGraph setup deps).actor? event ≠ some player) :
    state.publicView.ownTurn? player = none := by
  cases turn : state.publicView.ownTurn? player with
  | none => rfl
  | some current =>
      obtain ⟨seen, owned⟩ := PublicView.ownTurn?_spec _ player current turn
      have same := alone _ current ready ((state.publicView_eventReady current).mp seen)
      subst same
      exact (other owned).elim

/-- Readiness at a pending event is preserved until that event completes. -/
theorem round_ready_of_pending
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {players : Player → (serviceApplication setup deps duration leaks).Policy}
    {event : (serviceGraph setup deps).EventId}
    (alone : ∀ (cut : (serviceGraph setup deps).order.Cut) other, cut.Ready event →
      cut.Ready other → other = event)
    {before after : (serviceApplication setup deps duration leaks).Execution}
    (ready : before.application.config.cut.Ready event)
    (reached : after ∈ ((serviceApplication setup deps duration leaks).round scheduler
      players before).support) (pending : event ∉ after.application.config.cut.completed) :
    after.application.config.cut.Ready event := by
  rw [reactive_round_config_eq_of_pending (serviceTimeouts setup deps duration) leaks scheduler
    players event before after (fun other otherReady => alone _ other ready otherReady)
    pending reached]
  exact ready

/-- Until the sole ready event of the deviator or of chance completes, the
reference clients of the other players remain silent. -/
theorem runUntil_reference_focal
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (timing : TurnTiming setup turns deps)
    (reference : (serviceGraph setup deps).BehavioralProfile) (who : Player)
    (deviation : (serviceApplication setup deps duration leaks).Policy)
    (event : (serviceGraph setup deps).EventId)
    (focal : (serviceGraph setup deps).actor? event = none ∨ (serviceGraph setup deps).actor?
        event = some who)
    (alone : ∀ (cut : (serviceGraph setup deps).order.Cut) other, cut.Ready event → cut.Ready
        other → other = event) (count : Nat)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (holds : event ∉ execution.application.config.cut.completed →
      execution.application.config.cut.Ready event) :
    (serviceApplication setup deps duration leaks).runUntil scheduler
    (Function.update
      (turnPolicy (serviceTimeouts setup deps duration) leaks bound turns timing reference) who
        deviation)
    (fun final => event ∈ final.application.config.cut.completed) count execution =
    (serviceApplication setup deps duration leaks).runUntil scheduler
    (focalPlayers (serviceTimeouts setup deps duration) leaks who deviation)
        (fun final => event ∈ final.application.config.cut.completed) count execution := by
  let app := serviceApplication setup deps duration leaks
  apply app.runUntil_congr_of_agree scheduler _ _ _
    (fun current => event ∉ current.application.config.cut.completed →
      current.application.config.cut.Ready event)
  · intro current currentHolds running command _ middle moved player active
    by_cases same : player = who
    · subst same
      simp only [focalPlayers, Function.update_self]
    · simp only [focalPlayers, Function.update_of_ne same]
      have activateIs : command = .activate player := by
        cases command with
        | activate actor => cases active; rfl
        | «include» => cases active
        | application => cases active
        | wait => cases active
      subst activateIs
      have sameApp := activation_application setup leaks current middle player moved
      have idle : (middle.observe app player).application.publicView.ownTurn? player = none := by
        change middle.application.publicView.ownTurn? player = none
        rw [sameApp]
        apply ownTurn?_none_of_alone alone _ (currentHolds running) player
        rcases focal with actorless | owned
        · rw [actorless]
          exact fun impossible => by cases impossible
        · rw [owned]
          exact fun equal => same (Option.some.inj equal).symm
      simp only [EventGraphRuntime.turnPolicy, idle]
  · intro current currentHolds running next reached
    exact round_ready_of_pending alone (currentHolds running) reached
  · exact holds

end Vegas
