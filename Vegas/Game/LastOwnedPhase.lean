module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceDeviationChoice
public import Vegas.Pending.ConfigDrain
public import Vegas.EventGraph.LastKeyTarget
public import Vegas.EventGraph.PrefixRestriction
public import Vegas.EventGraph.OwnedStep
public import Vegas.Pending.ReactiveGraphSteps

@[expose] public section

/-! # The deviator's sole event, served last

At a boundary where an event of the deviator is ready alone, the reference
clients of the other players are silent until it completes. The deviator's
choice there is read from its own completion record, and the order-free key of
the drained configuration is a function of the key before the event and that
choice. Conditioning the deviator's final traffic on its normalized view gives
a kernel at that event, and a graph policy that plays this kernel there and a
tail policy afterwards has, from the boundary, the last-served erased-key law
of the tail after the phase, on average over every coupled prior.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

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

section Graph

variable {graph : Vegas.EventGraph Player L}

/-- The action a completion record decided at an event, when it is a record
of that event with a decision. -/
def recordAction (event : graph.EventId) (completion : graph.Completion) :
    Option (graph.Action event) :=
  if same : completion.event = event then same ▸ completion.decision else none

omit [DecidableEq Player] in
@[simp] theorem recordAction_completion (event : graph.EventId)
    (decision : Option (graph.Action event)) (value : (graph.outputLayout event).Value) :
    recordAction event (EventGraph.completion graph event decision value) = decision := by
  simp [recordAction, EventGraph.completion]

/-- The action a player decided at an event, read from its own completions. -/
def observedAction {who : Player} (event : graph.EventId)
    (observation : graph.PlayerObservation who) : Option (graph.Action event) :=
  (observation.ownActions.find? fun completion => completion.event = event).bind
    (recordAction event)

end Graph

end Vegas
