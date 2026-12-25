module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Game

@[expose] public section

/-! # Automatic steps of the delivery

Where no player has a turn, the one-packet game makes an automatic step: it draws the
private inputs, or runs a scheduler round, or activates a player who can only keep
silent. The next record then has the law that `Vegas.DeliveryRecord.passage` computes
(`Vegas.delivery_passes`), and the program moves only where it draws by itself
(`Vegas.delivery_chance`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup timeouts leaks) who

omit [Fintype Player] in
/-- The record after the initial draw, given the program point that was drawn. -/
theorem stand_start {initial : State L setup.context}
    (drawn : decodedPoint setup (EventGraphRuntime.State.initial (graph := setup.informationGraph)
      (setup.eventInputs initial)).config = some point) (reached : y.state = some point) :
    stand setup timeouts leaks (some y) (some ⟨horizon, none,
        ReactiveApplication.Execution.initial (application setup timeouts leaks)
          (EventGraphRuntime.State.initial (graph := setup.informationGraph)
            (setup.eventInputs initial))⟩) =
      some (y, .of (some (ServiceRecord.start horizon (shown setup True y.state))) y.state) := by
  have view : (EventGraphRuntime.State.initial (graph := setup.informationGraph)
      (setup.eventInputs initial)).publicView =
        PublicView.start (shownStore (shown setup True y.state)) := by
    rw [State.initial_publicView, reached]
    exact PublicView.start_congr (publicStore_shown drawn).symm
  have record : serviceRecord setup timeouts leaks ⟨horizon, none,
      ReactiveApplication.Execution.initial (application setup timeouts leaks)
        (EventGraphRuntime.State.initial (graph := setup.informationGraph)
          (setup.eventInputs initial))⟩ =
      ServiceRecord.start horizon (shown setup True y.state) :=
    congrArg (fun view => (⟨horizon, none, [], ⟨⟨[], [], [], fun _ => 0⟩, view, []⟩, fun _ => [],
      fun _ => []⟩ : ServiceRecord setup timeouts leaks)) view
  exact congrArg (fun r => some (y, DeliveryRecord.of (some r) y.state)) record

/-- **The initial draw.** Both games draw the private inputs, with the same law. -/
theorem follow_start (before : h.state = none)
    (placed : (D).place h = some (setup.intendedProtocol.initHistory, d)) :
    (h.follow (E).noop).map (D).place =
      (setup.intendedProtocol.initHistory.follow setup.intendedProtocol.noop).map fun y =>
        some (y, .of (some (ServiceRecord.start horizon (shown setup True y.state))) y.state) := by
  let first := setup.intendedProtocol.initHistory
  have replay : intendedHistory? setup timeouts leaks bounds horizon scheduler h.trace =
      some first := by
    have placed : place setup timeouts leaks bounds horizon scheduler h = _ := placed
    unfold place stand at placed
    obtain ⟨_, moved, same⟩ := Option.map_eq_some_iff.mp placed
    obtain ⟨_, replay, sent⟩ := Option.bind_eq_some_iff.mp moved
    rw [before] at sent
    cases Option.some.inj sent
    exact replay.trans (congrArg some (congrArg Prod.fst same))
  have legal : (E).Legal h.state (E).noop := (E).noop_isLegal
    (fun over => by rw [before] at over; exact over)
    (fun who active => by rw [before] at active; cases active)
  have drawing : setup.intendedProtocol.Legal first.state setup.intendedProtocol.noop :=
    setup.intendedProtocol.noop_isLegal (fun over => over) (fun who active => by cases active)
  have step : (E).step h.state ⟨_, legal⟩ = setup.initialDistribution.map fun initial =>
      some ⟨horizon, none, ReactiveApplication.Execution.initial (application setup timeouts leaks)
        (EventGraphRuntime.State.initial (graph := setup.informationGraph)
          (setup.eventInputs initial))⟩ := by
    change (application setup timeouts leaks).transition (initialDistribution setup) horizon
      scheduler h.state (E).noop = _
    rw [before]
    exact PMF.map_comp _ _ _
  have joint : actingJoint setup first.state none = setup.intendedProtocol.noop :=
    rfl
  rw [h.follow_map_eq legal _ (fun target => stand setup timeouts leaks
      (advanceIntended? setup timeouts leaks first none target) target) fun target _ => by
        change stand setup timeouts leaks ((intendedHistory? setup timeouts leaks bounds horizon
          scheduler h.trace).bind fun x => advanceIntended? setup timeouts leaks x h.state _) _ = _
        rw [replay, before]
        rfl,
    step, first.follow_map_eq drawing _ (fun target => (extendIntended? setup first none
      target).map fun y => (y, .of (some (ServiceRecord.start horizon (shown setup True y.state)))
        y.state)) fun target reached => by
          rw [extendIntended?_of_reached joint drawing reached]
          rfl]
  have draw : setup.intendedProtocol.step first.state ⟨_, drawing⟩ = setup.initialDistribution.map
      fun initial => some (ProtocolState.entry setup.program (Config.initial initial)) := rfl
  rw [draw, PMF.map_comp, PMF.map_comp]
  refine map_congr_on_support _ fun initial member => ?_
  have reached : some (ProtocolState.entry setup.program (Config.initial initial)) ∈
      (setup.intendedProtocol.step first.state ⟨_, drawing⟩).support := by
    rw [draw]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, member, rfl⟩
  have drawn := decodedPoint_initial (setup := setup) initial
  have extended := extendIntended?_of_reached joint drawing reached
  refine (congrArg (stand setup timeouts leaks · _) ((congrArg (extendIntended? setup first none)
    drawn).trans extended)).trans ((stand_start drawn rfl).trans ?_)
  change _ = (extendIntended? setup first none _).map _
  rw [extended]
  rfl

namespace Stands

variable (stands : Stands setup timeouts leaks bounds horizon scheduler h control x point y)
include stands

/-- A player who is activated and has no turn can only keep silent. -/
theorem silent_of_idle (acting : control.actor = some who)
    (idle : (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control)) y.state).turn =
      none) {action : (application setup timeouts leaks).Action}
    (member : action ∈ bounds.onePacketActions timeouts leaks who Past View) :
    action = ⟨none⟩ := by
  obtain ⟨_ | submission⟩ := action
  · rfl
  · obtain ⟨_, turn, _, _⟩ := stands.atTurn_of_submits acting member rfl
    obtain rfl : x = y := Option.some.inj (turn.stands.sent.symm.trans stands.sent)
    cases idle.symm.trans turn.turn_eq

/-- **An activation without a turn** only adds an entry to the record. -/
theorem idle_law (acting : control.actor = some who)
    (idle : (DeliveryRecord.of (some (serviceRecord setup timeouts leaks control)) y.state).turn =
      none) (profile : (i : Player) → (N).BehavioralPolicy i) :
    ((N).runBehavioralFrom profile 1 h).map (D).place =
      PMF.pure (some (y, .of (some ((serviceRecord setup timeouts leaks control).respond who none))
        y.state)) := by
  rw [(N).runBehavioralFrom_one_of_active profile (stands.running acting) (stands.alone acting),
    PMF.map_bind]
  refine (bind_congr_on_support _ fun choice _ => ?_).trans (PMF.bind_const _ _)
  revert choice
  rw [stands.info acting]
  rintro ⟨_, action, member, rfl⟩ _
  obtain rfl := stands.silent_of_idle acting idle member
  rw [stands.follow_action acting member, stands.silent rfl]

/-- **A scheduler round.** -/
theorem scheduled_law (wellFormed : setup.WellFormed) {remaining : Nat}
    {execution : (application setup timeouts leaks).Execution}
    (now : control = ⟨remaining + 1, none, execution⟩) :
    (h.follow (E).noop).map (D).place =
      ((scheduler (serviceRecord setup timeouts leaks control).rounds
        (serviceRecord setup timeouts leaks control).outside).bind
          ((serviceRecord setup timeouts leaks control).passage (shown setup
            (serviceRecord setup timeouts leaks control).Sent y.state))).bind
              fun p => p.arrive y (y.follow setup.intendedProtocol.noop) := by
  subst now
  have legal : (E).Legal h.state (E).noop := (E).noop_isLegal
    (fun over => Nat.succ_ne_zero _ (stands.terminal_iff.mp over).1)
    (fun who active => by cases stands.active_iff.mp active)
  have step : (E).step h.state ⟨_, legal⟩ =
      (scheduler execution.environmentRecall (execution.observeEnvironment
        (application setup timeouts leaks))).bind fun command =>
          (execution.environmentStep (application setup timeouts leaks) command).map fun next =>
            some ⟨remaining, command.actor? (application setup timeouts leaks), next⟩ := by
    change (application setup timeouts leaks).transition (initialDistribution setup) horizon
      scheduler h.state (E).noop = _
    rw [stands.current]
    rfl
  let after := fun target : (E).State => stand setup timeouts leaks ((intendedHistory? setup
    timeouts leaks bounds horizon scheduler h.trace).bind fun x =>
      advanceIntended? setup timeouts leaks x h.state target) target
  have round : ∀ command next, after (some ⟨remaining, command.actor? (application setup timeouts
      leaks), next⟩) = roundPlace timeouts leaks x remaining execution command next := by
    intro command next
    change stand setup timeouts leaks ((intendedHistory? setup timeouts leaks bounds horizon
      scheduler h.trace).bind fun x => advanceIntended? setup timeouts leaks x h.state _) _ = _
    rw [stands.replay, stands.current]
    rfl
  rw [h.follow_map_eq legal _ after fun _ _ => rfl, step, PMF.map_bind, PMF.bind_bind]
  refine bind_congr_on_support _ fun command chosen => ?_
  rw [PMF.map_comp]
  refine (congrArg (fun read => PMF.map read _) (funext (round command))).trans
    (stands.round_law wellFormed command ?_)
  intro event who expires opened due acts next reached
  have member : some ⟨remaining, command.actor? (application setup timeouts leaks), next⟩ ∈
      ((E).step h.state ⟨_, legal⟩).support := by
    rw [step, PMF.mem_support_bind_iff]
    exact ⟨command, chosen, (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩⟩
  exact (round _ next).symm.trans (place_eq_none_of_defaulted (h := h.extend legal member)
    wellFormed rfl (Finset.ne_empty_of_mem
      (expired_defaulted opened due acts (expires ▸ reached))))

end Stands

end Vegas
