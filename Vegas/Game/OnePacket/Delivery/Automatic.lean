module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Game

@[expose] public section

/-! # Automatic steps of the delivery

Where no player has a turn, the one-packet game makes an automatic step: it draws the
private inputs, or runs a builder round, or activates a player who has to keep
silent. The next record then has the law that `Vegas.DeliveryRecord.passage` computes
(`Vegas.delivery_passes`), and the program moves only where it draws by itself
(`Vegas.delivery_chance`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player} {d : DeliveryRecord setup deadlines leaks}

local notation "E" => onePacketProtocol setup deadlines leaks bounds horizon builder
local notation "N" => onePacketInformation setup deadlines leaks bounds horizon builder
local notation "D" => delivery O deadlines leaks bounds horizon builder
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup deadlines leaks) who

omit [Fintype Player] in
/-- The record after the initial draw, given the program point that was drawn. -/
theorem stand_start {initial : State L setup.context}
    (drawn : decodedPoint setup (Ledger.State.initial (graph := setup.programOrderGraph)
      (setup.eventInputs initial)).config = some point) (reached : y.state = some point) :
    stand O (some ⟨horizon, none,
        ReactiveApplication.Execution.initial (application setup deadlines leaks)
          (Ledger.State.initial (graph := setup.programOrderGraph)
            (setup.eventInputs initial))⟩) =
      some (y, reaching (RunRecord.start horizon) y) := by
  have view : (Ledger.State.initial (graph := setup.programOrderGraph)
      (setup.eventInputs initial)).publicView =
        .justOpened (pointObservation setup point) State.initialAccepted 0 := by
    refine (State.Renewed.publicView (graph := setup.programOrderGraph)
      (state := Ledger.State.initial (setup.eventInputs initial))
      ⟨fun _ => none, rfl, fun _ _ => rfl⟩).trans ?_
    exact congrArg (PublicView.justOpened · State.initialAccepted 0)
      (publicObserve_eq_of_decoded .initial drawn)
  rw [stand_of_played (by rintro _ ⟨⟩ _ _ member; cases member)
    (by exact reached.trans drawn.symm), reaching_of_state reached]
  refine congrArg (fun r => some (y, r)) (DeliveryRecord.ext (congrArg some ?_)
    (congrArg (Option.bind · (toOpen setup)) drawn))
  exact congrArg (fun view => (⟨horizon, none, [], ⟨⟨[], [], [], fun _ => 0⟩, view, []⟩,
    fun _ => [], fun _ => []⟩ : RunRecord setup deadlines leaks)) view

/-- **The initial draw.** Both games draw the private inputs, with the same law. -/
theorem follow_start (placed : (D).place h = some (x, d)) (before : h.state = none) :
    (h.follow (E).noop).map (D).place =
      (O.outline.advance (setup.offeredProtocol omits).initHistory
        (setup.offeredProtocol omits).noop).map fun y =>
        some (y, reaching (RunRecord.start horizon) y) := by
  let first := (setup.offeredProtocol omits).initHistory
  have legal : (E).Legal h.state (E).noop := (E).noop_isLegal
    (fun over => by rw [before] at over; exact over)
    (fun who active => by rw [before] at active; cases active)
  have drawing : (setup.offeredProtocol omits).Legal first.state
      (setup.offeredProtocol omits).noop :=
    (setup.offeredProtocol omits).noop_isLegal (fun over => over)
      (fun who active => by cases active)
  have step : (E).step h.state ⟨_, legal⟩ = setup.initialDistribution.map fun initial =>
      some ⟨horizon, none, ReactiveApplication.Execution.initial (application setup deadlines leaks)
        (Ledger.State.initial (graph := setup.programOrderGraph)
          (setup.eventInputs initial))⟩ := by
    change (application setup deadlines leaks).transition (initialDistribution setup) horizon
      builder h.state (E).noop = _
    rw [before]
    exact (congrArg _ (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)
  have draw : (setup.offeredProtocol omits).step first.state ⟨_, drawing⟩ =
      setup.initialDistribution.map
        fun initial => some (ProtocolState.entry setup.program (Config.initial initial)) := rfl
  rw [show (h.follow (E).noop).map (D).place = _ from ExecutionProtocol.History.follow_readAll
      placed legal, h.follow_map_eq legal _ (stand O) fun _ _ => rfl, step,
    PMF.map_comp, Outline.advance, PMF.map_comp,
    first.follow_map_eq drawing _ (fun target => ((setup.offeredProtocol omits).historyAt?
      target).map fun y => (y, reaching (RunRecord.start horizon) y))
        fun target reached => by
          rw [historyAt?_extend setup.offered_state_injective first drawing reached]
          rw [draw] at reached
          obtain ⟨initial, _, here⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          have rests : O.outline.settle (first.extend drawing reached) =
              first.extend drawing reached := Outline.settle_eq .refl
            (O.rests_of_clear here.symm (ProtocolState.disqualified_entry _ _))
          rw [Function.comp_apply, rests]
          rfl]
  rw [draw, PMF.map_comp]
  refine map_congr_on_support _ fun initial member => ?_
  have reached : some (ProtocolState.entry setup.program (Config.initial initial)) ∈
      ((setup.offeredProtocol omits).step first.state ⟨_, drawing⟩).support := by
    rw [draw]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨initial, member, rfl⟩
  have drawn := decodedPoint_initial (setup := setup) initial
  refine (stand_start drawn (y := first.extend drawing reached) rfl).trans ?_
  rw [Function.comp_apply, historyAt?_extend setup.offered_state_injective first drawing reached]
  rfl

namespace Stands

variable (stands : Stands O h control x point y)
include stands

/-- **An activation without a turn** only adds an entry to the record, if the player keeps
silent. -/
theorem idle_law (acting : control.actor = some who) (profile : (i : Player) →
      (N).BehavioralPolicy i) (silent : profile who ((N).infoOf who h.trace) =
        PMF.pure ((D).silence who ((N).infoOf who h.trace))) :
    ((N).runBehavioralFrom profile 1 h).map (D).place =
      PMF.pure (some (y, ⟨some ((runRecord setup deadlines leaks control).respond who none),
        toOpen setup point⟩)) := by
  rw [(N).runBehavioralFrom_one_of_active profile (stands.running acting) (stands.alone acting),
    silent, PMF.pure_bind, stands.info acting, AtTurn.silence_eq, stands.follow_action acting
      (bounds.silence_onePacket deadlines leaks who Past View), stands.silent rfl]

/-- **A builder round.** -/
theorem scheduled_law {remaining : Nat}
    {execution : (application setup deadlines leaks).Execution}
    (now : control = ⟨remaining + 1, none, execution⟩) :
    (h.follow (E).noop).map (D).place =
      ((builder (runRecord setup deadlines leaks control).rounds
        (runRecord setup deadlines leaks control).outside).bind
          ((runRecord setup deadlines leaks control).passage O (toOpen setup point))).bind
              fun p => p.arrive y (O.outline.advance y (setup.offeredProtocol omits).noop) := by
  subst now
  have legal : (E).Legal h.state (E).noop := (E).noop_isLegal
    (fun over => Nat.succ_ne_zero _ (stands.terminal_iff.mp over).1)
    (fun who active => by cases stands.active_iff.mp active)
  have step : (E).step h.state ⟨_, legal⟩ =
      (builder execution.environmentRecall (execution.observeEnvironment
        (application setup deadlines leaks))).bind fun command =>
          (execution.environmentStep (application setup deadlines leaks) command).map fun next =>
            some ⟨remaining, command.actor? (application setup deadlines leaks), next⟩ := by
    change (application setup deadlines leaks).transition (initialDistribution setup) horizon
      builder h.state (E).noop = _
    rw [stands.current]
    rfl
  rw [show (h.follow (E).noop).map (D).place = _ from ExecutionProtocol.History.follow_readAll
    stands.placed legal, h.follow_map_eq legal _ (stand O) fun _ _ => rfl, step, PMF.map_bind,
    PMF.bind_bind]
  refine bind_congr_on_support _ fun command _ => ?_
  rw [PMF.map_comp]
  exact stands.round_law command

end Stands

end Vegas
