module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.DisclosureResolves
public import Vegas.Game.OnePacket.Delivery.Game

@[expose] public section

/-! # Histories that have left the program

A history of the one-packet game stands nowhere if a player owes a failure, or if a
packet was sent for the open event with a choice that the program does not offer. When
the event completes or expires, the player who sent the packet owes a failure
(`Vegas.Refused.later`). So no later history stands anywhere
(`Vegas.place_eq_none_of_prior`).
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
  {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player}

/-- The player owes a failure in the program that the contract is playing. -/
abbrev Owing (who : Player) (state : (application setup timeouts leaks).ProtocolState) : Prop :=
  DecodedState setup timeouts leaks (failureProfile setup.program)
    (ProtocolState.OwesFailure who setup.program) state

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **A refused packet**: the open event is the player's, and a packet was sent for it with
a choice that the intended game does not offer. -/
structure Refused (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
    (control : (application setup timeouts leaks).Control) (x : setup.intendedProtocol.History)
    (point : ProtocolState setup.program) (who : Player) : Prop
    extends Replayed setup timeouts leaks bounds horizon scheduler h control x point where
  lost : withSent timeouts leaks x (some control) = none
  owned : ∃ event, control.execution.application.config.cut.Ready event ∧
    setup.informationGraph.actor? event = some who

omit [Fintype Player] in
/-- The packet that was sent carries a choice that is not offered. -/
theorem exists_packet_of_lost (lost : withSent timeouts leaks x (some control) = none) :
    ∃ message, openPacket control.execution.network.inputs
        control.execution.application.publicView = some message ∧
      ahead? setup x (callContent setup control.execution.application message.payload.call) =
        none := by
  cases sent : openPacket control.execution.network.inputs
      control.execution.application.publicView with
  | none =>
      simp only [withSent, sentChoice?, sent, Option.map_none, Option.elim_none] at lost
      cases lost
  | some message =>
      simp only [withSent, sentChoice?, sent, Option.map_some, Option.elim_some] at lost
      exact ⟨message, rfl, lost⟩

/-- A packet that is not offered is a refused packet of the owner of the open event. -/
theorem Replayed.refused
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    (lost : withSent timeouts leaks x (some control) = none) :
    ∃ who, Refused setup timeouts leaks bounds horizon scheduler h control x point who := by
  obtain ⟨message, sent, _⟩ := exists_packet_of_lost lost
  obtain ⟨_, event, _, opened⟩ := openPacket_names sent
  have ready := (control.execution.application.publicView_eventReady event).mp opened
  cases acts : setup.informationGraph.actor? event with
  | none => cases (stands.openPacket_sample ready acts).symm.trans sent
  | some who => exact ⟨who, stands, lost, event, ready, acts⟩

/-- A packet that takes a player at its turn off the program is refused. -/
theorem AtTurn.refused {event : setup.informationGraph.EventId}
    (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
    {later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    {submission : (application setup timeouts leaks).Submission}
    (state : later.state = some (answered setup timeouts leaks control who ⟨some submission⟩))
    (replay : intendedHistory? setup timeouts leaks bounds horizon scheduler later.trace =
      advanceIntended? setup timeouts leaks x (some control) later.state)
    (lost : stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
        (some (answered setup timeouts leaks control who ⟨some submission⟩)))
      (some (answered setup timeouts leaks control who ⟨some submission⟩)) = none) :
    Refused setup timeouts leaks bounds horizon scheduler later
      (answered setup timeouts leaks control who ⟨some submission⟩) x point who := by
  have config := ((reactive_respond_application timeouts) leaks control.execution who
    ⟨some submission⟩).1
  have still : advanceIntended? setup timeouts leaks x (some control)
      (some (answered setup timeouts leaks control who ⟨some submission⟩)) = some x := by
    simp only [advanceIntended?, config, List.drop_length]
  refine ⟨⟨state, replay.trans (by simpa only [state] using still), turn.state, ?_,
    turn.intended⟩, ?_, event, ?_, turn.owned⟩
  · exact (congrArg (decodedPoint setup) config).trans turn.decoded
  · rw [still] at lost
    exact Option.map_eq_none_iff.mp lost
  · exact config ▸ turn.ready

/-- A history with a refused packet stands nowhere. -/
theorem Refused.place_eq_none
    (refused : Refused setup timeouts leaks bounds horizon scheduler h control x point who) :
    place setup timeouts leaks bounds horizon scheduler h = none := by
  unfold place stand
  rw [refused.replay, refused.current, Option.bind_some, refused.lost]
  rfl

/-- A history at which a player owes a failure stands nowhere. -/
theorem place_eq_none_of_owing (wellFormed : setup.WellFormed) (owes : Owing who h.state) :
    place setup timeouts leaks bounds horizon scheduler h = none := by
  cases current : h.state with
  | none => rw [current] at owes; exact owes.elim
  | some control =>
      rw [current] at owes
      obtain ⟨_, ⟨residual⟩, holds⟩ := owes
      cases placed : place setup timeouts leaks bounds horizon scheduler h with
      | none => rfl
      | some found =>
          obtain ⟨_, _, _, stands⟩ := place_eq_some wellFormed current placed
          have same := Option.some.inj ((decodedPoint_eq residual).symm.trans stands.decoded)
          exact (ProtocolState.Intended.not_owesFailure who _ _ stands.intended
            (same ▸ holds _ residual.decode)).elim

/-- **A player owes for a choice that is not offered.** -/
theorem Replayed.owes_of_completes
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {event : setup.informationGraph.EventId}
    (acts : setup.informationGraph.actor? event = some who) {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.informationGraph)}
    {native : EventGraphRuntime.State setup.informationGraph}
    (completes : Completes control.execution.application native event choice handle)
    (never : ahead? setup x choice = none) {after : (application setup timeouts leaks).Control}
    (drained : after.execution.application = native.drain) : Owing who (some after) := by
  obtain ⟨⟨ready, action, rfl, member⟩, _, _, _⟩ := completes
  have kept := ProtocolState.intendedFor_of_intended who _ _ stands.intended
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler stands.trace control rfl
  obtain ⟨successor, reached⟩ := residual.step event ready action native.config member
  rw [Option.some.inj ((decodedPoint_eq residual).symm.trans stands.decoded)] at reached
  have owes : DecodedHolds (ProtocolState.OwesFailure who setup.program) (rank + 1)
      native.config := by
    intro next decoded
    obtain rfl := Option.some.inj (successor.decode.symm.trans decoded)
    refine (ProtocolState.intendedFor_step who setup.program point _ _
      kept reached).resolve_left fun after => ?_
    have acting : ProtocolView.actor who setup.program (ProtocolState.observe who _ point) =
        some who := by
      rw [decodedPoint_actor who ready stands.decoded, acts, stands.clear]
      rfl
    obtain ⟨act, decode, offered⟩ := ProtocolState.intendedAvailable_of_decode_intendedFor
      setup.program event.val _ _ _ _ _ _ _ point event.isLt who action _
      (decodedPoint_decode ready stands.decoded) kept
      ((eventOwner?_eq_actor setup.program event).trans acts) reached after
    obtain ⟨_, moved, _⟩ := ahead?_of_offered stands.state acting (choice := some act)
      (by rw [stands.state]; exact ⟨acting, offered⟩)
    rw [show decodeEventAction setup.program event action = some act from decode, moved] at never
    cases never
  have path := successor.decodedHolds_path (owesFailure_stepClosed who) owes
    native.drain_graph_steps
  rw [← drained] at path
  exact path

/-- **A player owes after its event expires.** -/
theorem owing_of_defaulted (wellFormed : setup.WellFormed) (current : h.state = some control)
    (failed : who ∈ control.execution.application.config.defaulted) : Owing who h.state := by
  rw [current]
  obtain ⟨rank, ⟨residual⟩, holds⟩ := decodedState_intendedFor_or_owes wellFormed who
    (failureProfile setup.program) (bounds.onePacketMenu timeouts leaks) horizon scheduler h.trace
      control current
  refine ⟨rank, ⟨residual⟩, fun state decoded => (holds state decoded).resolve_left fun kept =>
    ProtocolState.not_excluded_of_intendedFor who setup.program state kept ?_⟩
  obtain rfl := Option.some.inj (residual.decode.symm.trans decoded)
  rw [ProtocolState.defaulted_eq_defaults, decodedPoint_defaults (decodedPoint_eq residual)]
  exact failed

/-- A step that completes no event and submits no packet leaves the packet refused. -/
theorem Refused.undisturbed
    (refused : Refused setup timeouts leaks bounds horizon scheduler h control x point who)
    {later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    {after : (application setup timeouts leaks).Control} (state : later.state = some after)
    (replay : intendedHistory? setup timeouts leaks bounds horizon scheduler later.trace =
      advanceIntended? setup timeouts leaks x (some control) (some after))
    (same : Undisturbed control after) :
    Refused setup timeouts leaks bounds horizon scheduler later after x point who where
  current := state
  replay := replay.trans (by simp only [advanceIntended?, same.config, List.drop_length])
  state := refused.state
  decoded := by rw [same.config]; exact refused.decoded
  intended := refused.intended
  lost := (congrArg (fun sent => sent.elim (some x) (ahead? setup x)) same.sentChoice?_eq).trans
    refused.lost
  owned := by rw [same.config]; exact refused.owned

/-- The events completed in a step move the replay. -/
theorem Replayed.replay_later
    {h later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    (moved : later ≠ (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).initHistory) (prior : later.prior = h) :
    intendedHistory? setup timeouts leaks bounds horizon scheduler later.trace =
      advanceIntended? setup timeouts leaks x (some control) later.state := by
  obtain ⟨after, trace⟩ := later
  cases trace with
  | start => exact (moved rfl).elim
  | @extend before _ earlier joint legal reached =>
  subst prior
  obtain rfl : before = some control := stands.current
  change (intendedHistory? setup timeouts leaks bounds horizon scheduler earlier).bind _ = _
  rw [show intendedHistory? setup timeouts leaks bounds horizon scheduler earlier = some x from
    stands.replay]
  rfl

/-- **The steps of the one-packet game**: a response of the player who is activated, or a
scheduler round. -/
theorem Replayed.later_cases
    {h later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    (moved : later ≠ (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).initHistory) (prior : later.prior = h) :
    (∃ who action, control.actor = some who ∧
        action ∈ bounds.onePacketActions timeouts leaks who (control.execution.logs who)
          (control.execution.observe (application setup timeouts leaks) who) ∧
        later.state = some (answered setup timeouts leaks control who action) ∧
        place setup timeouts leaks bounds horizon scheduler later =
          stand setup timeouts leaks (advanceIntended? setup timeouts leaks x (some control)
              (some (answered setup timeouts leaks control who action)))
            (some (answered setup timeouts leaks control who action))) ∨
      ∃ remaining execution command next, control = ⟨remaining + 1, none, execution⟩ ∧
        next ∈ (execution.environmentStep (application setup timeouts leaks) command).support ∧
        later.state = some ⟨remaining, command.actor? (application setup timeouts leaks), next⟩ ∧
        place setup timeouts leaks bounds horizon scheduler later =
          roundPlace timeouts leaks x remaining execution command next := by
  have placed := congrArg (stand setup timeouts leaks · later.state)
    (stands.replay_later moved prior)
  obtain ⟨after, trace⟩ := later
  cases trace with
  | start => exact (moved rfl).elim
  | @extend before _ earlier joint legal reached =>
  subst prior
  obtain rfl : before = some control := stands.current
  cases acting : control.actor with
  | some who =>
      have offered := ((onePacketInformation setup timeouts leaks bounds horizon
        scheduler).menu_adequate who earlier (joint who)).mpr
          ((onePacketProtocol setup timeouts leaks bounds horizon
            scheduler).legalOption_of_legal legal who)
      have info : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
          earlier = some (control.execution.logs who,
            control.execution.observe (application setup timeouts leaks) who) := stands.info acting
      rw [info] at offered
      obtain ⟨action, member, chosen⟩ := offered
      have reached : after ∈ ((application setup timeouts leaks).transition
        (initialDistribution setup) horizon scheduler (some control) joint).support := reached
      rw [transition_respond (horizon := horizon) (scheduler := scheduler) control acting
        joint, show joint who = some action from chosen] at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      exact Or.inl ⟨who, action, rfl, member, rfl, placed⟩
  | none =>
      obtain ⟨remaining, actor, execution⟩ := control
      cases acting
      cases remaining with
      | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
      | succ remaining =>
          obtain ⟨command, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
          obtain ⟨next, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
          exact Or.inr ⟨remaining, execution, command, next, rfl, supported, rfl, placed⟩

/-- **A packet stays refused until its event completes or expires**, and then its sender
owes a failure. -/
theorem Refused.later (wellFormed : setup.WellFormed)
    {h later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    (refused : Refused setup timeouts leaks bounds horizon scheduler h control x point who)
    (moved : later ≠ (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).initHistory) (prior : later.prior = h) :
    (∃ after, Refused setup timeouts leaks bounds horizon scheduler later after x point who) ∨
      Owing who later.state := by
  classical
  have replay := refused.replay_later moved prior
  obtain ⟨message, sent, never⟩ := exists_packet_of_lost refused.lost
  obtain ⟨event, ready, acts⟩ := refused.owned
  rcases refused.later_cases moved prior with ⟨_, ⟨_ | _⟩, acting, member, state, _⟩ |
    ⟨remaining, execution, command, next, rfl, reached, state, _⟩
  · exact Or.inl ⟨_, refused.undisturbed state (by simpa only [state] using replay)
      ⟨rfl, rfl, rfl⟩⟩
  · obtain ⟨_, turn, _⟩ := refused.atTurn_of_submits acting member rfl
    cases turn.unsent.symm.trans sent
  have undisturbed : next.application.config = execution.application.config →
      next.application.candidates = execution.application.candidates →
        next.network.inputs = execution.network.inputs →
          (∃ after, Refused setup timeouts leaks bounds horizon scheduler later after x point
            who) ∨ Owing who later.state :=
    fun config candidates inputs => Or.inl ⟨_, refused.undisturbed state
      (by simpa only [state] using replay) ⟨config, candidates, inputs⟩⟩
  cases command with
  | wait =>
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      exact undisturbed rfl rfl rfl
  | activate _ =>
      rw [ReactiveApplication.Execution.activation_samples] at reached
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      exact undisturbed rfl rfl rfl
  | «include» id =>
      have inputs : (execution.network.includePending id).2.inputs =
          execution.network.inputs := by
        unfold MessageNetwork.includePending
        split <;> rfl
      rw [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      have same := (PMF.mem_support_pure_iff _ _).mp reached
      cases found : execution.network.lookup id with
      | none =>
          have still : execution.includePending (application setup timeouts leaks) id =
              execution := by
            simp [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
              found]
          rw [still] at same
          subst same
          exact undisturbed rfl rfl rfl
      | some other =>
          have input : other ∈ execution.network.inputs :=
            refused.input_of_pending (List.mem_of_find?_eq_some found)
          have valid := ((countPermits_eq_true_iff _ _).mp (refused.clean.2 other input))
          have network : (execution.network.includePending id).1 = some other := by
            simp [MessageNetwork.includePending, found]
          have verdict : (application setup timeouts leaks).handle execution.application other =
              (handle timeouts execution.application ⟨other.id, other.payload.call⟩).map
                State.drain := ite_eq_left valid.1
          cases handled : handle timeouts execution.application
              ⟨other.id, other.payload.call⟩ with
          | none =>
              have after : (execution.includePending (application setup timeouts leaks)
                  id).application = execution.application := by
                simp only [ReactiveApplication.Execution.includePending, network, verdict, handled,
                  Option.map_none, Option.getD_none]
              have packets : (execution.includePending (application setup timeouts leaks)
                  id).network = (execution.network.includePending id).2 := by
                simp only [ReactiveApplication.Execution.includePending, network]
              subst same
              exact undisturbed (congrArg (·.config) after) (congrArg (·.candidates) after)
                ((congrArg (·.inputs) packets).trans inputs)
          | some native =>
              obtain ⟨name, named, opened, _⟩ := open_of_handle handled
              obtain rfl := setup.informationGraph.sequentialize_ready_unique _ opened ready
              obtain rfl := Option.some.inj ((refused.openPacket_eq input named ready).symm.trans
                sent)
              rw [state]
              refine Or.inr (refused.owes_of_completes acts (completes_of_handle named handled)
                never ?_)
              subst same
              simp only [ReactiveApplication.Execution.includePending, network, verdict, handled,
                Option.map_some, Option.getD_some]
  | application command =>
      cases command with
      | advanceClock =>
          obtain rfl := refused.environmentStep_clock reached
          exact undisturbed rfl rfl rfl
      | expire name =>
          by_cases failing : execution.application.publicView.EventReady name ∧
              execution.application.publicView.Due timeouts name ∧
                (setup.informationGraph.actor? name).isSome
          · obtain rfl := setup.informationGraph.sequentialize_ready_unique _
              ((execution.application.publicView_eventReady name).mp failing.1) ready
            exact Or.inr (owing_of_defaulted wellFormed state
              (expired_defaulted failing.1 failing.2.1 acts reached))
          · obtain rfl := refused.environmentStep_idle (.expire name) (congrArg PMF.pure
              (State.expire_still timeouts execution.application name failing)) reached
            exact undisturbed rfl rfl rfl
      | executeSample name =>
          by_cases samples : execution.application.publicView.EventReady name ∧
              setup.informationGraph.actor? name = none
          · cases (refused.openPacket_sample ((execution.application.publicView_eventReady
              name).mp samples.1) samples.2).symm.trans sent
          · obtain rfl := refused.environmentStep_idle (.executeSample name)
              (State.executeSample_still execution.application name samples) reached
            exact undisturbed rfl rfl rfl

/-- **Who has left the program does not return.** -/
theorem place_eq_none_of_prior (wellFormed : setup.WellFormed)
    (left : place setup timeouts leaks bounds horizon scheduler h.prior = none) :
    place setup timeouts leaks bounds horizon scheduler h = none := by
  by_cases moved : h = (onePacketProtocol setup timeouts leaks bounds horizon
    scheduler).initHistory
  · subst moved
    exact left
  cases replay : intendedHistory? setup timeouts leaks bounds horizon scheduler h.prior.trace with
  | none =>
      obtain ⟨after, trace⟩ := h
      cases trace with
      | start => exact left
      | extend prior joint legal reached =>
          change stand setup timeouts leaks ((intendedHistory? setup timeouts leaks bounds horizon
            scheduler prior).bind _) _ = none
          rw [show intendedHistory? setup timeouts leaks bounds horizon scheduler prior = none from
            replay]
          rfl
  | some x =>
      have lost : withSent timeouts leaks x h.prior.state = none := by
        unfold place stand at left
        rw [replay, Option.bind_some] at left
        exact Option.map_eq_none_iff.mp left
      cases before : h.prior.state with
      | none => rw [before] at lost; cases lost
      | some control =>
          rw [before] at lost
          obtain ⟨point, stands⟩ := replayed_of_replay wellFormed before replay
          obtain ⟨who, refused⟩ := stands.refused lost
          exact (refused.later wellFormed moved rfl).elim (fun ⟨_, still⟩ => still.place_eq_none)
            (place_eq_none_of_owing wellFormed)

end Vegas
