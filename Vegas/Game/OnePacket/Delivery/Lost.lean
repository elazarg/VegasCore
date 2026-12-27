module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Game
public import Vegas.Ledger.Execution.Safety

@[expose] public section

/-! # Players who have left the program

A player that has followed the rules leaves the program if it sends a packet for the open event with
a choice that the program does not offer (`Vegas.Refused`). When the event completes or expires, the
player owes a failure (`Vegas.Refused.persists`). A player that has failed owes one too
(`Vegas.owing_of_disqualified`). Both ways of failing last (`Vegas.Failing.persists`).

If players may not omit actions, then a history leaves the program exactly if somebody has failed
(`Vegas.stand_eq_none_iff`), so where it stands can be read from its last state
(`Vegas.place_eq_stand`).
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
  {h later : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player}

/-- The player owes a failure in the program that the contract is playing. -/
abbrev Owing (who : Player) (state : (application setup deadlines leaks).ProtocolState) : Prop :=
  DecodedState setup deadlines leaks (failureProfile setup.program)
    (ProtocolState.OwesFailure who setup.program) state

/-- **The steps of the one-packet game**: a response of the player who is activated, or a
builder round. -/
theorem Ends.later_cases (ends : Ends h control)
    (moved : later ≠ (onePacketProtocol setup deadlines leaks bounds horizon
      builder).initHistory) (prior : later.prior = h) :
    (∃ who action, control.actor = some who ∧
        action ∈ bounds.onePacketActions deadlines leaks who (control.execution.logs who)
          (control.execution.observe (application setup deadlines leaks) who) ∧
        later.state = some (answered setup deadlines leaks control who action)) ∨
      ∃ remaining execution command next, control = ⟨remaining + 1, none, execution⟩ ∧
        next ∈ (execution.environmentStep (application setup deadlines leaks) command).support ∧
        later.state =
          some ⟨remaining, command.actor? (application setup deadlines leaks), next⟩ := by
  obtain ⟨after, trace⟩ := later
  cases trace with
  | start => exact (moved rfl).elim
  | @extend before _ earlier joint legal reached =>
  subst prior
  obtain rfl : before = some control := ends.current
  cases acting : control.actor with
  | some who =>
      have offered := ((onePacketInformation setup deadlines leaks bounds horizon
        builder).menu_adequate who earlier (joint who)).mpr
          ((onePacketProtocol setup deadlines leaks bounds horizon
            builder).legalOption_of_legal legal who)
      have info : (onePacketInformation setup deadlines leaks bounds horizon builder).infoOf who
          earlier = some (control.execution.logs who,
            control.execution.observe (application setup deadlines leaks) who) := ends.info acting
      rw [info] at offered
      obtain ⟨action, member, chosen⟩ := offered
      have reached : after ∈ ((application setup deadlines leaks).transition
        (initialDistribution setup) horizon builder (some control) joint).support := reached
      rw [transition_respond (horizon := horizon) (builder := builder) control acting
        joint, show joint who = some action from chosen] at reached
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp reached
      exact Or.inl ⟨who, action, rfl, member, rfl⟩
  | none =>
      obtain ⟨remaining, actor, execution⟩ := control
      cases acting
      cases remaining with
      | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
      | succ remaining =>
          obtain ⟨command, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
          obtain ⟨next, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
          exact Or.inr ⟨remaining, execution, command, next, rfl, supported, rfl⟩

/-- As long as nobody broke the rules before, only the last state matters. -/
theorem Stands.place_later (stands : Stands O h control x point y)
    (moved : later ≠ (onePacketProtocol setup deadlines leaks bounds horizon
      builder).initHistory) (prior : later.prior = h) : place O later = stand O later.state :=
  ExecutionProtocol.History.readAll_next moved
    ((congrArg (place O) prior).trans stands.placed)

theorem owing_of_owes (current : h.state = some control)
    (decoded : decodedPoint setup control.execution.application.config = some point)
    (owes : ProtocolState.OwesFailure who setup.program point) : Owing who h.state := by
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder h.trace control current
  rw [current]
  refine ⟨rank, ⟨residual⟩, fun state decoded' => ?_⟩
  obtain rfl := Option.some.inj (residual.decode.symm.trans decoded')
  rwa [Option.some.inj ((decodedPoint_eq residual).symm.trans decoded)]

/-- **A player owes after its event expires.** -/
theorem owing_of_disqualified (wellFormed : setup.WellFormed) (current : h.state = some control)
    (failed : who ∈ control.execution.application.config.disqualified) : Owing who h.state := by
  rw [current]
  obtain ⟨rank, ⟨residual⟩, holds⟩ := decodedState_regularFor_or_owes wellFormed who
    (failureProfile setup.program) (bounds.onePacketMenu deadlines leaks) horizon builder h.trace
      control current
  refine ⟨rank, ⟨residual⟩, fun state decoded => (holds state decoded).resolve_left fun kept =>
    ProtocolState.not_disqualified_of_regularFor who setup.program state kept ?_⟩
  obtain rfl := Option.some.inj (residual.decode.symm.trans decoded)
  rw [ProtocolState.disqualified_eq_disqualifications,
    decodedPoint_disqualifications (decodedPoint_eq residual)]
  exact failed

/-- A response does not change the choice that was sent for the open event. -/
theorem Ends.sentChoice?_answered (ends : Ends h control) {choice : Option (OwnAction Player L)}
    (sent : sentChoice? control = some choice) (who : Player)
    (action : (application setup deadlines leaks).Action) :
    sentChoice? (answered setup deadlines leaks control who action) = some choice := by
  obtain ⟨message, first, rfl⟩ := Option.map_eq_some_iff.mp sent
  have input := (openPacket_names first).1
  have still : openPacket
      (answered setup deadlines leaks control who action).execution.network.inputs
      (answered setup deadlines leaks control who action).execution.application.publicView =
        some message := by
    obtain ⟨_ | submission⟩ := action
    · exact first
    · rw [(reactive_respond_application deadlines leaks control.execution who
        ⟨some submission⟩).2]
      change List.find? _ (_ ++ [_]) = _
      rw [List.find?_append]
      exact congrArg (Option.or · _) first
  rw [sentChoice?, still, Option.map_some]
  refine congrArg some ?_
  cases call : message.payload.packet with
  | malformed | opening => rfl
  | commitment event handle =>
      have correct := ((countPermits_eq_true_iff _ _).mp (ends.clean.2 message input)).2.1
      unfold CountPacketCorrect at correct
      rw [call] at correct
      obtain ⟨_, _, sender, ⟨serial, prepared⟩, _⟩ := correct
      have same : handle = (message.sender, .prepared serial) := Prod.ext sender prepared
      have fixed : control.execution.application.candidates.lookup handle ≠ .fresh := fun fresh =>
        (preparedFresh_history horizon builder ends.rawTrace message.sender serial).mp
          (same ▸ fresh) ⟨message, input, rfl, event, same ▸ call⟩
      have lookup :=
        reactive_respond_candidate_fixed deadlines leaks control.execution who action handle fixed
      have result : ∀ payload, State.bindingResult
          (answered setup deadlines leaks control who action).execution.application handle payload =
            State.bindingResult control.execution.application handle payload := fun payload => by
        simp only [State.bindingResult, lookup]
      simp only [packetContent]
      cases nodeView setup.programOrderGraph event with
      | bind owner payload => exact congrArg (fun value => decodeEventAction setup.program event
          (cast _ (some value))) (result payload)
      | sample | resolve => rfl

variable (omits) in
/-- **A refused packet**: the open event is the player's, who has followed the rules, and a packet
was sent for it with a choice that the program does not offer. -/
structure Refused (h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History)
    (control : (application setup deadlines leaks).Control) (point : ProtocolState setup.program)
    (who : Player) : Prop extends Ends h control where
  decoded : decodedPoint setup control.execution.application.config = some point
  kept : ProtocolState.RegularFor who setup.program point
  owned : ∃ event, control.execution.application.config.cut.Ready event ∧
    setup.programOrderGraph.actor? event = some who
  lost : ∃ choice, sentChoice? control = some choice ∧ ∀ action ∈ choice, action ∉
    ProtocolView.offered omits who setup.program (ProtocolState.observe who setup.program point)

/-- A packet that takes a player at its turn off the program is refused. -/
theorem AtTurn.refused {event : setup.programOrderGraph.EventId}
    (turn : AtTurn O h control x point who event)
    {submission : (application setup deadlines leaks).Submission}
    (named : submission.prepared.packet.event? setup.programOrderGraph = some event)
    (state : later.state = some (answered setup deadlines leaks control who ⟨some submission⟩))
    (lost : stand O (some (answered setup deadlines leaks control who ⟨some submission⟩)) = none) :
    Refused omits later (answered setup deadlines leaks control who ⟨some submission⟩) point
      who := by
  have config := (reactive_respond_application deadlines leaks control.execution who
    ⟨some submission⟩).1
  rw [turn.submitted named, Option.map_eq_none_iff] at lost
  refine ⟨⟨state⟩, (congrArg (decodedPoint setup) config).trans turn.decoded,
    turn.sound who fun gone => turn.active turn.ready turn.owned
      ((mem_disqualified_of_decoded turn.decoded).mp gone),
        ⟨event, config ▸ turn.ready, turn.owned⟩,
    _, congrArg (Option.map _) (turn.openPacket_submitted named), fun action chosen offered => ?_⟩
  obtain ⟨_, moved, _⟩ := ahead?_of_offered (O := O) turn.state turn.acts (choice := some action)
    (by rw [turn.state]; exact ⟨turn.acts, offered⟩)
  cases lost.symm.trans ((congrArg (ahead? O x) chosen).trans moved)

namespace Refused

variable (refused : Refused omits h control point who)
include refused

/-- **A player owes for a choice that is not offered**, once the event completes with it. -/
theorem owes_of_completes {event : setup.programOrderGraph.EventId}
    (acts : setup.programOrderGraph.actor? event = some who) {choice : Option (OwnAction Player L)}
    {handle : Option (Handle setup.programOrderGraph)}
    {onLedger : Ledger.State setup.programOrderGraph}
    (completes : Completes control.execution.application onLedger event choice handle)
    (never : ∀ action ∈ choice, action ∉ ProtocolView.offered omits who setup.program
      (ProtocolState.observe who setup.program point))
    {after : (application setup deadlines leaks).Control}
    (drained : after.execution.application = onLedger.drain) : Owing who (some after) := by
  obtain ⟨⟨ready, action, rfl, member⟩, _, _, _⟩ := completes
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
    (bounds.onePacketMenu deadlines leaks) horizon builder refused.trace control rfl
  obtain ⟨successor, reached⟩ := residual.step event ready action onLedger.config member
  rw [Option.some.inj ((decodedPoint_eq residual).symm.trans refused.decoded)] at reached
  have owes : DecodedHolds (ProtocolState.OwesFailure who setup.program) (rank + 1)
      onLedger.config := by
    intro next decoded
    obtain rfl := Option.some.inj (successor.decode.symm.trans decoded)
    refine (ProtocolState.regularFor_step who setup.program point _ _
      refused.kept reached).resolve_left fun after => ?_
    obtain ⟨act, decode, offered⟩ := ProtocolState.offered_of_decode_regularFor
      setup.program event.val _ _ _ _ _ _ _ point event.isLt who action _
      (decodedPoint_decode ready refused.decoded) refused.kept
      ((eventOwner?_eq_actor setup.program event).trans acts) reached after
    exact never act decode (ProtocolView.offered_mono omits who setup.program _ offered)
  have path := successor.decodedHolds_path (owesFailure_stepClosed who) owes
    onLedger.drain_graph_steps
  rw [← drained] at path
  exact path

/-- A step that completes no event and submits no packet leaves the packet refused. -/
theorem undisturbed {after : (application setup deadlines leaks).Control}
    (state : later.state = some after) (same : Undisturbed control after) :
    Refused omits later after point who where
  current := state
  decoded := by rw [same.config]; exact refused.decoded
  kept := refused.kept
  owned := by rw [same.config]; exact refused.owned
  lost := by rw [same.sentChoice?_eq]; exact refused.lost

end Refused

/-- **A packet stays refused until its event completes or expires**, and then its sender
owes a failure. -/
theorem Refused.persists (refused : Refused omits h control point who)
    (wellFormed : setup.WellFormed)
    (moved : later ≠ (onePacketProtocol setup deadlines leaks bounds horizon
      builder).initHistory) (prior : later.prior = h) :
    (∃ after, Refused omits later after point who) ∨
      Owing who later.state := by
  classical
  obtain ⟨_, chosen, never⟩ := refused.lost
  obtain ⟨message, sent, rfl⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨event, ready, acts⟩ := refused.owned
  rcases refused.later_cases moved prior with ⟨other, action, _, _, state⟩ |
    ⟨remaining, execution, command, next, rfl, reached, state⟩
  · have config := (reactive_respond_application deadlines leaks control.execution other action).1
    exact Or.inl ⟨_, ⟨state⟩, (congrArg (decodedPoint setup) config).trans refused.decoded,
      refused.kept, ⟨event, config ▸ ready, acts⟩, _,
      refused.sentChoice?_answered chosen other action, never⟩
  have undisturbed : next.application.config = execution.application.config →
      next.application.candidates = execution.application.candidates →
        next.network.inputs = execution.network.inputs →
          (∃ after, Refused omits later after point who) ∨ Owing who later.state :=
    fun config candidates inputs =>
      Or.inl ⟨_, refused.undisturbed state ⟨config, candidates, inputs⟩⟩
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
          have still : execution.includePending (application setup deadlines leaks) id =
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
          have verdict : (application setup deadlines leaks).handle execution.application other =
              (handle deadlines execution.application ⟨other.id, other.payload.packet⟩).map
                State.drain := ite_eq_left valid.1
          cases handled : handle deadlines execution.application
              ⟨other.id, other.payload.packet⟩ with
          | none =>
              have after : (execution.includePending (application setup deadlines leaks)
                  id).application = execution.application := by
                simp only [ReactiveApplication.Execution.includePending, network, verdict, handled,
                  Option.map_none, Option.getD_none]
              have packets : (execution.includePending (application setup deadlines leaks)
                  id).network = (execution.network.includePending id).2 := by
                simp only [ReactiveApplication.Execution.includePending, network]
              subst same
              exact undisturbed (congrArg (·.config) after) (congrArg (·.candidates) after)
                ((congrArg (·.inputs) packets).trans inputs)
          | some onLedger =>
              obtain ⟨name, named, opened, _⟩ := open_of_handle handled
              obtain rfl := setup.programOrderGraph.sequentialize_ready_unique _ opened ready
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
              execution.application.publicView.Due deadlines name ∧
                (setup.programOrderGraph.actor? name).isSome
          · obtain rfl := setup.programOrderGraph.sequentialize_ready_unique _
              ((execution.application.publicView_eventReady name).mp failing.1) ready
            exact Or.inr (owing_of_disqualified wellFormed state
              (expired_disqualified failing.1 failing.2.1 acts reached))
          · obtain rfl := refused.environmentStep_idle (.expire name) (congrArg PMF.pure
              (State.expire_still deadlines execution.application name failing)) reached
            exact undisturbed rfl rfl rfl
      | executeSample name =>
          by_cases samples : execution.application.publicView.EventReady name ∧
              setup.programOrderGraph.actor? name = none
          · cases (refused.openPacket_sample ((execution.application.publicView_eventReady
              name).mp samples.1) samples.2).symm.trans sent
          · obtain rfl := refused.environmentStep_idle (.executeSample name)
              (State.executeSample_still execution.application name samples) reached
            exact undisturbed rfl rfl rfl

variable (omits) in
/-- The player has failed on the ledger: it owes a failure, or its packet was refused. -/
def Failing (who : Player)
    (h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History) : Prop :=
  Owing who h.state ∨ ∃ control point, Refused omits h control point who

/-- **Whoever has failed stays so.** -/
theorem Failing.persists (failing : Failing omits who h) (wellFormed : setup.WellFormed)
    (moved : later ≠ (onePacketProtocol setup deadlines leaks bounds horizon
      builder).initHistory) (prior : later.prior = h) : Failing omits who later := by
  rcases failing with owes | ⟨_, point, refused⟩
  · subst prior
    obtain ⟨_, _, _, reached, here⟩ := History.exists_extend moved rfl
    rw [here]
    exact .inl (decodedHolds_transition (owesFailure_stepClosed who) _ _ _ _ _ _ owes reached)
  · exact (refused.persists wellFormed moved prior).elim (fun ⟨after, still⟩ =>
      .inr ⟨after, point, still⟩) .inl

section Whole

/-- As long as nobody has failed, every packet was sent at a turn of its sender. -/
theorem Ends.orderly (ends : Ends h control)
    (clear : control.execution.application.config.disqualified = ∅) :
    Orderly setup deadlines leaks (some control) := by
  intro r ledger who turn recorded message emitted
  obtain rfl := Option.some.inj ledger
  obtain ⟨entry, member, rfl⟩ := List.mem_map.mp recorded
  have output : message ∈ (application setup deadlines leaks).outputs
      (control.execution.logs who) := List.mem_filterMap.mpr ⟨entry, member, emitted⟩
  rw [← ends.facts.inputs who] at output
  have verdict := (countPermits_eq_true_iff _ _).mp
    (ends.clean.2 message (List.mem_filter.mp output).1)
  obtain ⟨event, named, _⟩ := (EnvelopeContent.credentialValid_iff _).mp verdict.1
  refine ⟨event, named, onePacket_ownSubmissionsAtTurn bounds ends.trace
    (clear ▸ Finset.notMem_empty who) entry member event ?_⟩
  rw [submittedEvent_eq_recalled_emission deadlines leaks _ _ _ ends.rawTrace _ entry member,
    show entry.emitted = some message from emitted]
  exact named

/-- If players may not omit actions, and nobody owes a failure, then the completed events replay to
a history of the program. -/
theorem Ends.exists_replayed (ends : Ends h control) (O : ProgramOutline setup false)
    (decoded : decodedPoint setup control.execution.application.config = some point)
    (free : ∀ who, ¬ ProtocolState.OwesFailure who setup.program point) :
    ∃ x : setup.abstractProtocol.History, Replayed (omits := false) h control x point := by
  obtain ⟨x, played⟩ := exists_abstractHistory_of_debtFree O.wellFormed h.trace control
    ends.current fun point' decoded' => by
      obtain rfl := Option.some.inj (decoded.symm.trans decoded')
      exact free
  rw [ends.current] at played
  have orderly := ends.orderly (Finset.eq_empty_of_forall_notMem fun who gone => by
    rw [← mem_disqualified_of_decoded decoded,
      O.disqualified_eq_empty rfl (played.trans decoded)] at gone
    exact Finset.notMem_empty who gone)
  obtain ⟨point', stands⟩ := replayed_of_played (O := O) ends.current orderly played
  obtain rfl := Option.some.inj (decoded.symm.trans stands.decoded)
  exact ⟨x, stands⟩

/-- **If players may not omit actions, then a history leaves the program exactly if somebody has
failed.** -/
theorem stand_eq_none_iff (O : ProgramOutline setup false) :
    stand O h.state = none ↔ ∃ who, Failing false who h := by
  constructor
  · intro lost
    by_contra free
    cases current : h.state with
    | none => rw [current, stand_none] at lost; cases lost
    | some control =>
        obtain ⟨_, ⟨residual⟩⟩ := protocol_sourceResidual (failureProfile setup.program)
          (bounds.onePacketMenu deadlines leaks) horizon builder h.trace control current
        have decoded := decodedPoint_eq residual
        obtain ⟨x, stands⟩ := Ends.exists_replayed ⟨current⟩ O decoded fun who owes =>
          free ⟨who, .inl (owing_of_owes current decoded owes)⟩
        rw [current, stand_of_played stands.orderly stands.played, Option.map_eq_none_iff,
          withSent] at lost
        cases sent : sentChoice? control with
        | none => rw [sent] at lost; cases lost
        | some choice =>
            rw [sent] at lost
            obtain ⟨message, opened, _⟩ := Option.map_eq_some_iff.mp sent
            obtain ⟨input, event, named, ready⟩ := openPacket_names opened
            have ready := (control.execution.application.publicView_eventReady event).mp ready
            have owned := ((countPermits_eq_true_iff _ _).mp
              (stands.clean.2 message input)).2.1.actor named
            have acts := stands.acting ready owned
            refine free ⟨message.sender, .inr ⟨control, _, ⟨current⟩, stands.decoded,
              stands.sound _ fun gone => stands.active ready owned
                ((mem_disqualified_of_decoded stands.decoded).mp gone),
              ⟨event, ready, owned⟩, _, sent, fun action chosen offered => ?_⟩⟩
            obtain ⟨_, moved, _⟩ := ahead?_of_offered (O := O) stands.state acts
              (choice := some action) (by rw [stands.state]; exact ⟨acts, offered⟩)
            cases lost.symm.trans ((congrArg (ahead? O x) chosen).trans moved)
  · rintro ⟨who, failing⟩
    refine Option.eq_none_iff_forall_ne_some.mpr fun ⟨y, d⟩ found => ?_
    cases current : h.state with
    | none =>
        rcases failing with owes | ⟨_, _, refused⟩
        · rw [current] at owes
          exact owes.elim
        · cases current.symm.trans refused.current
    | some control =>
        rw [current] at found
        obtain ⟨_, x, point, stands, sent⟩ := stand_eq_some current found
        rcases failing with owes | ⟨_, point', refused⟩
        · rw [current] at owes
          obtain ⟨_, ⟨residual⟩, holds⟩ := owes
          refine ProtocolState.Regular.not_owesFailure who _ _ (setup.regular_of_history
            O.wellFormed x.trace point stands.state) (holds point ?_)
          exact residual.decode.trans ((decodedPoint_eq residual).symm.trans stands.decoded)
        · obtain rfl := Option.some.inj (current.symm.trans refused.current)
          obtain rfl := Option.some.inj (stands.decoded.symm.trans refused.decoded)
          obtain ⟨event, ready, owned⟩ := refused.owned
          obtain ⟨choice, chosen, never⟩ := refused.lost
          have moved : ahead? O x choice = some y := by
            rw [withSent, chosen] at sent
            exact sent
          have acts := stands.acting ready owned
          have offered := offered_of_ahead? stands.state acts moved
          rw [stands.state] at offered
          cases choice with
          | none => exact offered acts
          | some action => exact never action rfl offered.2

/-- **If players may not omit actions, then where a history stands can be read from its last
state.** -/
theorem place_eq_stand (O : ProgramOutline setup false)
    (h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History) :
    place O h = stand O h.state := by
  refine History.readAll_eq (fun later lost => ?_) h
  by_cases moved : later = (onePacketProtocol setup deadlines leaks bounds horizon
      builder).initHistory
  · subst moved
    exact lost
  · obtain ⟨who, failing⟩ := (stand_eq_none_iff O).mp lost
    exact (stand_eq_none_iff O).mpr ⟨who, failing.persists O.wellFormed moved rfl⟩

/-- A history in which nothing was sent for the open event stands where its completed events have
replayed to. -/
theorem Replayed.stands_of_unsent {x : setup.abstractProtocol.History}
    (stands : Replayed (omits := false) h control x point) (O : ProgramOutline setup false)
    (unsent : openPacket control.execution.network.inputs
      control.execution.application.publicView = none) : Stands O h control x point x :=
  ⟨stands, by
    rw [place_eq_stand, stands.current, stand_of_played stands.orderly stands.played, withSent,
      sentChoice?, unsent]
    rfl⟩

end Whole

end Vegas
