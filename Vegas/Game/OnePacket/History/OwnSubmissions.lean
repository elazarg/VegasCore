module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.CanonicalPermits
public import Vegas.Game.OnePacket.Choice.PendingEvent
public import Vegas.Game.OnePacket.History.ActorRecord
public import Vegas.Game.OnePacket.History.OperationalReads
public import Vegas.Game.OnePacket.Replay.Points

@[expose] public section

/-! # A player submits once, at its turn

A response of the one-packet game carries the token of its event, which is issued only when all
earlier events are complete. So at a history that decodes to an intended point, every packet of a
player was sent at the player's turn (`Vegas.onePacket_ownSubmissionsAtTurn`). The menu offers no
second packet for an event (`Vegas.onePacket_recorded_not_offered`). So a player without a pending
event has only one choice, which is silence (`Vegas.onePacket_choice_subsingleton_of_no_pending`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

section OwnTurn

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable (setup timeouts leaks) in
/-- **The own-turn record.** The configuration decodes at a prefix, and every
own submission of a player was made at its turn at its event, or that player
owes a failure at the decoded point. -/
def OwnTurnRecord (profile : BehavioralProfile setup.program)
    (execution : (application setup timeouts leaks).Execution) : Prop :=
  ∃ rank, Nonempty (SourceResidual setup profile rank execution.application.config) ∧
    ∀ who, ∀ entry ∈ execution.logs who, ∀ event,
      (submittedEvent? timeouts) leaks entry.action = some event →
        entry.beforeView.application.publicView.ownTurn? who = some event ∨
        DecodedHolds (ProtocolState.OwesFailure who setup.program) rank
          execution.application.config

variable [Fintype Player] (bounds : MessageBounds setup.informationGraph)

variable {bounds} in
open EventGraph in
/-- A one-packet submission names the event at its sender's turn, or a completed
event of the sender for which the sender has no packet on the ledger. -/
theorem submission_atTurn_or_unsent {horizon remaining : Nat} {who : Player}
    {scheduler : (application setup timeouts leaks).Scheduler}
    {execution : (application setup timeouts leaks).Execution}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some ⟨remaining, some who, execution⟩))
    (action : (application setup timeouts leaks).Action)
    (member : action ∈ bounds.onePacketActions timeouts leaks who (execution.logs who)
      (execution.observe (application setup timeouts leaks) who))
    (event : setup.informationGraph.EventId)
    (submitted : (submittedEvent? timeouts) leaks action = some event) :
    execution.application.publicView.ownTurn? who = some event ∨
      (event ∈ execution.application.config.cut.completed ∧
        setup.informationGraph.actor? event = some who ∧
        ∀ message ∈ execution.network.ledger, message.sender = who →
          message.payload.call.event? setup.informationGraph ≠ some event) := by
  let app := application setup timeouts leaks
  rcases ((bounds.mem_onePacketActions timeouts leaks who _ _ action).mp member).2 with
    silent | ⟨material, transmits, permitted⟩
  · unfold EventGraphRuntime.submittedEvent? at submitted
    rw [silent] at submitted
    cases submitted
  have materialNamed : material.call.packet.event? setup.informationGraph = some event := by
    unfold EventGraphRuntime.submittedEvent? at submitted
    rw [transmits] at submitted
    exact submitted
  obtain ⟨inputRecall, serialRecall, _⟩ := (countRecall_history timeouts) leaks trace
  have facts := legalFacts setup leaks horizon scheduler ⟨remaining, some who, execution⟩ trace
  set envelope := (localEnvelope timeouts) leaks who (execution.logs who)
    (execution.observe app who) material with envelopeEq
  obtain ⟨tokenValid, correct, first⟩ := (countPermits_eq_true_iff _ _).mp permitted
  obtain ⟨named, namedEvent, tokenEq⟩ := (WitnessedPacket.tokenValid_iff _).mp tokenValid
  have sameEvent : named = event := by
    have call : envelope.payload.call = material.call.packet := rfl
    rw [call, materialNamed] at namedEvent
    exact (Option.some.inj namedEvent).symm
  subst sameEvent
  have sender : envelope.sender = who := rfl
  have actor := correct.actor namedEvent
  rw [sender] at actor
  have issued : ∀ predecessor ∈ setup.informationGraph.order.predecessors named,
      predecessor ∈ execution.application.config.cut.completed := by
    have token : execution.application.publicView.tokenFor envelope.payload.call =
        some ⟨named⟩ := tokenEq
    unfold PublicView.tokenFor at token
    rw [namedEvent, Option.bind_some] at token
    obtain ⟨_, complete⟩ := (PublicView.readinessToken?_eq_some_iff _ named ⟨named⟩).mp token
    intro predecessor predecessorMember
    exact (execution.application.config.history_exact predecessor).mp
      (complete predecessor predecessorMember)
  by_cases completed : named ∈ execution.application.config.cut.completed
  · refine Or.inr ⟨completed, actor, fun message onLedger messageSender messageNamed => ?_⟩
    obtain ⟨entry, recorded, material, _transmission, emitted, _packet⟩ :=
      facts.provenance.ledger message onLedger
    have recalled : message ∈ app.outputs (execution.logs who) := by
      exact List.mem_filterMap.mpr ⟨entry, messageSender ▸ recorded, emitted⟩
    have emitted : message ∈ execution.network.inputs := by
      rw [← inputRecall who] at recalled
      exact (List.mem_filter.mp recalled).1
    have lower : message.id.2 < envelope.id.2 := by
      have bound := facts.serials.inputs message emitted
      change message.id.2 < execution.network.nextSerial message.sender at bound
      rw [messageSender, serialRecall who] at bound
      exact bound
    exact first message ⟨recalled, messageSender.trans sender.symm, lower⟩
      (messageNamed.trans namedEvent.symm)
  · left
    have ready : execution.application.config.cut.Ready named := ⟨completed, issued⟩
    refine PublicView.ownTurn?_of_ownTurn _ who named
      ⟨(execution.application.publicView_eventReady named).mpr ready, actor,
        fun other otherReady _ => ?_⟩
    exact setup.informationGraph.sequentialize_ready_unique _
      ((execution.application.publicView_eventReady other).mp otherReady) ready

/-- **A one-packet submission is at its owner's turn, or the owner owes.** At a
history of the one-packet game, every transmitting one-packet response of
`who` names an event at `who`'s turn, or `who` owes a failure at the decoded
point. -/
theorem onePacket_submission_atTurn {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler} (profile : BehavioralProfile
      setup.program)
    {rank remaining : Nat} {who : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace
      (some ⟨remaining, some who, execution⟩))
    (residual : SourceResidual setup profile rank execution.application.config)
    (action : (application setup timeouts leaks).Action)
    (member : action ∈ bounds.onePacketActions timeouts leaks who (execution.logs who)
      (execution.observe (application setup timeouts leaks) who))
    (event : setup.informationGraph.EventId)
    (submitted : (submittedEvent? timeouts) leaks action = some event) :
    execution.application.publicView.ownTurn? who = some event ∨
      DecodedHolds (ProtocolState.OwesFailure who setup.program) rank
        execution.application.config := by
  rcases submission_atTurn_or_unsent (timeouts := timeouts) trace action member event submitted with
    turn | ⟨completed, actor, unsent⟩
  · exact Or.inl turn
  · obtain ⟨recordRank, ⟨recordResidual⟩, record⟩ :=
      actorRecord_history (timeouts := timeouts) profile horizon scheduler trace
    have sameRank := recordResidual.checkpoint.ordered.unique residual.checkpoint.ordered
    subst sameRank
    rcases record event completed who actor with
      ⟨message, onLedger, _, messageNamed, messageSender⟩ | owed
    · exact (unsent message onLedger messageSender messageNamed).elim
    · exact Or.inr owed

/-- **The own-turn record holds along one-packet histories.** At every history
of the one-packet game, under every scheduler, every own submission of a player
was made at its turn at its event, or that player owes a failure at the decoded
point. -/
theorem ownTurnRecord_history (profile : BehavioralProfile setup.program) (horizon : Nat)
    (scheduler : (application setup timeouts leaks).Scheduler) :
    ∀ {state} (_ : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
        horizon scheduler).Trace state) (control : (application setup timeouts leaks).Control),
      state = some control → OwnTurnRecord setup timeouts leaks profile control.execution := by
  let app := application setup timeouts leaks
  let menu := bounds.onePacketMenu timeouts leaks
  intro state trace
  induction trace with
  | start => intro _ initialized; cases initialized
  | @extend before after prior joint legal realized ih =>
      intro control current
      subst current
      cases before with
      | none =>
          change some control ∈ ((initialDistribution setup).map fun state =>
            some ⟨horizon, none, ReactiveApplication.Execution.initial app state⟩).support
            at realized
          obtain ⟨state, supported, same⟩ := PMF.support_map .. ▸ realized
          cases Option.some.inj same
          obtain ⟨initial, _, rfl⟩ := PMF.support_map .. ▸ supported
          exact ⟨0, ⟨SourceResidual.initial setup profile initial⟩,
            fun _ _ member => (List.not_mem_nil member).elim⟩
      | some previous =>
          obtain ⟨rank, ⟨residual⟩, record⟩ := ih previous rfl
          have rawPrior := menu.toRawTrace (initialDistribution setup) horizon scheduler prior
          rcases previous with ⟨remaining, actor, execution⟩
          cases actor with
          | some who =>
              have localLegal := legal.2 who
              cases selected : joint who with
              | none =>
                  simp [selected, ReactiveApplication.ResponseMenu.protocol,
                    ReactiveApplication.actor] at localLegal
              | some action =>
                  rw [selected] at localLegal
                  have chosen : action ∈ bounds.onePacketActions timeouts leaks who
                      (execution.logs who) (execution.observe app who) := localLegal.2
                  have responded : some control = some (⟨remaining, none,
                      execution.respond app who action⟩ : app.Control) := by
                    change some control ∈ (PMF.pure (some (⟨remaining, none,
                      execution.respond app who ((joint who).getD ⟨none⟩)⟩ : app.Control))).support
                      at realized
                    rw [selected, Option.getD_some, PMF.mem_support_pure_iff] at realized
                    exact realized
                  cases Option.some.inj responded
                  have configEq :=
                    ((reactive_respond_application timeouts) leaks execution who action).1
                  refine ⟨rank, ⟨configEq ▸ residual⟩, fun observer entry entryMember event
                    submitted => ?_⟩
                  change entry ∈ (execution.respond app who action).logs observer at entryMember
                  change _ ∨ DecodedHolds _ rank
                    (execution.respond app who action).application.config
                  rw [configEq]
                  rw [(respond_recall timeouts) leaks execution who observer action]
                    at entryMember
                  split at entryMember
                  · rename_i same
                    subst same
                    rcases List.mem_append.mp entryMember with old | new
                    · exact record observer entry old event submitted
                    · cases List.mem_singleton.mp new
                      exact onePacket_submission_atTurn (timeouts := timeouts) bounds profile
                        rawPrior residual action
                        chosen event submitted
                  · exact record observer entry entryMember event submitted
          | none =>
              cases remaining with
              | zero =>
                  cases (PMF.mem_support_pure_iff _ _).mp realized
                  exact ⟨rank, ⟨residual⟩, record⟩
              | succ remaining =>
                  obtain ⟨command, _, moved⟩ :=
                    Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ realized)
                  obtain ⟨next, reached, nextEq⟩ := PMF.support_map .. ▸ moved
                  cases nextEq
                  have recallEq := app.environmentStep_recall execution next command reached
                  have path := ((reactiveApplication_graphSteps timeouts) leaks).environmentStep
                    execution next command reached
                  obtain ⟨nextRank, ⟨nextResidual⟩⟩ := residual.path path
                  refine ⟨nextRank, ⟨nextResidual⟩, fun who entry entryMember event submitted =>
                    ?_⟩
                  change entry ∈ next.logs who at entryMember
                  rw [recallEq] at entryMember
                  rcases record who entry entryMember event submitted with turn | owed
                  · exact Or.inl turn
                  · obtain ⟨owedRank, ⟨owedResidual⟩, holds⟩ :=
                      residual.decodedHolds_path (owesFailure_stepClosed who) owed path
                    have same := owedResidual.checkpoint.ordered.unique
                      nextResidual.checkpoint.ordered
                    exact Or.inr (by simpa only [same] using holds)

/-- **Own submissions at intended points are at the owner's turns.** At a
history of the one-packet game whose configuration decodes at its completed
prefix to a point of the intended game, every own submission of every player
was made at its turn at its event. -/
theorem onePacket_ownSubmissionsAtTurn {horizon : Nat}
    {scheduler : (application setup timeouts leaks).Scheduler}
    {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    {rank : Nat} (ordered : control.execution.application.config.cut.IsPrefix rank)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank control.execution.application.config = some point)
    (intendedPoint : ProtocolState.Intended setup.program point) (who : Player) :
    OwnSubmissionsAtTurn timeouts leaks control.execution who := by
  obtain ⟨recordRank, ⟨residual⟩, record⟩ := ownTurnRecord_history (timeouts := timeouts) bounds
    (failureProfile setup.program) horizon scheduler trace control rfl
  have sameRank := EventOrder.Cut.IsPrefix.unique residual.checkpoint.ordered ordered
  subst sameRank
  intro entry member event submitted
  rcases record who entry member event submitted with turn | owed
  · exact turn
  · exact (ProtocolState.Intended.not_owesFailure who setup.program point intendedPoint
      (owed point decoded)).elim

end OwnTurn

section Silence

variable {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  [Fintype Player] {bounds : MessageBounds setup.informationGraph}
  {initial : PMF (application setup timeouts leaks).State} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **No second packet.** Along every history of the one-packet game, the menu
offers no packet naming an event the player's recall has submitted for. -/
theorem onePacket_recorded_not_offered {control : (application setup timeouts leaks).Control}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
      scheduler).Trace (some control))
    (who : Player) (event : setup.informationGraph.EventId)
    (recorded : (eventRecorded timeouts) leaks (control.execution.logs who) event = true)
    (response : (application setup timeouts leaks).Action)
    (named : (submittedEvent? timeouts) leaks response = some event) :
    response ∉ bounds.onePacketActions timeouts leaks who (control.execution.logs who)
      (control.execution.observe (application setup timeouts leaks) who) := by
  intro member
  have rawTrace : ((application setup timeouts leaks).protocol (initialDistribution setup) horizon
    scheduler).Trace
      (some control) :=
    (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup) horizon scheduler
      trace
  unfold EventGraphRuntime.submittedEvent? at named
  cases sends : response.transmission with
  | none =>
      rw [sends] at named
      cases named
  | some material =>
      rw [sends] at named
      dsimp only at named
      obtain ⟨entry, entryMember, submitted⟩ := List.any_eq_true.mp recorded
      have submittedEq := of_decide_eq_true submitted
      unfold EventGraphRuntime.submittedEvent? at submittedEq
      cases transmits : entry.action.transmission with
      | none =>
          rw [transmits] at submittedEq
          cases submittedEq
      | some earlier =>
          rw [transmits] at submittedEq
          dsimp only at submittedEq
          obtain ⟨message, emits, call⟩ := (transmissionsEmitted_serviceInvariant (timeouts :=
            timeouts) scheduler).history
            (initialDistribution setup) horizon (fun _ _ _ _ member =>
              (List.not_mem_nil member).elim)
            rawTrace who entry entryMember earlier transmits
          have output : message ∈ (application setup timeouts leaks).outputs
              (control.execution.logs who) :=
            List.mem_filterMap.mpr ⟨entry, entryMember, emits⟩
          obtain ⟨_, permitted⟩ := (bounds.mem_onePacketActions timeouts leaks who _ _
            response).mp member
          have verdict : CountPermits ((application setup timeouts leaks).outputs
              (control.execution.logs who))
              ((localEnvelope timeouts) leaks who (control.execution.logs who)
                (control.execution.observe (application setup timeouts leaks) who) material) := by
            rcases permitted with silent | ⟨other, otherSends, counted⟩
            · rw [sends] at silent
              cases silent
            · rw [sends] at otherSends
              cases Option.some.inj otherSends
              exact (countPermits_eq_true_iff _ _).mp counted
          have recalled := (countRecall_history timeouts) leaks rawTrace
          have callEq : ((localEnvelope timeouts) leaks who (control.execution.logs who)
              (control.execution.observe (application setup timeouts leaks) who)
                material).payload.call =
              material.call.packet := rfl
          have first := verdict.2.2 message
          rw [(localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1
            recalled.2.1 who material] at first
          apply first (earlierOwnPacket_of_output rawTrace who _ message output)
          rw [call, submittedEq]
          rw [(localEnvelope_eq_of_recall timeouts) leaks control.execution recalled.1
            recalled.2.1 who material] at callEq
          rw [callEq, named]

end Silence

section Choices

variable [Fintype Player] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph}

local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun native : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config native) = ∅)

/-- At a decoded intended point with no pending event, the one-packet menu
forces silence. This holds for every legal policy at the input. -/
theorem onePacket_response_eq_silence_of_no_pending
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {remaining : Nat} {owner : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some ⟨remaining, some owner, execution⟩))
    (point : ProtocolState setup.program)
    (decoded : decodedPoint setup execution.application.config = some point)
    (intended : ProtocolState.Intended setup.program point)
    (noPending : pendingEvent setup timeouts leaks owner (some (execution.logs owner,
      execution.observe (application setup timeouts leaks) owner)) = none)
    (response : (application setup timeouts leaks).Action)
    (offered : response ∈ bounds.onePacketActions timeouts leaks owner
      (execution.logs owner) (execution.observe (application setup timeouts leaks) owner)) :
    response = ⟨none⟩ := by
  have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace (initialDistribution setup)
    horizon scheduler trace
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts) (failureProfile
    setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler trace _ rfl
  have samePoint := Option.some.inj ((decodedPoint_eq residual).symm.trans decoded)
  subst point
  have records : ∀ event, execution.application.publicView.ownTurn? owner = some event →
      (eventRecorded timeouts) leaks (execution.logs owner) event = true := by
    intro event turn
    cases actual : (eventRecorded timeouts) leaks (execution.logs owner) event with
    | true => rfl
    | false =>
        have pending : pendingEvent setup timeouts leaks owner (some (execution.logs owner,
            execution.observe (application setup timeouts leaks) owner)) = some event :=
          pendingEvent_of_spec (timeouts := timeouts) turn actual
        rw [noPending] at pending
        cases pending
  have silent : response.transmission = none := by
    rcases ((bounds.mem_onePacketActions timeouts leaks owner _ _ response).mp
      offered).2 with
      silent | ⟨material, transmits, permitted⟩
    · exact silent
    · exfalso
      have valid := ((countPermits_eq_true_iff _ _).mp permitted).1
      obtain ⟨event, named, _⟩ := (WitnessedPacket.tokenValid_iff _).mp valid
      have submitted : (submittedEvent? timeouts) leaks response = some event := by
        unfold EventGraphRuntime.submittedEvent?
        rw [transmits]
        exact named
      have atTurn := onePacket_submission_atTurn (timeouts := timeouts) bounds (failureProfile
        setup.program) rawTrace
        residual response offered event submitted
      rcases atTurn with turn | owed
      · exact onePacket_recorded_not_offered (timeouts := timeouts) trace owner event (records event
          turn) response
          submitted offered
      · exact ProtocolState.Intended.not_owesFailure owner setup.program _ intended
          (owed _ residual.decode)
  cases response
  cases silent
  rfl

/-- Every legal response law is identical at an idle input of an intended point. -/
theorem onePacket_choice_subsingleton_of_no_pending
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {remaining : Nat} {owner : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some ⟨remaining, some owner, execution⟩))
    (point : ProtocolState setup.program)
    (decoded : decodedPoint setup execution.application.config = some point)
    (intended : ProtocolState.Intended setup.program point)
    (noPending : pendingEvent setup timeouts leaks owner (some (execution.logs owner,
      execution.observe (application setup timeouts leaks) owner)) = none) :
    Subsingleton ((onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice owner (some (execution.logs owner,
        execution.observe (application setup timeouts leaks) owner))) := by
  constructor
  intro first second
  apply Subtype.ext
  obtain ⟨left, leftOffered, leftValue⟩ := first.2
  obtain ⟨right, rightOffered, rightValue⟩ := second.2
  rw [leftValue, rightValue,
    onePacket_response_eq_silence_of_no_pending trace point decoded intended noPending left
      leftOffered,
    onePacket_response_eq_silence_of_no_pending trace point decoded intended noPending right
      rightOffered]

end Choices

end Vegas
