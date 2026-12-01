module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ExclusionStoppedBoundary
public import Vegas.Pending.ExclusionFailureOwners
public import Vegas.Game.OnePacket.Incentives.RareMainMass
public import Vegas.Game.OnePacket.Incentives.ForeignFailure
public import Vegas.Game.OnePacket.Incentives.DebtRouting
public import Vegas.Game.OnePacket.Incentives.RecordedSilence
public import Vegas.Game.OnePacket.History.SilenceMasses
public import GameTheoryExtensions.Analysis.Protocol.StoppedExitBound

@[expose] public section

/-! # Source-main first responses preserve actual counted regularity -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph}

local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun native : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config native) = ∅)

/-- A pending foreign callback cannot be late if the actual earlier first
response for that event used the canonical support with the inclusion margin. -/
theorem nonlate_of_main_first_responses
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment) (focal owner : Player)
    (different : owner ≠ focal)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    (control : (application setup timeouts leaks).Control)
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some control))
    (clear : control.execution.application.config.defaulted = ∅)
    (regular : RegularTrace setup timeouts leaks bounds horizon
      scheduler source focal trace)
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point)
    (main : ∀ {before : (application setup timeouts leaks).Control}
      (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
        (some before))
      (joint : Player → Option (application setup timeouts leaks).Action)
      (legal : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Legal
        (some before) joint) {next}
      (realized : next ∈ ((onePacketProtocol setup timeouts leaks bounds horizon scheduler).step
        (some before) ⟨joint, legal⟩).support),
      TracePrefix (prior.extend joint legal realized) trace →
      before.actor = some owner →
      ∀ event, pendingEvent setup timeouts leaks owner
        (some (control.execution.logs owner, control.execution.observe
          (application setup timeouts leaks) owner)) = some event →
      pendingEvent setup timeouts leaks owner
        (some (before.execution.logs owner, before.execution.observe
          (application setup timeouts leaks) owner)) = some event →
      MainActivationStep setup timeouts leaks bounds horizon scheduler source focal
        (some before) joint) :
    ¬ LateDelivery setup timeouts leaks owner (some (control.execution.logs owner,
      control.execution.observe (application setup timeouts leaks) owner)) := by
  rintro ⟨past, view, event, same, pending, entry, remembered, activated⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same.symm)
  obtain ⟨point, decoded, intended⟩ :=
    intended_of_clear_regular_notOwes (timeouts := timeouts) wellFormed source focal trace clear
      regular notOwed
  obtain ⟨rank, ⟨residual⟩⟩ := protocol_sourceResidual (timeouts := timeouts) (failureProfile
    setup.program)
    (bounds.onePacketMenu timeouts leaks) horizon scheduler trace control rfl
  have samePoint := Option.some.inj ((decodedPoint_eq residual).symm.trans decoded)
  subst point
  have submissions := onePacket_ownSubmissionsAtTurn (timeouts := timeouts) bounds trace
    residual.checkpoint.ordered _
    residual.decode intended owner
  obtain ⟨before, prior, response, joint, legal, realized, afterPrefix, acting, chosen,
    firstPending, never⟩ := firstActivation_response_prefix_of_recall (timeouts := timeouts) trace
      owner event
      ⟨entry, remembered, activated⟩ submissions
  have priorPrefix : TracePrefix prior trace :=
    (TracePrefix.extend .refl joint legal realized).trans afterPrefix
  have supportStep := main prior joint legal realized afterPrefix acting event pending firstPending
  have first : FirstActivation setup timeouts leaks owner (some (before.execution.logs owner,
      before.execution.observe (application setup timeouts leaks) owner)) :=
    ⟨before.execution.logs owner, before.execution.observe (application setup timeouts leaks)
      owner, event,
      rfl, firstPending, never⟩
  have supported := supportStep owner acting different first
  rw [chosen, Option.getD_some] at supported
  obtain ⟨earlierClear, earlierRegular, earlierNotOwed⟩ := clear_regular_notOwes_of_tracePrefix
    (timeouts := timeouts)
    wellFormed source focal owner different prior trace priorPrefix clear regular notOwed
  obtain ⟨earlyPoint, earlyDecoded, earlyIntended⟩ :=
    intended_of_clear_regular_notOwes (timeouts := timeouts) wellFormed source focal prior
      earlierClear earlierRegular
      earlierNotOwed
  have forced : ForcedState setup timeouts leaks owner (some before) :=
    (forcedState_iff_decodedPoint (timeouts := timeouts) before).mpr
      ⟨earlyPoint, earlyDecoded, forcedPoint_of_intended owner earlyIntended⟩
  have ownerNotOwed : ∀ point, decodedPoint setup before.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure owner setup.program point := by
    intro point pointDecoded
    cases Option.some.inj (earlyDecoded.symm.trans pointDecoded)
    exact ProtocolState.Intended.not_owesFailure owner setup.program earlyPoint earlyIntended
  have offered : response ∈ bounds.onePacketActions timeouts leaks owner
      (before.execution.logs owner) (before.execution.observe (application setup timeouts leaks)
        owner) :=
    (chosen ▸ legal.2 owner).2
  have selected : (responseChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler
      owner (some (before.execution.logs owner,
        before.execution.observe (application setup timeouts leaks) owner)) response).1 = some
          response := by
    simp only [responseChoice, dite_eq_left offered]
  have named : (submittedEvent? timeouts) leaks response = some event := by
    rcases before with ⟨remaining, actor, execution⟩
    dsimp only at acting
    subst actor
    have fits := firstActivation_inclusionFits_of_counted_opportunity setup timeouts leaks bounds
      horizon
      scheduler delay bound opportunity timely prior rfl earlierClear event
      (pendingEvent_spec (timeouts := timeouts) firstPending).1 never
    obtain ⟨action, material, canonical, sends, _⟩ := honestChoice_canonical_of_debtFree (timeouts
      := timeouts) wellFormed
      covers capacity source prior owner forced ownerNotOwed event firstPending bound fits _
      supported
    have responseEq := Option.some.inj (selected.symm.trans canonical)
    rw [responseEq]
    rcases canonical_silentOrNames (timeouts := timeouts) owner (execution.logs owner)
      (execution.observe (application setup timeouts leaks) owner) event action with silent | names
    · rw [sends] at silent
      cases silent
    · exact names
  let recordedEntry := respondEntry timeouts leaks before.execution owner response
  have initialRecord := recordsEntry_respond (timeouts := timeouts) before.execution owner response
    before.remaining none
  have laterRecord : ∀ {state}
      {later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state},
      TracePrefix (prior.extend joint legal realized) later →
        RecordsEntry setup timeouts leaks owner recordedEntry state := by
    intro state later laterPrefix
    induction laterPrefix with
    | refl => exact initialRecord
    | @extend first second earlier isPrefix actions allowed reached ih =>
        exact recordsEntry_transition (timeouts := timeouts) owner recordedEntry
          (initialDistribution setup)
          horizon scheduler
          first second actions ih reached
  obtain ⟨earlier, later, split⟩ := laterRecord afterPrefix
  have recorded :
      (eventRecorded timeouts) leaks (control.execution.logs owner) event = true :=
    ((eventRecorded_iff timeouts) leaks (control.execution.logs owner) event).mpr
      ⟨recordedEntry, by rw [split]; exact List.mem_append_right _ (List.mem_cons_self ..), named⟩
  rw [(pendingEvent_spec (timeouts := timeouts) pending).2.2.2] at recorded
  cases recorded

/-- At a clear regular prefix before focal debt, previous source-main foreign
first callbacks prevent the current foreign callback from being a late delivery.
The comparison begins at an actual focal source turn. -/
theorem nonlate_of_mainActivationTraceAfter
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment) (focal owner : Player)
    (different : owner ≠ focal)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    (start control : (application setup timeouts leaks).Control)
    (startTrace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some start))
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some control))
    (startPrefix : TracePrefix startTrace trace)
    (current : setup.informationGraph.EventId)
    (turn : start.execution.application.publicView.ownTurn? focal = some current)
    (clear : control.execution.application.config.defaulted = ∅)
    (regular : RegularTrace setup timeouts leaks bounds horizon
      scheduler source focal trace)
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point)
    (main : MainActivationTraceAfter setup timeouts leaks bounds horizon
      scheduler source focal
      startTrace.length trace) :
    ¬ LateDelivery setup timeouts leaks owner (some (control.execution.logs owner,
      control.execution.observe (application setup timeouts leaks) owner)) := by
  apply nonlate_of_main_first_responses wellFormed covers capacity source focal owner different
    opportunity timely control trace clear regular notOwed
  intro before prior joint legal _ realized afterPrefix _ event pending firstPending
  have ready := (control.execution.application.publicView_eventReady event).mp
    (pendingEvent_spec (timeouts := timeouts) pending).2.1
  have owned := (pendingEvent_spec (timeouts := timeouts) pending).2.2.1
  have unfinished : event ∉ start.execution.application.config.cut.completed := by
    intro completed
    obtain ⟨value, output⟩ := Option.isSome_iff_exists.mp
      ((start.execution.application.config.output_available event).mpr completed)
    have stored : start.execution.application.config.store (.inr event) = some value := output
    have retained := storedValue_of_tracePrefix (timeouts := timeouts) startTrace startPrefix (.inr
      event) value stored
    change control.execution.application.config.outputs event = some value at retained
    exact ready.1 ((control.execution.application.config.output_available event).mp
      (by rw [retained]; rfl))
  have priorPrefix : TracePrefix prior trace :=
    (TracePrefix.extend .refl joint legal realized).trans afterPrefix
  have readyBefore := (before.execution.application.publicView_eventReady event).mp
    (pendingEvent_spec (timeouts := timeouts) firstPending).2.1
  have future := foreign_ready_prefix_after_ownTurn (timeouts := timeouts) startTrace prior
    startPrefix priorPrefix focal
    owner different current event turn owned unfinished readyBefore
  exact mainActivationStep_of_tracePrefix (timeouts := timeouts) source focal
    startTrace.length prior joint
    legal realized afterPrefix main future.length_le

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

private theorem main_of_no_pending
    (source : setup.intendedModel.BehavioralAssessment)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {remaining : Nat} {owner : Player} {execution : (application setup timeouts leaks).Execution}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some ⟨remaining, some owner, execution⟩))
    (point : ProtocolState setup.program)
    (decoded : decodedPoint setup execution.application.config = some point)
    (intended : ProtocolState.Intended setup.program point)
    (noPending : pendingEvent setup timeouts leaks owner (some (execution.logs owner,
      execution.observe (application setup timeouts leaks) owner)) = none)
    (response : (application setup timeouts leaks).Action) :
    responseChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler owner
      (some (execution.logs owner, execution.observe (application setup timeouts leaks) owner))
        response ∈
      (honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        source owner
        (some (execution.logs owner,
          execution.observe (application setup timeouts leaks) owner))).support := by
  let _ := onePacket_choice_subsingleton_of_no_pending trace point decoded intended noPending
  let choice := responseChoice setup timeouts leaks bounds (initialDistribution setup) horizon
    scheduler owner (some (execution.logs owner,
      execution.observe (application setup timeouts leaks) owner)) response
  let law := honestChoice setup timeouts leaks bounds
    (initialDistribution setup) horizon scheduler source owner
    (some (execution.logs owner, execution.observe (application setup timeouts leaks) owner))
  change choice ∈ law.support
  obtain ⟨selected, supported⟩ := law.support_nonempty
  exact Subsingleton.elim selected choice ▸ supported

/-- Before the rare marker, a foreign first callback is main by the marker
condition, while every other callback has the main silent response. -/
theorem response_main_of_mainActivationTraceAfter
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment) (focal owner : Player)
    (different : owner ≠ focal)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    (start control : (application setup timeouts leaks).Control)
    (startTrace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some start))
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some control))
    (startPrefix : TracePrefix startTrace trace)
    (current : setup.informationGraph.EventId)
    (turn : start.execution.application.publicView.ownTurn? focal = some current)
    (clear : control.execution.application.config.defaulted = ∅)
    (regular : RegularTrace setup timeouts leaks bounds horizon
      scheduler source focal trace)
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point)
    (main : MainActivationTraceAfter setup timeouts leaks bounds horizon
      scheduler source focal
      startTrace.length trace)
    (active : control.actor = some owner)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Legal
        (some control) joint)
    (stepMain : MainActivationStep setup timeouts leaks bounds horizon
      scheduler source focal
      (some control) joint) :
    responseChoice setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler owner
      (some (control.execution.logs owner,
        control.execution.observe (application setup timeouts leaks) owner)) ((joint owner).getD
          ⟨none⟩) ∈
      (honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon
        scheduler source owner
        (some (control.execution.logs owner,
          control.execution.observe (application setup timeouts leaks) owner))).support := by
  have nonlate := nonlate_of_mainActivationTraceAfter (timeouts := timeouts) wellFormed covers
    capacity source
    focal owner different opportunity timely start control startTrace trace
    startPrefix current turn clear regular notOwed main
  by_cases first : FirstActivation setup timeouts leaks owner (some (control.execution.logs owner,
      control.execution.observe (application setup timeouts leaks) owner))
  · exact stepMain owner active different first
  have noPending : pendingEvent setup timeouts leaks owner (some (control.execution.logs owner,
      control.execution.observe (application setup timeouts leaks) owner)) = none := by
    cases actual : pendingEvent setup timeouts leaks owner (some (control.execution.logs owner,
        control.execution.observe (application setup timeouts leaks) owner)) with
    | none => rfl
    | some event =>
        exact ((firstActivation_or_lateDelivery (timeouts := timeouts) actual).elim first
          nonlate).elim
  obtain ⟨point, decoded, intended⟩ :=
    intended_of_clear_regular_notOwes (timeouts := timeouts) wellFormed source focal trace clear
      regular notOwed
  rcases control with ⟨remaining, actor, execution⟩
  dsimp only at active
  subst actor
  have localLegal := legal.2 owner
  cases selected : joint owner with
  | none =>
      rw [selected] at localLegal
      exact (localLegal rfl).elim
  | some response =>
      simpa only [selected, Option.getD_some] using
        main_of_no_pending (timeouts := timeouts) source trace point decoded intended noPending
          response

/-- Before a non-main first callback, an unmarked foreign response preserves
the full source-factor regularity predicate. -/
theorem regularStep_of_native_mainActivationTraceAfter
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment) (focal owner : Player)
    (different : owner ≠ focal)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    (start control : (application setup timeouts leaks).Control)
    (startTrace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some start))
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Trace (some control))
    (startPrefix : TracePrefix startTrace trace)
    (current : setup.informationGraph.EventId)
    (turn : start.execution.application.publicView.ownTurn? focal = some current)
    (clear : control.execution.application.config.defaulted = ∅)
    (regular : RegularTrace setup timeouts leaks bounds horizon
      scheduler source focal trace)
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point)
    (main : MainActivationTraceAfter setup timeouts leaks bounds horizon
      scheduler source focal
      startTrace.length trace)
    (active : control.actor = some owner)
    (joint : Player → Option (application setup timeouts leaks).Action)
    (legal : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).Legal
        (some control) joint)
    (stepMain : MainActivationStep setup timeouts leaks bounds horizon
      scheduler source focal
      (some control) joint)
    (next : (application setup timeouts leaks).Control)
    (realized : some next ∈ ((onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).step
        (some control) ⟨joint, legal⟩).support) :
    RegularStep setup timeouts leaks bounds horizon
      scheduler source focal
      (some control) joint (some next) := by
  have supported := response_main_of_mainActivationTraceAfter (timeouts := timeouts) wellFormed
    covers capacity
    source focal owner different opportunity timely start control startTrace
    trace
    startPrefix current turn clear regular notOwed main active joint legal stepMain
  rcases control with ⟨remaining, actor, execution⟩
  dsimp only at active
  subst actor
  exact regularStep_of_clear_regular_main (timeouts := timeouts) wellFormed source focal owner
    trace clear regular notOwed joint legal next realized supported

/-- Actual stopped play keeps regularity whenever no foreign first callback
has left source-main support. Focal actions and the remaining behavioral laws
are arbitrary. Only public-clear prefixes before focal debt use service. -/
theorem stopped_regular_of_mainActivationTraceAfter
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (source : setup.intendedModel.BehavioralAssessment) (focal : Player)
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (timely : (AsyncTimely timeouts) delay bound)
    (certificate : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).WellFoundedHistories)
    (profile : ∀ who, (onePacketModel setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler).BehavioralPolicy who)
    (extraStop : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History → Prop)
    (start : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
    (control : (application setup timeouts leaks).Control) (state : start.state = some control)
    (current : setup.informationGraph.EventId)
    (turn : control.execution.application.publicView.ownTurn? focal = some current)
    (regular : RegularTrace setup timeouts leaks bounds horizon
      scheduler source focal
      start.trace) :
    ∀ final ∈ ((onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).runBehavioralUntil
        certificate profile (fun history =>
          ¬ Clear
              history.state ∨
          DecodedState setup timeouts leaks (failureProfile setup.program)
            (ProtocolState.OwesFailure focal setup.program) history.state ∨ extraStop history)
        start).support,
      (∃ reached, final.state = some reached) ∧ TracePrefix start.trace final.trace ∧
        (MainActivationTraceAfter setup timeouts leaks bounds horizon
          scheduler source focal
          start.trace.length final.trace →
          RegularTrace setup timeouts leaks bounds horizon
            scheduler source focal
            final.trace) := by
  classical
  rcases start with ⟨startState, startTrace⟩
  change startState = some control at state
  subst startState
  let start : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History :=
    ⟨some control, startTrace⟩
  let model := onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
    scheduler
  let stopped := fun history :
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History =>
    ¬ Clear
        history.state ∨
      DecodedState setup timeouts leaks (failureProfile setup.program)
        (ProtocolState.OwesFailure focal setup.program) history.state ∨ extraStop history
  let property := fun history :
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History =>
    (∃ reached, history.state = some reached) ∧ TracePrefix start.trace history.trace ∧
      (MainActivationTraceAfter setup timeouts leaks bounds horizon scheduler source focal
        start.trace.length history.trace →
        RegularTrace setup timeouts leaks bounds horizon scheduler source focal history.trace)
  have initialProperty : property start := ⟨⟨control, rfl⟩, .refl, fun _ => regular⟩
  have preserved : ∀ history, ¬ stopped history →
      ¬ (onePacketProtocol setup timeouts leaks bounds horizon scheduler).terminal history.state →
      property history → ∀ next ∈ (model.runBehavioralFrom profile 1 history).support,
        property next := by
    intro history going running valid next supported
    have clear : Clear
          history.state := not_not.mp (fun failed => going (Or.inl failed))
    rw [model.runBehavioralFrom_succ_of_not_terminal profile 0 running,
      PMF.mem_support_bind_iff] at supported
    obtain ⟨draw, _chosen, stepped⟩ := supported
    rw [PMF.mem_support_bindOnSupport_iff] at stepped
    obtain ⟨target, realized, reached⟩ := stepped
    change next ∈ (PMF.pure _).support at reached
    rw [PMF.mem_support_pure_iff] at reached
    subst reached
    obtain ⟨before, beforeState⟩ := valid.1
    rcases history with ⟨previous, trace⟩
    change previous = some before at beforeState
    cases beforeState
    obtain ⟨after, afterState, _recall⟩ := (application setup timeouts
      leaks).transition_recall_prefix
      (initialDistribution setup) horizon scheduler before target draw.1 realized
    cases afterState
    refine ⟨⟨after, rfl⟩, .extend valid.2.1 draw.1 draw.2 realized, ?_⟩
    intro main
    have beforeMain := main.1
    have beforeRegular := valid.2.2 beforeMain
    refine ⟨beforeRegular, ?_⟩
    cases active : before.actor with
    | none =>
        intro actor acts different
        rw [active] at acts
        cases acts
    | some owner =>
        by_cases same : owner = focal
        · intro actor acts different
          have which := Option.some.inj (active.symm.trans acts)
          exact (different (which.symm.trans same)).elim
        have notOwed : ∀ point,
            decodedPoint setup before.execution.application.config = some point →
            ¬ ProtocolState.OwesFailure focal setup.program point := by
          intro point decoded owed
          apply going
          right
          left
          exact decodedState_of_nativeDecodedState (timeouts := timeouts) (failureProfile
            setup.program)
            ⟨some before, trace⟩ decoded owed
        exact regularStep_of_native_mainActivationTraceAfter (timeouts := timeouts) wellFormed
          covers capacity source focal
          owner
          same opportunity timely control before start.trace trace valid.2.1
          current turn clear beforeRegular notOwed beforeMain active draw.1 draw.2
          (main.2 valid.2.1.length_le) after realized
  exact model.runBehavioralUntil_support_history_closed certificate profile stopped property
    preserved start initialProperty

end Vegas
