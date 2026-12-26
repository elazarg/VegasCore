module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Reach
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Results
public import Interaction.ReactiveFiniteAssessment
public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.OnePacket.Delivery.Laws

@[expose] public section

/-! # The delivered program keeps strategies, beliefs and results

An assessment of the one-packet game that follows an assessment of the program is faithful
to it (`Vegas.delivery_fidelity`). At a first opportunity it sends the packet that carries
the choice of the program. Its beliefs at the turns are those of the program, and from a
history at which nothing is under way it has the program's results. Every decision of the
program comes up, with every history that the program allows there.

This is about the program in which players may not omit actions.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {O : ProgramOutline setup false}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery O timeouts leaks bounds horizon scheduler
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup timeouts leaks) who

section Response

variable {past : List (application setup timeouts leaks).PlayerEntry}
  {view : (application setup timeouts leaks).PlayerView}
  {event : setup.informationGraph.EventId}

omit [Fintype Player] in
private theorem carrying_eq (own : view.application.publicView.ownTurn? who = some event)
    (number : Nat) : carrying setup timeouts leaks who past view number =
      slotResponse setup timeouts leaks who past view event
        ((turnKey setup timeouts leaks who past view).slot number) := by
  funext choice
  unfold carrying
  rw [own]

omit [Fintype Player] in
private theorem honestResponse_opens (assessment : setup.intendedModel.BehavioralAssessment)
    (own : view.application.publicView.ownTurn? who = some event) {payload binding checks}
    {outputEq codeEq} (node : nodeView setup.informationGraph event =
      .resolve who payload binding checks outputEq codeEq) (serial : Nat) :
    honestResponse setup timeouts leaks assessment who past view =
      (asIfHonestProfile setup timeouts leaks assessment who (some (past, view))).map
        (slotResponse setup timeouts leaks who past view event serial) := by
  unfold honestResponse
  rw [own]
  refine congrArg (PMF.map · _) (funext fun choice => ?_)
  unfold slotResponse
  rw [node]
  cases choice.bind (encodeEventAction? setup.program event) <;> rfl

end Response

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

/-- At a turn the event is pending. -/
theorem pendingEvent_eq :
    pendingEvent setup timeouts leaks who (some (Past, View)) = some event :=
  pendingEvent_of_spec turn.own turn.unrecorded

/-- The player has had its turn before if it was activated at the event. -/
theorem again_iff :
    (turnKey setup timeouts leaks who Past View).Again ↔
      ∃ entry ∈ Past, ActivatedAt setup timeouts leaks who event entry := by
  constructor
  · rintro ⟨_, member, same⟩
    obtain ⟨entry, recalled, rfl⟩ := List.mem_map.mp member
    exact ⟨entry, recalled, same.trans turn.own⟩
  · rintro ⟨entry, recalled, activated⟩
    exact ⟨_, List.mem_map.mpr ⟨entry, recalled, rfl⟩, activated.trans turn.own.symm⟩

/-- The packet of a first opportunity is the canonical one. -/
theorem honestResponse_eq (assessment : setup.intendedModel.BehavioralAssessment) :
    honestResponse setup timeouts leaks assessment who Past View =
      (asIfHonestProfile setup timeouts leaks assessment who (some (Past, View))).map
        ((TurnAct.send : TurnAct bounds.candidateCount).response timeouts leaks who
          Past View) := by
  have slot : ∀ {serial}, canonicalFreshSlot who (View).application = some serial →
      (turnKey setup timeouts leaks who Past View).slot
        (turnKey setup timeouts leaks who Past View).canonicalSlot = serial := by
    intro serial selected
    unfold TurnKey.slot
    rw [turn.canonicalSlot_eq selected]
    exact ite_self _
  change _ = (asIfHonestProfile setup timeouts leaks assessment who (some (Past, View))).map
    (carrying setup timeouts leaks who Past View
      (turnKey setup timeouts leaks who Past View).canonicalSlot)
  rw [carrying_eq turn.own]
  cases node : nodeView setup.informationGraph event with
  | bind owner payload outputEq codeEq =>
      obtain rfl : owner = who := Option.some.inj
        ((nodeView_bind_actor outputEq codeEq).symm.trans turn.owned)
      obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists turn.trace owner
      rw [slot selected]
      refine honestResponse_eq_slotResponse setup timeouts leaks assessment owner _ _ event
        turn.own node serial ?_ selected
      change owner ∉ control.execution.application.config.defaulted
      rw [turn.toReplayed.clear (O := O) rfl]
      exact Finset.notMem_empty _
  | resolve owner payload binding checks outputEq codeEq =>
      obtain rfl : owner = who := Option.some.inj
        ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      exact honestResponse_opens assessment turn.own node _
  | sample payload law outputEq codeEq =>
      cases (nodeView_sample_actor outputEq codeEq).symm.trans turn.owned

/-- At a first activation the player had no turn before. -/
theorem not_again (first : FirstActivation setup timeouts leaks who (some (Past, View))) :
    ¬ (turnKey setup timeouts leaks who Past View).Again := by
  obtain ⟨_, _, _, same, pending, never⟩ := first
  cases same
  rw [turn.pendingEvent_eq] at pending
  cases pending
  exact fun again =>
    let ⟨entry, member, activated⟩ := turn.again_iff.mp again
    never entry member activated

/-- **Whatever way a player picks, it says the choice that it sends.** -/
theorem spoken_play (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (way : TurnAct bounds.candidateCount)
    (choice : setup.intendedModel.Choice who
      (projectView setup timeouts leaks who (some (Past, View)))) :
    ((D).play who (some (Past, View)) way choice).1.bind (spoken setup timeouts leaks) =
      choice.1 := by
  obtain ⟨member, submission, sent, _, _, content, _⟩ := turn.carries covers
    (show choice.1 ∈ (setup.offeredModel false).menu who (setup.protocolObserve who x.state) from
      turn.view_eq ▸ choice.2)
    (turn.sends_of_ne (bounds := bounds) fun same =>
      nomatch (O.omission_eq_none rfl who _).symm.trans same)
    (turn.slot_lt capacity (way.number_within _))
  rw [AtTurn.play_eq (O := O) way choice member]
  exact (congrArg (spoken setup timeouts leaks) sent).trans content

/-- An honest player always sends. -/
theorem honestChoice_eq (assessment : setup.intendedModel.BehavioralAssessment) :
    honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        assessment who (some (Past, View)) =
      (assessment.strategy who _).map ((D).play who (some (Past, View)) .send) := by
  change (honestResponse setup timeouts leaks assessment who Past View).map _ = _
  rw [turn.honestResponse_eq (bounds := bounds), asIfHonestProfile, PMF.map_comp, PMF.map_comp]
  rfl

end AtTurn

omit [Fintype Player] in
/-- If players may not omit actions, then nobody does. -/
theorem omits_eq_zero {info : setup.intendedModel.InfoState who}
    (law : PMF (setup.intendedModel.Choice who info)) (O : ProgramOutline setup false) :
    Delivery.omits (O.omission who info) law = 0 := by
  rw [O.omission_eq_none rfl]
  rfl

/-- If a player has a pending event, then it is activated, and nothing was sent for the event. -/
theorem Ends.unsent_of_pending (ends : Ends h control) {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who ((N).infoOf who h.trace) = some event) :
    control.actor = some who ∧
      control.execution.application.publicView.ownTurn? who = some event ∧
        openPacket control.execution.network.inputs
          control.execution.application.publicView = none := by
  by_cases acting : control.actor = some who
  · rw [ends.info acting] at pending
    obtain ⟨own, opened, _, unsent⟩ := pendingEvent_spec pending
    refine ⟨acting, own, openPacket_eq_none.mpr fun message input name named ready => ?_⟩
    obtain rfl := PublicView.eventReady_unique ready opened
    have verdict := (countPermits_eq_true_iff _ _).mp (ends.clean.2 message input)
    have sender : message.sender = who := Option.some.inj
      ((verdict.2.1.actor named).symm.trans (PublicView.ownTurn?_spec _ _ _ own).2)
    have output : message ∈ (application setup timeouts leaks).outputs
        (control.execution.logs who) := by
      rw [← ends.facts.inputs who]
      exact List.mem_filter.mpr ⟨input, by simpa using sender⟩
    exact Bool.eq_false_iff.mp unsent ((history_eventRecorded_iff ends.rawTrace who
      name).mpr ⟨message, output, named⟩)
  · rw [ends.info_of_idle acting] at pending
    cases pending

/-- A player with a pending event is at its turn. -/
theorem Stands.atTurn_of_pending (stands : Stands O h control x point y)
    {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who ((N).infoOf who h.trace) = some event) :
    AtTurn O h control y point who event := by
  obtain ⟨acting, own, unsent⟩ := stands.unsent_of_pending pending
  obtain rfl := Stands.eq_of_unsent stands.sent unsent
  exact ⟨stands, acting, own, unsent⟩

variable (O) in
/-- **A decision that shows a view of the program is a turn**, if nobody else has failed. -/
theorem own_of_projected
    (source : setup.intendedModel.InformationSite who) (site : (N).InformationSite who)
    (projected : source.1 = projectView setup timeouts leaks who site.1)
    (forced : forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
      (initialDistribution setup) horizon scheduler who site.1)
    {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who site.1 = some event) :
    (D).Own who site.1 := by
  obtain ⟨h, info, forced⟩ := forced
  cases current : h.state with
  | none => rw [current] at forced; exact forced.elim
  | some control =>
      rw [current] at forced
      obtain ⟨rank, point, ordered, decoded, _, others⟩ := forced
      have decoded : decodedPoint setup control.execution.application.config = some point :=
        (decodedPoint_eq_of_isPrefix ordered).trans decoded
      have free := (decoded_invariants_of_projected_intended_site O.wellFormed source site projected
        ⟨h, info⟩ point (by rw [current]; exact decoded)).1
      obtain ⟨x, stands⟩ := Ends.exists_replayed ⟨current⟩ O decoded fun player => by
        by_cases own : player = who
        · exact own ▸ free
        · exact (others player own).2
      have turn := (stands.stands_of_unsent O (stands.unsent_of_pending
        (info ▸ pending)).2.2).atTurn_of_pending (info ▸ pending)
      exact ⟨h, x, _, ⟨turn.placed, turn.turn_eq⟩, info⟩

variable (O) in
/-- **A decision that shows a view of the program, at which nothing was sent before.** -/
theorem exists_stands_of_boundary {rank : Nat}
    {anchor : (application setup timeouts leaks).Execution}
    (state : h.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (intended : ProtocolState.Intended setup.program point) :
    ∃ x, Stands O h ⟨horizon - anchor.environmentRecall.length, none, anchor⟩ x point x ∧
      (deliveryRecord setup timeouts leaks
        (some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)).late = none := by
  classical
  obtain ⟨x, stands⟩ := Ends.exists_replayed ⟨state⟩ O
    ((decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded)
    fun player => ProtocolState.Intended.not_owesFailure player _ _ intended
  have untouched : ∀ event, anchor.application.publicView.EventReady event → ∀ player,
      ∀ entry ∈ anchor.logs player,
        entry.beforeView.application.publicView.ownTurn? player ≠ some event := by
    intro event opened player entry member turn
    refine boundary.untouched event (not_lt.mp fun early => ?_) player entry member
      (PublicView.ownTurn?_spec _ _ _ turn).1
    exact ((anchor.application.publicView_eventReady event).mp opened).1
      ((boundary.ordered.2 event).mpr early)
  refine ⟨x, stands.stands_of_unsent O (openPacket_eq_none.mpr
    fun message input event named opened => ?_), Option.eq_none_iff_forall_ne_some.mpr
      fun player late => ?_⟩
  · obtain ⟨entry, member, _, turn⟩ := stands.exists_turn_of_input input named
    exact untouched event opened _ entry member turn
  · obtain ⟨event, turn, opened, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    exact untouched event opened _ entry member (of_decide_eq_true (List.find?_some
      (p := fun turn : TurnRecord setup timeouts leaks =>
        decide (turn.1.1.ownTurn? player = some event)) found))

/-- **An assessment that follows the program is faithful to it.** -/
theorem delivery_fidelity [Finite setup.intendedProtocol.History]
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (laws : (D).Laws) {intended : setup.intendedModel.BehavioralAssessment}
    {native : (N).BehavioralAssessment} {lottery : (D).Key → PMF (Option (D).Way)}
    {hidden : (D).Key → PMF (D).Record} (follows : (D).Follows laws intended native lottery hidden)
    {program : (who : Player) → setup.intendedModel.BehavioralPolicy who}
    (mixed : ∀ who (site : setup.intendedModel.InformationSite who),
      FullSupport (program who site.1)) :
    OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native where
  strategy := by
    intro who source site realization
    obtain ⟨_, _, _, _, pending, _⟩ := realization.first
    obtain ⟨h, x, d, acting, info⟩ := own_of_projected O source site
      realization.projected realization.forced pending
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    have here : site.1 = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) :=
      info.symm.trans (turn.info turn.acting)
    suffices claim : ∀ info, info = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) → (D).Own who info →
        native.strategy who info = honestChoice setup timeouts leaks bounds
          (initialDistribution setup) horizon scheduler intended who info from
      claim _ here ⟨h, x, _, acting, info⟩
    rintro _ rfl own
    rw [follows.plays who _ (laws.asked own), Delivery.carry_of_sure own (omits_eq_zero _ O)
      ((congrArg lottery turn.key_eq).trans
        (follows.prompt _ .send
        (turn.prompt_of_first (turn.not_again (here ▸ realization.first)))))]
    exact (turn.honestChoice_eq intended).symm
  speech := by
    intro who source site projected forced event pending
    obtain ⟨h, x, d, acting, info⟩ := own_of_projected O source site projected forced pending
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    have here : site.1 = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) :=
      info.symm.trans (turn.info turn.acting)
    obtain ⟨info', occurs⟩ := site
    obtain ⟨view, isView⟩ := source
    dsimp only at here projected
    subst here projected
    have own : (D).Own who _ := ⟨h, x, _, acting, info⟩
    refine ⟨(lottery ((D).key who (some (control.execution.logs who, control.execution.observe
      (application setup timeouts leaks) who)))).map Option.isSome, fun first => ?_, ?_⟩
    · rw [(congrArg lottery turn.key_eq).trans
        (follows.prompt _ .send (turn.prompt_of_first (turn.not_again first))), PMF.pure_map]
      rfl
    · rw [follows.plays who _ (laws.asked own), Delivery.carry_of_own own, Delivery.decide,
        Delivery.decision_of_never (omission := (D).omission who _) (omits_eq_zero _ O),
        PMF.map_comp, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun way => ?_)
      cases way with
      | none =>
          refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
          exact congrArg (Option.bind · (spoken setup timeouts leaks)) (AtTurn.silence_eq (O := O))
      | some way =>
          change PMF.map _ (PMF.map _ _) = PMF.map _ _
          refine (PMF.map_comp _ _ _).trans (congrArg (PMF.map · _) (funext fun choice => ?_))
          exact turn.spoken_play covers capacity way choice
  belief := by
    intro who source site projected forced event pending
    have own := own_of_projected O source site projected forced pending
    obtain rfl : source = ⟨(D).view who site.1, laws.isDecisionInfo own⟩ := Subtype.ext projected
    have : Nonempty setup.intendedProtocol.History := ⟨setup.intendedProtocol.initHistory⟩
    obtain ⟨read, reads⟩ : ∃ read : O.outline.Spot → setup.intendedProtocol.History,
        ∀ y, read (O.outline.spot y) = y :=
      ⟨_, Function.leftInverse_invFun fun _ _ => O.eq_of_spot⟩
    have replays : ∀ k ∈ (native.belief who site).support,
        intendedHistory? setup timeouts leaks k.1.state =
          ((D).sketch ((D).place k.1)).map fun place => read place.1 := by
      intro k member
      obtain ⟨x, d, acting⟩ := follows.acting_of_belief own member
      obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acting.1 acting.2
      rw [turn.current, intendedHistory?_eq_some.mpr turn.played, acting.1]
      exact congrArg some (reads x).symm
    rw [map_congr_on_support _ replays]
    have law := congrArg (PMF.map (Option.map fun place => read place.1))
      (follows.belief who site own)
    rw [Delivery.placeBelief, PMF.map_comp, PMF.map_bind] at law
    refine law.trans ((congrArg _ (funext fun s => ?_)).trans
      ((PMF.bind_pure_comp (fun s => some (read s)) ((D).programBelief intended _)).trans ?_))
    · rw [PMF.map_comp]
      exact PMF.map_const (hidden _) (some (read s))
    · rw [Delivery.programBelief, PMF.map_comp]
      exact congrArg (PMF.map · _) (funext fun y => congrArg some (reads y.1))
  continuation := by
    intro rank start anchor state boundary point decoded pointIntended
    obtain ⟨x, stands, onTime⟩ := exists_stands_of_boundary O state boundary decoded pointIntended
    rw [ReactiveApplication.ResponseMenu.runFrom_eq_terminal]
    refine (laws.terminal_map setup.intended_bounded.wellFoundedHistories _ follows.plays
      follows.prompt stands.placed onTime fun placed over =>
        delivery_readout completes placed over).trans ?_
    rw [setup.intendedModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _
      setup.intended_bounded]
    refine (setup.intendedOpeningProfile_runFrom O.wellFormed intended.strategy _ x ?_).trans ?_
    · have length := setup.protocol_history_length _ (restrictAvailable.trace x.trace)
      omega
    · rw [stands.state]
      unfold sourceContinuation
      rw [show serviceSourcePrefix? setup _ rank anchor.application.config = some point from
        decoded]
  coverage := by
    intro who source
    obtain ⟨sourceHistory, _, _⟩ := source.2
    have active := InformationSite.active setup.intendedModel source sourceHistory
    obtain ⟨h, d, way, acting, first⟩ := laws.exists_first_turn
      setup.intended_bounded.wellFoundedHistories mixed sourceHistory.1
      (setup.not_terminal_of_active (CommitmentInterface.values setup.program) active) active
    have view := (laws.view_eq acting).trans sourceHistory.2
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    refine ⟨⟨_, (laws.asked acting.own).isDecisionInfo⟩, view.symm, ⟨h, rfl, ?_⟩, ?_⟩
    · rw [turn.current]
      obtain ⟨rank, ordered, decoded⟩ := decodedPoint_isPrefix turn.decoded
      exact ⟨rank, point, ordered, decoded, forcedPoint_of_intended who
        (setup.intended_of_history O.wellFormed sourceHistory.1.trace point turn.state)⟩
    · change FirstActivation setup timeouts leaks who ((N).infoOf who h.trace)
      rw [turn.info turn.acting]
      refine ⟨_, _, event, rfl, turn.pendingEvent_eq, fun entry member activated => ?_⟩
      cases (turn.prompt_of_again (turn.again_iff.mpr ⟨entry, member, activated⟩)).symm.trans
        first
  replay := by
    intro who source site realization sourceHistory
    obtain ⟨_, _, _, _, pending, _⟩ := realization.first
    obtain ⟨h, x, d, acting, info⟩ := own_of_projected O source site
      realization.projected realization.forced pending
    have view : setup.intendedModel.infoOf who sourceHistory.1.trace =
        setup.intendedModel.infoOf who x.trace := sourceHistory.2.trans
      (realization.projected.trans ((congrArg (projectView setup timeouts leaks who)
        info.symm).trans (laws.view_eq acting)))
    obtain ⟨h', _, placed, same⟩ := laws.exists_place mixed acting.1
      (laws.knows acting acting rfl view)
    obtain rfl := O.eq_of_spot same
    have acting' : (D).Acting who h' sourceHistory.1 d := ⟨placed, acting.2⟩
    refine ⟨⟨h', (laws.tells acting acting' view rfl).trans info⟩, ?_⟩
    obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acting'.1 acting'.2
    exact (congrArg _ turn.current).trans (intendedHistory?_eq_some.mpr turn.played)

end Vegas
