module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Reach
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Results
public import Interaction.Menu.FiniteAssessment
public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.OnePacket.Delivery.Laws
public import Vegas.Game.OnePacket.Raw.Coverage
public import Vegas.Ledger.Response.SilentAction

@[expose] public section

/-! # The delivered program keeps decisions, beliefs and results

An assessment of the one-packet game that follows an assessment of the program keeps its decisions
and beliefs (`Vegas.delivery_fidelity`). This holds for both kinds of program, at every turn, also
after somebody has failed.

If players may not omit actions, then more is kept (`Vegas.delivery_whole_fidelity`). At a first
opportunity a player sends the packet that carries the choice of the program, and from a history at
which nothing is under way the results are those of the program. At a decision of the program
every history that the program allows there is possible.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {builder : (application setup timeouts leaks).Builder}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon builder).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon builder
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon builder
local notation "D" => delivery O timeouts leaks bounds horizon builder
local notation "Past" => control.execution.logs who
local notation "View" => control.execution.observe (application setup timeouts leaks) who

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

/-- **To send the choice of the program on time is to send its canonical packet.** -/
theorem choiceResponse_eq : choiceResponse setup timeouts leaks who Past View event =
    (TurnAct.send : TurnAct bounds.candidateCount).response timeouts leaks who Past View := by
  have slot : ∀ {serial}, canonicalFreshSlot who (View).application = some serial →
      (turnKey setup timeouts leaks who Past View).slot
        (turnKey setup timeouts leaks who Past View).canonicalSlot = serial := by
    intro serial selected
    unfold TurnKey.slot
    rw [turn.canonicalSlot_eq selected]
    exact ite_self _
  have carries : (TurnAct.send : TurnAct bounds.candidateCount).response timeouts leaks who Past
      View = slotResponse setup timeouts leaks who Past View event
        ((turnKey setup timeouts leaks who Past View).slot
          (turnKey setup timeouts leaks who Past View).canonicalSlot) := by
    funext choice
    change carrying setup timeouts leaks who Past View _ choice = _
    unfold carrying
    rw [show (View).application.publicView.ownTurn? who = some event from turn.own]
    rfl
  rw [carries]
  cases node : nodeView setup.informationGraph event with
  | bind owner payload outputEq codeEq =>
      obtain rfl : owner = who := Option.some.inj
        ((nodeView_bind_actor outputEq codeEq).symm.trans turn.owned)
      obtain ⟨serial, selected⟩ := onePacket_canonicalFreshSlot_exists turn.trace owner
      rw [slot selected]
      exact choiceResponse_eq_slotResponse setup timeouts leaks owner _ _ event node serial
        (turn.active turn.ready turn.owned) selected
  | resolve owner payload binding checks outputEq codeEq =>
      exact choiceResponse_eq_slotResponse_of_resolve setup timeouts leaks who _ _ event node _
  | sample payload law outputEq codeEq =>
      cases (nodeView_sample_actor outputEq codeEq).symm.trans turn.owned

omit [Fintype Player] turn in
/-- To omit an action is to keep silent. -/
theorem choiceResponse_of_omits {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} {action : OwnAction Player L}
    (owned : setup.informationGraph.actor? event = some who) (fails : action.sent = none) :
    choiceResponse setup timeouts leaks who past view event (some action) = ⟨none⟩ := by
  unfold choiceResponse
  cases encoded : (some action).bind (encodeEventAction? setup.program event) with
  | none => rfl
  | some graphAction =>
      have empty := encodeEventAction?_omits fails setup.program event graphAction encoded
      have silent : SilentAction event graphAction := by
        cases node : nodeView setup.informationGraph event with
        | sample payload law outputEq codeEq =>
            cases (nodeView_sample_actor outputEq codeEq).symm.trans owned
        | bind owner payload outputEq codeEq =>
            simp only [SilentAction, node]
            exact empty.1 owner payload outputEq
        | resolve owner payload binding checks outputEq codeEq =>
            simp only [SilentAction, node]
            exact empty.2 payload outputEq
      have quiet := canonicalResponse_silent (timeouts := timeouts) (leaks := leaks) who past view
        event graphAction silent
      change canonicalResponse timeouts leaks who past view event graphAction = ⟨none⟩
      generalize canonicalResponse timeouts leaks who past view event graphAction = response
        at quiet ⊢
      cases response
      cases quiet
      rfl

/-- **Whatever way a player picks, it says the choice that it sends.** -/
theorem spoken_play (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (way : TurnAct bounds.candidateCount)
    {choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who (some (Past, View)))}
    (different : (D).omission who _ ≠ some choice) :
    ((D).play who (some (Past, View)) way choice).1.bind (spoken setup timeouts leaks) =
      choice.1 := by
  obtain ⟨member, submission, sent, _, _, content, _⟩ := turn.carries covers
    (show choice.1 ∈ (setup.offeredModel omits).menu who (setup.protocolObserve who x.state) from
      turn.view_eq ▸ choice.2)
    (turn.sends_of_ne (bounds := bounds) different)
    (turn.slot_lt capacity (way.number_within _))
  rw [AtTurn.play_eq (O := O) way choice member]
  exact (congrArg (spoken setup timeouts leaks) sent).trans content

/-- A choice that is not the omission is sent as it is. -/
theorem sent_of_ne {choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who (some (Past, View)))}
    (different : (D).omission who _ ≠ some choice) :
    choice.1.bind OwnAction.sent = choice.1 := by
  cases chosen : choice.1 with
  | none => rfl
  | some action =>
      have sends := turn.sends_of_ne (bounds := bounds) different action chosen
      cases action with
      | commit _ _ _ value => cases value <;> first | rfl | exact (sends rfl).elim
      | reveal _ _ disclosed => cases disclosed <;> first | rfl | exact (sends rfl).elim

/-- To omit the action is to send nothing. -/
theorem sent_of_omission {choice : (setup.offeredModel omits).Choice who
      (projectView setup timeouts leaks who (some (Past, View)))}
    (same : (D).omission who _ = some choice) : choice.1.bind OwnAction.sent = none := by
  obtain ⟨action, chosen, fails⟩ := (O.omission_iff (x := x) (by
    rw [turn.state]
    exact turn.acts) ((setup.offered_info who x.trace).trans turn.view_eq.symm) choice).mp same
  rw [chosen]
  exact fails

/-- **A turn is for a decision of the program.** -/
theorem exists_programTurn : ∃ source : (setup.offeredModel omits).InformationSite who,
    source.1 = (setup.offeredModel omits).infoOf who x.trace ∧
      ProgramTurn O timeouts leaks bounds horizon builder source ((N).infoOf who h.trace) := by
  obtain ⟨source, seen⟩ := (setup.offeredModel omits).exists_informationSite_of_active who x
    (by rw [turn.state]; exact ProtocolState.not_terminal_of_actor _ _ _ _ turn.acts)
    (by rw [turn.state]; exact turn.acts)
  refine ⟨source, seen, ?_, h, x, _, ⟨turn.placed, turn.turn_eq⟩, ?_⟩
  · rw [turn.info turn.acting, turn.view_eq, seen]
    exact setup.offered_info who x.trace
  · exact (bounds.onePacket_history_info_normal timeouts leaks (initialDistribution setup) horizon
      builder who h).symm

end AtTurn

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
      exact List.mem_filter.mpr ⟨input, decide_eq_true sender⟩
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

/-- A turn for a decision of the program is a turn in the delivered game. -/
theorem ProgramTurn.delivered {source : (setup.offeredModel omits).InformationSite who}
    {site : (N).InformationSite who}
    (turn : ProgramTurn O timeouts leaks bounds horizon builder source site.1) :
    (D).Own who site.1 :=
  bounds.onePacket_site_info_normal timeouts leaks (initialDistribution setup) horizon builder who
    site ▸ turn.own

/-- **An assessment that follows the program keeps its decisions and beliefs.** -/
theorem delivery_fidelity [Finite (setup.offeredProtocol omits).History]
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) builder]
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (laws : (D).Laws) {assessment : (setup.offeredModel omits).BehavioralAssessment}
    {onLedger : (N).BehavioralAssessment} {lottery : (D).Key → PMF (Option (D).Way)}
    {hidden : (D).Key → PMF (D).Record}
    (follows : (D).Follows laws assessment onLedger lottery hidden)
    {program : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who}
    (mixed : ∀ who (site : (setup.offeredModel omits).InformationSite who),
      FullSupport (program who site.1)) :
    AssessmentFidelity O timeouts leaks bounds horizon builder
      (bounds.onePacketMenu timeouts leaks) assessment onLedger where
  coverage := by
    intro who source
    obtain ⟨sourceHistory, running, _⟩ := source.2
    have active := InformationSite.active (setup.offeredModel omits) source sourceHistory
    have : Finite (E).History := (bounds.onePacketMenu timeouts leaks).finite_history _ _ _
    obtain ⟨h, d, way, acting, first⟩ := laws.exists_first_turn
      (setup.offered_bounded omits).wellFoundedHistories mixed sourceHistory.1 running active
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    obtain ⟨source', seen, programTurn⟩ := turn.exists_programTurn
    obtain rfl : source' = source := Subtype.ext (seen.trans sourceHistory.2)
    refine ⟨⟨_, (laws.asked acting.own).isDecisionInfo⟩, programTurn, ?_⟩
    change FirstActivation setup timeouts leaks who ((N).infoOf who h.trace)
    rw [turn.info turn.acting]
    refine ⟨_, _, event, rfl, turn.pendingEvent_eq, fun entry member activated => ?_⟩
    cases (turn.prompt_of_again (turn.again_iff.mpr ⟨entry, member, activated⟩)).symm.trans first
  belief := by
    intro who source site turn
    have own := turn.delivered
    obtain rfl : source = ⟨(D).view who site.1, laws.isDecisionInfo own⟩ :=
      Subtype.ext turn.projected
    have replays : ∀ k ∈ (onLedger.belief who site).support,
        (programHistory? setup timeouts leaks k.1.state).map O.outline.spot =
          ((D).sketch ((D).place k.1)).map Prod.fst := by
      intro k member
      obtain ⟨x, d, acting⟩ := follows.acting_of_belief own member
      obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acting.1 acting.2
      rw [turn.current, programHistory?_eq_some.mpr turn.played, acting.1]
      rfl
    rw [map_congr_on_support _ replays]
    have law := congrArg (PMF.map (Option.map Prod.fst)) (follows.belief who site own)
    rw [Delivery.placeBelief, PMF.map_comp, PMF.map_bind] at law
    refine law.trans ((congrArg _ (funext fun s => ?_)).trans
      ((PMF.bind_pure_comp some ((D).programBelief assessment _)).trans ?_))
    · rw [PMF.map_comp]
      exact PMF.map_const (hidden _) (some s)
    · exact PMF.map_comp _ _ _
  speech := by
    intro who source site turn
    have own := turn.delivered
    obtain ⟨h, x, d, acting, info⟩ := own
    obtain ⟨control, point, event, there, rfl⟩ := atTurn_of_turn acting.1 acting.2
    have here : site.1 = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) :=
      info.symm.trans (there.info there.acting)
    have projected := turn.projected
    obtain ⟨info', occurs⟩ := site
    obtain ⟨view, isView⟩ := source
    dsimp only at here projected
    subst here projected
    have own : (D).Own who _ := ⟨h, x, _, acting, info⟩
    obtain ⟨now, sure, law⟩ := Delivery.exists_decide_map (program := assessment.strategy)
      follows.prompt ((D).keyOf (deliveryRecord setup timeouts leaks (some control))) who _
      (read := fun o => ((D).respond who (some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who)) o).1.bind
          (spoken setup timeouts leaks))
      (said := fun choice => choice.1.bind OwnAction.sent)
      (congrArg (Option.bind · (spoken setup timeouts leaks)) (AtTurn.silence_eq (O := O)))
      (fun _ => there.sent_of_omission)
      (fun way _ different => (there.spoken_play covers capacity way different).trans
        (there.sent_of_ne different).symm)
    refine ⟨now, fun first => ?_, ?_⟩
    · have prompt := there.prompt_of_first (bounds := bounds) (O := O) (there.not_again first)
      exact sure .send prompt ((laws.before_eq acting).trans (laws.first acting prompt))
    · rw [follows.plays who _ (laws.asked own), Delivery.carry_of_own own, PMF.map_comp,
        there.key_eq]
      exact law

section Whole

/-! ### If players may not omit actions -/

variable {O : ProgramOutline setup false} {x y : setup.intendedProtocol.History}

local notation "W" => delivery O timeouts leaks bounds horizon builder

namespace AtTurn

variable {event : setup.informationGraph.EventId}
  (turn : AtTurn O h control x point who event)
include turn

/-- The packet of a first opportunity is the canonical one. -/
theorem honestResponse_eq (assessment : setup.intendedModel.BehavioralAssessment) :
    honestResponse setup timeouts leaks assessment who Past View =
      (asIfHonestProfile setup timeouts leaks assessment who (some (Past, View))).map
        ((TurnAct.send : TurnAct bounds.candidateCount).response timeouts leaks who
          Past View) := by
  rw [honestResponse_of_turn turn.own, turn.choiceResponse_eq (bounds := bounds)]

/-- An honest player always sends. -/
theorem honestChoice_eq (assessment : setup.intendedModel.BehavioralAssessment) :
    honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon builder
        assessment who (some (Past, View)) =
      (assessment.strategy who _).map ((W).play who (some (Past, View)) .send) := by
  change (honestResponse setup timeouts leaks assessment who Past View).map _ = _
  rw [turn.honestResponse_eq (bounds := bounds), asIfHonestProfile, PMF.map_comp]
  exact PMF.map_comp _ _ _

end AtTurn

omit [Fintype Player] in
/-- If players may not omit actions, then nobody does. -/
theorem omits_eq_zero {info : setup.intendedModel.InfoState who}
    (law : PMF (setup.intendedModel.Choice who info)) (O : ProgramOutline setup false) :
    Delivery.omits (O.omission who info) law = 0 := by
  rw [O.omission_eq_none rfl]
  rfl

variable (O) in
/-- If players may not omit actions, then a player with a pending event at a history that decodes to
an intended point is at its turn. -/
theorem Ends.exists_atTurn (ends : Ends h control)
    (decoded : decodedPoint setup control.execution.application.config = some point)
    (intended : ProtocolState.Intended setup.program point)
    {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who ((N).infoOf who h.trace) = some event) :
    ∃ x : setup.intendedProtocol.History, AtTurn O h control x point who event := by
  obtain ⟨x, stands⟩ := ends.exists_replayed O decoded fun player =>
    ProtocolState.Intended.not_owesFailure player _ _ intended
  exact ⟨x, (stands.stands_of_unsent O (ends.unsent_of_pending pending).2.2).atTurn_of_pending
    pending⟩

variable (O) in
/-- At a clean ledger boundary nothing is under way. -/
theorem exists_stands_of_boundary {rank : Nat}
    {anchor : (application setup timeouts leaks).Execution}
    (state : h.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon builder rank anchor)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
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
  · obtain ⟨event, turn, opened, _, found, _⟩ := (RunRecord.late_eq_some_iff _).mp late
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    exact untouched event opened _ entry member (of_decide_eq_true (List.find?_some
      (p := fun turn : TurnRecord setup timeouts leaks =>
        decide (turn.1.1.ownTurn? player = some event)) found))

/-- **If players may not omit actions, then an assessment that follows the program keeps its packets
and results too.** -/
theorem delivery_whole_fidelity [Finite setup.intendedProtocol.History]
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) builder]
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon builder)
    (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (wellFormed : setup.WellFormed)
    (laws : (delivery (.whole wellFormed) timeouts leaks bounds horizon builder).Laws)
    {intended : setup.intendedModel.BehavioralAssessment} {onLedger : (N).BehavioralAssessment}
    {lottery : _} {hidden : _}
    (follows : (delivery (.whole wellFormed) timeouts leaks bounds horizon builder).Follows laws
      intended onLedger lottery hidden)
    {program : (who : Player) → setup.intendedModel.BehavioralPolicy who}
    (mixed : ∀ who (site : setup.intendedModel.InformationSite who),
      FullSupport (program who site.1)) :
    OnePacketAssessmentFidelity setup timeouts leaks bounds horizon builder intended onLedger
      where
  wellFormed := wellFormed
  program := delivery_fidelity covers capacity laws follows mixed
  strategy := by
    intro who source site turn first
    obtain ⟨h, x, d, acting, info⟩ := turn.delivered
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    have here : site.1 = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) :=
      info.symm.trans (turn.info turn.acting)
    suffices claim : ∀ info, info = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) →
        (delivery (.whole wellFormed) timeouts leaks bounds horizon builder).Own who info →
        onLedger.strategy who info = honestChoice setup timeouts leaks bounds
          (initialDistribution setup) horizon builder intended who info from
      claim _ here ⟨h, x, _, acting, info⟩
    rintro _ rfl own
    rw [follows.plays who _ (laws.asked own),
      Delivery.carry_of_sure own (omits_eq_zero _ (.whole wellFormed))
      ((congrArg lottery turn.key_eq).trans
        (follows.prompt _ .send (turn.prompt_of_first (turn.not_again (here ▸ first)))))]
    exact (turn.honestChoice_eq intended).symm
  replay := by
    intro who source site turn sourceHistory
    obtain ⟨h, x, d, acting, info⟩ := turn.delivered
    have view : setup.intendedModel.infoOf who sourceHistory.1.trace =
        setup.intendedModel.infoOf who x.trace := sourceHistory.2.trans
      (turn.projected.trans ((congrArg (projectView setup timeouts leaks who)
        info.symm).trans (laws.view_eq acting)))
    have : Finite (E).History := (bounds.onePacketMenu timeouts leaks).finite_history _ _ _
    obtain ⟨h', _, placed, same⟩ := laws.exists_place mixed acting.1
      (laws.knows acting acting rfl view)
    obtain rfl := (ProgramOutline.whole wellFormed).eq_of_spot same
    have acting' : (delivery (.whole wellFormed) timeouts leaks bounds horizon builder).Acting who
      h' sourceHistory.1 d := ⟨placed, acting.2⟩
    refine ⟨⟨h', (laws.tells acting acting' view rfl).trans info⟩, ?_⟩
    obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acting'.1 acting'.2
    exact (congrArg _ turn.current).trans (programHistory?_eq_some.mpr turn.played)
  continuation := by
    intro rank start anchor state boundary point decoded pointIntended
    obtain ⟨x, stands, onTime⟩ := exists_stands_of_boundary (.whole wellFormed) state boundary
      decoded pointIntended
    rw [ReactiveApplication.ResponseMenu.runFrom_eq_terminal]
    refine (laws.terminal_map setup.intended_bounded.wellFoundedHistories _ follows.plays
      follows.prompt stands.placed onTime fun placed over =>
        delivery_readout completes placed over).trans ?_
    rw [setup.intendedModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _
      setup.intended_bounded]
    refine (setup.intendedOpeningProfile_runFrom wellFormed intended.strategy _ x ?_).trans ?_
    · have length := setup.protocol_history_length _ (restrictAvailable.trace x.trace)
      omega
    · rw [stands.state]
      unfold sourceContinuation
      rw [show decodedPrefix? setup _ rank anchor.application.config = some point from
        decoded]

end Whole

end Vegas
