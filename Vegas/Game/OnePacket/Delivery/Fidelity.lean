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
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup timeouts leaks}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler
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
        ((turnKey setup timeouts leaks who past view none).slot number) := by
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
  (turn : AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event)
include turn

/-- At a turn the event is pending. -/
theorem pendingEvent_eq :
    pendingEvent setup timeouts leaks who (some (Past, View)) = some event :=
  pendingEvent_of_spec turn.own turn.unrecorded

/-- The player has had its turn before if it was activated at the event. -/
theorem again_iff {shown : Option (Shown setup)} :
    (turnKey setup timeouts leaks who Past View shown).Again ↔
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
        ((TurnAct.send : TurnAct bounds.candidateCount).response setup timeouts leaks who
          Past View) := by
  have slot : ∀ {serial}, canonicalFreshSlot who (View).application = some serial →
      (turnKey setup timeouts leaks who Past View none).slot
        (turnKey setup timeouts leaks who Past View none).canonicalSlot = serial := by
    intro serial selected
    unfold TurnKey.slot
    rw [turn.canonicalSlot_eq selected]
    exact ite_self _
  change _ = (asIfHonestProfile setup timeouts leaks assessment who (some (Past, View))).map
    (carrying setup timeouts leaks who Past View _)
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
      rw [turn.clear]
      exact Finset.notMem_empty _
  | resolve owner payload binding checks outputEq codeEq =>
      obtain rfl : owner = who := Option.some.inj
        ((nodeView_resolve_actor outputEq codeEq).symm.trans turn.owned)
      exact honestResponse_opens assessment turn.own node _
  | sample payload law outputEq codeEq =>
      cases (nodeView_sample_actor outputEq codeEq).symm.trans turn.owned

/-- An honest player always sends. -/
theorem honestChoice_eq (assessment : setup.intendedModel.BehavioralAssessment) :
    honestChoice setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
        assessment who (some (Past, View)) =
      (D).carry assessment.strategy (fun _ => PMF.pure .send) who (some (Past, View)) := by
  refine Eq.trans ?_ (PMF.pure_bind _ _).symm
  change (honestResponse setup timeouts leaks assessment who Past View).map _ = _
  rw [turn.honestResponse_eq (bounds := bounds), asIfHonestProfile, PMF.map_comp, PMF.map_comp]
  rfl

end AtTurn

/-- A player with a pending event is at its turn. -/
theorem Replayed.atTurn_of_pending
    (stands : Replayed setup timeouts leaks bounds horizon scheduler h control x point)
    {event : setup.informationGraph.EventId}
    (pending : pendingEvent setup timeouts leaks who ((N).infoOf who h.trace) = some event) :
    AtTurn setup timeouts leaks bounds horizon scheduler h control x point who event := by
  by_cases acting : control.actor = some who
  · rw [stands.info acting] at pending
    obtain ⟨own, opened, _, unsent⟩ := pendingEvent_spec pending
    refine ⟨stands, acting, own, openPacket_eq_none.mpr fun message input name named ready => ?_⟩
    obtain rfl := PublicView.eventReady_unique ready opened
    have verdict := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
    have sender : message.sender = who := Option.some.inj
      ((verdict.2.1.actor named).symm.trans (PublicView.ownTurn?_spec _ _ _ own).2)
    have output : message ∈ (application setup timeouts leaks).outputs
        (control.execution.logs who) := by
      rw [← stands.facts.inputs who]
      exact List.mem_filter.mpr ⟨input, by simpa using sender⟩
    exact Bool.eq_false_iff.mp unsent ((history_eventRecorded_iff stands.rawTrace who
      name).mpr ⟨message, output, named⟩)
  · rw [stands.info_of_idle acting] at pending
    cases pending

/-- **A decision that shows a view of the program is a turn**, if nobody else has failed. -/
theorem own_of_projected (wellFormed : setup.WellFormed)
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
      have free := (decoded_invariants_of_projected_intended_site wellFormed source site projected
        ⟨h, info⟩ point (by rw [current]; exact decoded)).1
      obtain ⟨x, replay⟩ := intendedHistory?_isSome_of_debtFree wellFormed h.trace control current
        fun point' same player => by
          obtain rfl := Option.some.inj (decoded.symm.trans same)
          by_cases own : player = who
          · exact own ▸ free
          · exact (others player own).2
      obtain ⟨_, stands⟩ := replayed_of_replay wellFormed current replay
      have turn := stands.atTurn_of_pending (info ▸ pending)
      exact ⟨h, x, _, ⟨turn.stands.placed, turn.turn_eq⟩, info⟩

/-- **A decision that shows a view of the program, at which nothing was sent before.** -/
theorem Stands.of_boundary (wellFormed : setup.WellFormed) {rank : Nat}
    {anchor : (application setup timeouts leaks).Execution}
    (state : h.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (intended : ProtocolState.Intended setup.program point) :
    ∃ x, Stands setup timeouts leaks bounds horizon scheduler h
        ⟨horizon - anchor.environmentRecall.length, none, anchor⟩ x point x ∧
      (DeliveryRecord.of (some (serviceRecord setup timeouts leaks
        ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)) x.state).late = none := by
  classical
  have decoded : decodedPoint setup anchor.application.config = some point :=
    (decodedPoint_eq_of_isPrefix boundary.ordered).trans decoded
  obtain ⟨x, replay⟩ := intendedHistory?_isSome_of_debtFree wellFormed h.trace _ state
    fun point' same player => by
      obtain rfl := Option.some.inj (decoded.symm.trans same)
      exact ProtocolState.Intended.not_owesFailure player _ _ intended
  obtain ⟨point', stands⟩ := replayed_of_replay wellFormed state replay
  obtain rfl := Option.some.inj (decoded.symm.trans stands.decoded)
  have untouched : ∀ event, anchor.application.publicView.EventReady event → ∀ player,
      ∀ entry ∈ anchor.logs player,
        entry.beforeView.application.publicView.ownTurn? player ≠ some event := by
    intro event opened player entry member turn
    refine boundary.untouched event (not_lt.mp fun early => ?_) player entry member
      (PublicView.ownTurn?_spec _ _ _ turn).1
    exact ((anchor.application.publicView_eventReady event).mp opened).1
      ((boundary.ordered.2 event).mpr early)
  refine ⟨x, ⟨stands, ?_⟩, Option.eq_none_iff_forall_ne_some.mpr fun player late => ?_⟩
  · have unsent : openPacket anchor.network.inputs anchor.application.publicView = none :=
      openPacket_eq_none.mpr fun message input event named opened => by
        obtain ⟨entry, member, _, turn⟩ := stands.exists_turn_of_input input named
        exact untouched event opened _ entry member turn
    simp only [withSent, sentChoice?, unsent, Option.map_none, Option.elim_none]
  · obtain ⟨event, turn, opened, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
    exact untouched event opened _ entry member (of_decide_eq_true (List.find?_some
      (p := fun turn : TurnRecord setup timeouts leaks =>
        decide (turn.1.1.ownTurn? player = some event)) found))

/-- **An assessment that follows the program is faithful to it.** -/
theorem delivery_fidelity [(application setup timeouts leaks).FiniteNature
      (initialDistribution setup) scheduler]
    (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (laws : (D).Laws) {intended : setup.intendedModel.BehavioralAssessment}
    {native : (N).BehavioralAssessment} {lottery : (D).Key → PMF (D).Way}
    {hidden : (D).Key → PMF (D).Record} (follows : (D).Follows laws intended native lottery hidden)
    {program : (who : Player) → setup.intendedModel.BehavioralPolicy who}
    (mixed : ∀ who (site : setup.intendedModel.InformationSite who),
      FullSupport (program who site.1)) :
    OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native where
  strategy := by
    intro who source site realization
    obtain ⟨past, view, event, same, pending, never⟩ := realization.first
    obtain ⟨h, x, d, acting, info⟩ := own_of_projected wellFormed source site
      realization.projected realization.forced pending
    obtain ⟨control, point, event', turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    have here : site.1 = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) :=
      info.symm.trans (turn.info turn.acting)
    have first : ¬ (turnKey setup timeouts leaks who (control.execution.logs who)
        (control.execution.observe (application setup timeouts leaks) who)
          (shown setup False x.state)).Again :=
      fun again => by
        obtain ⟨entry, member, activated⟩ := turn.again_iff.mp again
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (same.symm.trans here))
        rw [here, turn.pendingEvent_eq] at pending
        exact never entry member (Option.some.inj pending ▸ activated)
    suffices claim : ∀ info, info = some (control.execution.logs who,
        control.execution.observe (application setup timeouts leaks) who) → (D).Own who info →
        native.strategy who info = honestChoice setup timeouts leaks bounds
          (initialDistribution setup) horizon scheduler intended who info from
      claim _ here ⟨h, x, _, acting, info⟩
    rintro _ rfl own
    rw [follows.plays who _ own]
    exact (congrArg (PMF.bind · _) ((congrArg lottery turn.key_eq).trans
      (follows.prompt _ .send (turn.prompt_of_first first)))).trans
        (turn.honestChoice_eq intended).symm
  belief := by
    intro who source site projected forced event pending
    have own := own_of_projected wellFormed source site projected forced pending
    obtain rfl : source = ⟨(D).view who site.1, laws.isDecisionInfo own⟩ := Subtype.ext projected
    have law := follows.belief who site own
    have replays : ∀ k ∈ (native.belief who site).support,
        intendedHistory? setup timeouts leaks bounds horizon scheduler k.1.trace =
          ((D).place k.1).map Prod.fst := by
      intro k member
      have reached : (D).place k.1 ∈ ((D).placeBelief native site).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨k, member, rfl⟩
      rw [law, PMF.mem_support_bind_iff] at reached
      obtain ⟨y, _, reached⟩ := reached
      obtain ⟨r, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      obtain ⟨h, x, d, acting, info⟩ := own
      obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn wellFormed same.symm
        (laws.aware acting same.symm (k.2.trans info.symm))
      rw [turn.replay, ← same]
      rfl
    rw [map_congr_on_support _ replays]
    have law := congrArg (PMF.map (Option.map Prod.fst)) law
    rw [Delivery.placeBelief, PMF.map_comp, PMF.map_bind] at law
    refine law.trans ((congrArg _ (funext fun y => ?_)).trans
      ((PMF.bind_pure_comp some (Delivery.programBelief intended _)).trans
        (PMF.map_comp _ _ _)))
    rw [PMF.map_comp]
    exact PMF.map_const (hidden _) (some y)
  continuation := by
    intro rank start anchor state boundary point decoded pointIntended
    obtain ⟨x, stands, onTime⟩ := Stands.of_boundary wellFormed state boundary decoded
      pointIntended
    rw [ReactiveApplication.ResponseMenu.runFrom_eq_terminal]
    refine (laws.terminal_map setup.intended_bounded.wellFoundedHistories _ follows.plays
      follows.prompt stands.placed onTime fun placed over =>
        delivery_readout wellFormed completes placed over).trans ?_
    rw [setup.intendedModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded _
      setup.intended_bounded]
    refine (setup.intendedOpeningProfile_runFrom wellFormed intended.strategy _ x ?_).trans ?_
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
    obtain ⟨h, d, way, acting, first⟩ := laws.exists_first_turn mixed sourceHistory.1
      (setup.not_terminal_of_active (CommitmentInterface.values setup.program) active) active
    have view := (laws.view_eq acting).trans sourceHistory.2
    obtain ⟨control, point, event, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    refine ⟨⟨_, laws.isDecisionInfo' acting.own⟩, view.symm, ⟨h, rfl, ?_⟩, ?_⟩
    · rw [turn.current]
      obtain ⟨rank, ordered, decoded⟩ := decodedPoint_isPrefix turn.decoded
      exact ⟨rank, point, ordered, decoded, forcedPoint_of_intended who turn.intended⟩
    · change FirstActivation setup timeouts leaks who ((N).infoOf who h.trace)
      rw [turn.info turn.acting]
      refine ⟨_, _, event, rfl, turn.pendingEvent_eq, fun entry member activated => ?_⟩
      cases (turn.prompt_of_again (turn.again_iff.mpr ⟨entry, member, activated⟩)).symm.trans
        first
  replay := by
    intro who source site realization sourceHistory
    obtain ⟨_, _, _, _, pending, _⟩ := realization.first
    obtain ⟨h, x, d, acting, info⟩ := own_of_projected wellFormed source site
      realization.projected realization.forced pending
    have view : setup.intendedModel.infoOf who sourceHistory.1.trace =
        setup.intendedModel.infoOf who x.trace := sourceHistory.2.trans
      (realization.projected.trans ((congrArg (projectView setup timeouts leaks who)
        info.symm).trans (laws.view_eq acting)))
    obtain ⟨h', placed⟩ := laws.exists_place mixed acting.1 (laws.knows acting acting rfl view)
    have acting' : (D).Acting who h' sourceHistory.1 d := ⟨placed, acting.2⟩
    refine ⟨⟨h', (laws.tells acting acting' view rfl).trans info⟩, ?_⟩
    obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn wellFormed acting'.1 acting'.2
    exact turn.replay

end Vegas
