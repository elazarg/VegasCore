module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Deadlines
public import Vegas.Game.OnePacket.Delivery.Mixing

@[expose] public section

/-! # The one-packet game satisfies the laws of delivery -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h h' : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {p : Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks)}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery O timeouts leaks bounds horizon scheduler

theorem delivery_start : (D).place (E).initHistory =
    some ((setup.offeredProtocol omits).initHistory, ⟨none, none⟩) := stand_none

theorem delivery_over (placed : (D).place h = some (x, d))
    (placed' : (D).place h' = some (y, d)) (over : (E).terminal h.state) :
    (E).terminal h'.state := by
  rcases place_cases placed with ⟨before, _, rfl⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at over
    exact over.elim
  · rcases place_cases placed' with ⟨_, _, same⟩ | ⟨control', _, _, stands', same⟩
    · cases congrArg DeliveryRecord.service same
    · have record := Option.some.inj (congrArg DeliveryRecord.service same)
      have over := stands.terminal_iff.mp over
      exact stands'.terminal_iff.mpr ⟨(congrArg ServiceRecord.remaining record).symm.trans over.1,
        (congrArg ServiceRecord.actor record).symm.trans over.2⟩

omit [Fintype Player] in
private theorem isPrefix_of_terminal {config : setup.informationGraph.Config}
    (done : config.cut.Terminal) : config.cut.IsPrefix (eventCount setup.program) :=
  ⟨le_rfl, fun event => iff_of_true
    ((show config.cut.completed = Finset.univ from done) ▸ Finset.mem_univ event) event.isLt⟩

/-- When the game is over, every event has completed, and the history stands where the
completed events have replayed to. -/
theorem delivery_ending
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    ∃ control point, Stands O h control x point x ∧
      d = deliveryRecord setup timeouts leaks (some control) ∧
        control.execution.application.config.cut.Terminal := by
  rcases place_cases placed with ⟨before, _, rfl⟩ |
    ⟨control, before, point, stands, rfl⟩
  · rw [before] at over
    exact over.elim
  · have done : control.execution.application.config.cut.completed = Finset.univ :=
      completes control stands.rawTrace (stands.current ▸ over)
    have unsent : openPacket control.execution.network.inputs
        control.execution.application.publicView = none :=
      openPacket_eq_none.mpr fun message _ event _ opened =>
        ((control.execution.application.publicView_eventReady event).mp opened).1
          (done ▸ Finset.mem_univ event)
    obtain rfl := Stands.eq_of_unsent stands.sent unsent
    exact ⟨control, point, stands, rfl, done⟩

/-- **When the game is over, so is the program**, and nothing is late. -/
theorem delivery_finished
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    (setup.offeredProtocol omits).terminal x.state ∧ d.late = none := by
  classical
  obtain ⟨control, point, stands, rfl, done⟩ := delivery_ending completes placed over
  obtain ⟨last, decoded, finished⟩ := serviceSourcePrefix?_terminal setup _
    control.execution.application.config done
  obtain rfl : point = last := Option.some.inj (stands.decoded.symm.trans
    ((decodedPoint_eq_of_isPrefix (isPrefix_of_terminal done)).trans decoded))
  refine ⟨stands.state ▸ finished, Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_⟩
  obtain ⟨event, _, opened, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
  exact ((control.execution.application.publicView_eventReady event).mp opened).1
    (done ▸ Finset.mem_univ event)

/-- **When the game is over, the contract reads out what the program does.** -/
theorem delivery_readout
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    sourceReadout setup timeouts leaks h.state = setup.protocolReadout x.state := by
  obtain ⟨control, point, stands, _, done⟩ := delivery_ending completes placed over
  rw [stands.current, stands.state, ← stands.decoded, decodedPoint_eq_of_isPrefix
    (isPrefix_of_terminal done), sourceServicePrefix?_terminal_readout, sourceReadout,
    serviceSourceReadout_eq_decode]

/-- **An automatic step moves the record by its own law**, if nobody speaks out of turn. -/
theorem delivery_passes (placed : (D).place h = some (x, d))
    (running : ¬ (E).terminal h.state) (idle : d.turn = none)
    (profile : (i : Player) → (N).BehavioralPolicy i) (silent : ∀ i, (E).active h.state i →
      profile i ((N).infoOf i h.trace) = PMF.pure ((D).silence i ((N).infoOf i h.trace))) :
    ((N).runBehavioralFrom profile 1 h).map (D).place = ((D).passage d).bind fun p =>
      p.arrive x (O.outline.advance x (setup.offeredProtocol omits).noop) := by
  rcases place_cases placed with ⟨before, rfl, rfl⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [(N).runBehavioralFrom_one_of_idle profile running fun who active => by
      rw [before] at active
      cases active]
    have law : (D).passage ⟨none, none⟩ =
        PMF.pure (.moves (reaching (ServiceRecord.start horizon))) := rfl
    rw [law, PMF.pure_bind]
    exact follow_start placed before
  · obtain ⟨remaining, actor, execution⟩ := control
    cases actor with
    | some who =>
        have law : (D).passage (deliveryRecord setup timeouts leaks
            (some ⟨remaining, some who, execution⟩)) = PMF.pure (stayAt ((serviceRecord setup
              timeouts leaks ⟨remaining, some who, execution⟩).respond who none) _) := rfl
        rw [law, PMF.pure_bind, stands.record]
        exact stands.idle_law rfl profile (silent who (stands.active_iff.mpr rfl))
    | none =>
        rw [(N).runBehavioralFrom_one_of_idle profile running fun who active => by
          cases stands.active_iff.mp active]
        cases remaining with
        | zero => exact (running (stands.terminal_iff.mpr ⟨rfl, rfl⟩)).elim
        | succ remaining =>
            refine (stands.scheduled_law rfl).trans ?_
            rw [stands.record]
            rfl

/-- **A stray choice leaves the regular histories.** -/
theorem delivery_strays (positive : 0 < bounds.candidateCount)
    (placed : (D).place h = some (x, d)) (active : (E).active h.state who)
    (choice : (N).Choice who ((N).infoOf who h.trace)) (stray : (D).Stray who _ choice) :
    ∀ later ∈ (h.follow ((E).singletonJoint who choice.1)).support, (D).place later = none := by
  cases turn : d.turn with
  | some mover =>
      obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn placed turn
      obtain rfl := Option.some.inj ((turn.active_iff.mp active).symm.trans turn.acting)
      exact turn.strays positive choice stray
  | none =>
      rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
      · rw [before] at active
        cases active
      have acting := stands.active_iff.mp active
      have differs := stray.1
      clear stray
      revert choice
      rw [stands.info acting]
      rintro ⟨_, action, member, rfl⟩ differs later reached
      have law := stands.follow_action acting member
      rw [stands.stray_of_idle acting turn member fun silent => differs (Subtype.ext
        (AtTurn.silence_eq.trans (congrArg (some ∘ ReactiveApplication.Action.mk)
          silent.symm)).symm)] at law
      exact (PMF.mem_support_pure_iff _ _).mp
        (law ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, reached, rfl⟩)

omit [Fintype Player] in
/-- **While a delivery is late, nobody else has a turn.** -/
theorem delivery_waits {i j : Player} (late : d.late = some i) (turn : d.turn = some j) :
    i = j := by
  classical
  obtain ⟨r, service, late⟩ := Option.bind_eq_some_iff.mp late
  obtain ⟨event, _, opened, acts, _, _⟩ := (ServiceRecord.late_eq_some_iff r).mp late
  unfold DeliveryRecord.turn at turn
  rw [service, Option.bind_some] at turn
  split at turn
  · cases turn
  · obtain ⟨_, own⟩ := Option.filter_eq_some_iff.mp turn
    obtain ⟨other, own⟩ := Option.isSome_iff_exists.mp (of_decide_eq_true own)
    obtain ⟨ready, acts'⟩ := PublicView.ownTurn?_spec _ _ _ own
    obtain rfl := PublicView.eventReady_unique opened ready
    exact Option.some.inj (acts.symm.trans acts')

/-- **A record learns only what matters.** -/
theorem delivery_even (possible : (D).Possible x d p) :
    p.Even (D).spot fun x => (D).Fits x d := by
  classical
  have reaches (r) {x y : (setup.offeredProtocol omits).History}
      (same : O.outline.spot x = O.outline.spot y) :
      (reaching r x : DeliveryRecord setup timeouts leaks) = reaching r y := by
    simp only [reaching, O.shown_eq same]
  rcases possible_shape possible with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨r, _, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨may, r, who, _, acts, rfl⟩
  · trivial
  · intro _ _ _
    rfl
  · split_ifs
    · intro _ _ same
      exact reaches r same
    · intro _ _ same
      exact reaches r same
  · intro _ _ _
    rfl
  · intro x y fits fits' same
    have spots : O.outline.spot (O.left (if d.Sent then O.before x else x)) =
        O.outline.spot (O.left (if d.Sent then O.before y else y)) := by
      obtain ⟨before, _, shows, here, active, left, _⟩ := drops_leads fits may acts
      obtain ⟨before', _, shows', here', _, left', _⟩ := drops_leads fits' may acts
      rw [left, left']
      refine O.spot_left may active (shown_eq_iff.mp (shows.trans shows'.symm)).1 ?_ ?_ same
      · split_ifs at here
        · exact Or.inr here
        · exact Or.inl here.symm
      · split_ifs at here'
        · exact Or.inr here'
        · exact Or.inl here'.symm
    exact ⟨spots, reaches r spots⟩

/-- **A player that sent nothing omits its action** when its delivery is dropped. -/
theorem delivery_dropped {back : (setup.offeredProtocol omits).History →
      (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.drops back next)) (waited : d.waited ≠ [])
    (acts : (setup.offeredProtocol omits).active x.state who) :
    ∃ choice, (D).omission who ((setup.offeredModel omits).infoOf who x.trace) = some choice ∧
      O.outline.advance x ((setup.offeredProtocol omits).singletonJoint who choice.1) =
        PMF.pure (back x) := by
  classical
  obtain ⟨may, _, _, _, _, here, _, same, _⟩ := delivery_leaves possible
  obtain rfl := (ite_eq_right fun sent => waited (DeliveryRecord.waited_eq_nil (Or.inl sent))).mp
    here
  obtain ⟨choice, omitted, _, leaves⟩ := O.left_spec may acts
  exact ⟨choice, omitted, same ▸ leaves⟩

/-- **The one-packet game delivers the program.** -/
theorem delivery_laws (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks (initialDistribution setup) horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks (initialDistribution setup) horizon scheduler
      bound)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (timely : AsyncTimely timeouts delay bound) : (D).Laws where
  alone := setup.protocol_singleMover (.values setup.program) _
  alone' := fun first second => Option.some.inj (first.symm.trans second)
  start := ⟨_, delivery_start, rfl, rfl, fun x fits => by
    obtain ⟨reached, _, shows, here⟩ := fits
    rw [← (ite_eq_right fun ⟨_, none_, _⟩ => nomatch none_).mp here]
    exact setup.offered_state_injective (shown_eq_none shows)⟩
  rests placed := delivery_rests (delivery_fits placed)
  fits := delivery_fits
  fits_spot := delivery_fits_spot
  recalls := delivery_recalls
  even := delivery_even
  closed := ExecutionProtocol.History.readAll_eq_none
  over := delivery_over
  finished := delivery_finished completes
  passes := delivery_passes
  chance := delivery_chance
  acting := delivery_acting
  view_eq := delivery_view_eq
  key_eq := delivery_key_eq
  visible := delivery_visible
  aware := delivery_aware
  tells := delivery_tells
  owner := delivery_owner
  knows := delivery_knows
  plays := by
    intro i h x d acting way choice different
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    exact turn.plays covers capacity way choice different
  silent := by
    intro i h x d acting
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn acting.1 acting.2
    exact turn.silence
  strays {i} _ _ _ placed _ active choice stray :=
    delivery_strays (Nat.zero_lt_of_lt (capacity i)) placed active choice stray
  fails := delivery_fails opportunity inclusion timely
  drops := delivery_drops opportunity inclusion timely
  punctual := delivery_punctual
  waits := delivery_waits
  steady := delivery_steady
  arrives acting first _ := delivery_arrives acting first
  overdue := delivery_overdue
  before_eq := delivery_before_eq
  first acting := delivery_first acting
  began := delivery_began
  waited_kept := delivery_waited_kept
  waited_stays := delivery_waited_stays
  waited_moves := delivery_waited_moves
  waited_drops := delivery_waited_drops
  waiting := delivery_waiting
  dropped := delivery_dropped
  mixes mixed _ _ _ possible played moves _ _ whole d' := by
    refine delivery_mixes _ mixed possible (fun x fits => ?_) moves whole d'
    obtain ⟨h, y, placed, same⟩ := played x fits
    obtain ⟨⟨h₀, placed₀, running⟩, chosen⟩ := possible
    exact ⟨y, ⟨⟨h, placed, fun over => running (delivery_over placed placed₀ over)⟩, chosen⟩, same⟩

end Vegas
