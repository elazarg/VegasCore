module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Deadlines
public import Vegas.Game.OnePacket.Delivery.Knowledge

@[expose] public section

/-! # The one-packet game satisfies the laws of delivery -/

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
  {h h' : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x y : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {p : Passage setup.intendedProtocol (DeliveryRecord setup timeouts leaks)}

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler

omit [Fintype Player] in
/-- The intended game moves one player at a time. -/
theorem SourceProgram.Setup.intendedProtocol_alone {state : setup.intendedProtocol.State}
    {i j : Player}
    (first : setup.intendedProtocol.active state i)
    (second : setup.intendedProtocol.active state j) : i = j := by
  cases state with
  | none => cases first
  | some point =>
      have first : ProtocolView.actor i setup.program (ProtocolState.observe i _ point) =
        some i := first
      have second : ProtocolView.actor j setup.program (ProtocolState.observe j _ point) =
        some j := second
      exact Option.some.inj (first.symm.trans
        ((ProtocolState.actor_observe setup.program point i j).trans second))

theorem delivery_start : (D).place (E).initHistory =
    some (setup.intendedProtocol.initHistory, .of none none) := rfl

theorem delivery_over (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d))
    (placed' : (D).place h' = some (y, d)) (over : (E).terminal h.state) :
    (E).terminal h'.state := by
  rcases place_cases wellFormed placed with ⟨before, _, rfl⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at over
    exact over.elim
  · rcases place_cases wellFormed placed' with ⟨_, _, same⟩ | ⟨control', _, _, stands', same⟩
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
theorem delivery_ending (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    ∃ control point, Stands setup timeouts leaks bounds horizon scheduler h control x point x ∧
      d = .of (some (serviceRecord setup timeouts leaks control)) x.state ∧
        control.execution.application.config.cut.Terminal := by
  rcases place_cases wellFormed placed with ⟨before, _, rfl⟩ |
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
    obtain rfl : before = x := by
      have sent := stands.sent
      simp only [withSent, sentChoice?, unsent, Option.map_none, Option.elim_none,
        Option.some.injEq] at sent
      exact sent
    exact ⟨control, point, stands, rfl, done⟩

/-- **When the game is over, so is the program**, and nothing is late. -/
theorem delivery_finished (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    setup.intendedProtocol.terminal x.state ∧ d.late = none := by
  classical
  obtain ⟨control, point, stands, rfl, done⟩ := delivery_ending wellFormed completes placed over
  obtain ⟨last, decoded, finished⟩ := serviceSourcePrefix?_terminal setup _
    control.execution.application.config done
  obtain rfl : point = last := Option.some.inj (stands.decoded.symm.trans
    ((decodedPoint_eq_of_isPrefix (isPrefix_of_terminal done)).trans decoded))
  refine ⟨stands.state ▸ finished, Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_⟩
  obtain ⟨event, _, opened, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
  exact ((control.execution.application.publicView_eventReady event).mp opened).1
    (done ▸ Finset.mem_univ event)

/-- **When the game is over, the contract reads out what the program does.** -/
theorem delivery_readout (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    sourceReadout setup timeouts leaks h.state = setup.protocolReadout x.state := by
  obtain ⟨control, point, stands, _, done⟩ := delivery_ending wellFormed completes placed over
  rw [stands.current, stands.state, ← stands.decoded, decodedPoint_eq_of_isPrefix
    (isPrefix_of_terminal done), sourceServicePrefix?_terminal_readout, sourceReadout,
    serviceSourceReadout_eq_decode]

/-- **An automatic step moves the record by its own law.** -/
theorem delivery_passes (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d))
    (running : ¬ (E).terminal h.state) (idle : d.turn = none)
    (profile : (i : Player) → (N).BehavioralPolicy i) :
    ((N).runBehavioralFrom profile 1 h).map (D).place =
      ((D).passage d).bind fun p => p.arrive x (x.follow setup.intendedProtocol.noop) := by
  rcases place_cases wellFormed placed with ⟨before, rfl, rfl⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [(N).runBehavioralFrom_one_of_idle profile running fun who active => by
      rw [before] at active
      cases active]
    have law : (D).passage (.of none none) = PMF.pure (moveTo (ServiceRecord.start horizon)) :=
      rfl
    rw [law, PMF.pure_bind]
    exact follow_start before placed
  · obtain ⟨remaining, actor, execution⟩ := control
    cases actor with
    | some who =>
        have law : (D).passage (.of (some (serviceRecord setup timeouts leaks
            ⟨remaining, some who, execution⟩)) x.state) = PMF.pure (stayAt ((serviceRecord setup
              timeouts leaks ⟨remaining, some who, execution⟩).respond who none)) := rfl
        rw [law, PMF.pure_bind]
        exact stands.idle_law rfl idle profile
    | none =>
        rw [(N).runBehavioralFrom_one_of_idle profile running fun who active => by
          cases stands.active_iff.mp active]
        cases remaining with
        | zero => exact (running (stands.terminal_iff.mpr ⟨rfl, rfl⟩)).elim
        | succ remaining =>
            refine (stands.scheduled_law wellFormed rfl).trans ?_
            rw [← DeliveryRecord.shown_of]
            rfl

/-- **The program moves by itself only where it draws.** -/
theorem delivery_chance (wellFormed : setup.WellFormed)
    {next : setup.intendedProtocol.History → DeliveryRecord setup timeouts leaks}
    (idle : d.turn = none) (possible : (D).Possible x d (.moves next)) :
    setup.intendedProtocol.IsChance x.state := by
  rcases possible_cases wellFormed possible with ⟨rfl, _, _⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, way, turn, _⟩ | ⟨_, _, _, same⟩ | ⟨command, _, _, member⟩⟩
  · exact ⟨fun over => over, fun who active => by cases active⟩
  · cases idle.symm.trans turn.turn_eq
  · cases same
  · rcases stands.passage_cases member with ⟨same, _⟩ | ⟨_, _, _, same⟩ | ⟨event, ready, chance, _⟩
    · cases same
    · cases same
    · have ready := (control.execution.application.publicView_eventReady event).mp ready
      have unsent := stands.openPacket_sample ready chance
      have stay : before = x := by
        have sent := stands.sent
        simp only [withSent, sentChoice?, unsent, Option.map_none, Option.elim_none,
          Option.some.injEq] at sent
        exact sent
      exact stay ▸ stands.isChance ready chance

/-- **At a turn the player moves in both games.** -/
theorem delivery_acting (wellFormed : setup.WellFormed) (acting : (D).Acting who h x d) :
    ¬ (E).terminal h.state ∧ (E).active h.state who ∧
      ¬ setup.intendedProtocol.terminal x.state ∧ setup.intendedProtocol.active x.state who := by
  obtain ⟨control, point, event, turn, _⟩ := atTurn_of_turn wellFormed acting.1 acting.2
  refine ⟨turn.running turn.acting, turn.active_iff.mpr turn.acting, ?_⟩
  rw [turn.state]
  exact ⟨ProtocolState.not_terminal_of_actor _ _ _ _ turn.acts, turn.acts⟩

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

/-- **The one-packet game delivers the program.** -/
theorem delivery_laws (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks (initialDistribution setup) horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks (initialDistribution setup) horizon scheduler
      bound)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (timely : AsyncTimely timeouts delay bound) : (D).Laws where
  alone := setup.intendedProtocol_alone
  alone' := fun first second => Option.some.inj (first.symm.trans second)
  start := ⟨_, delivery_start, rfl, fun x fits =>
    eq_initHistory_of_state (Option.map_eq_none_iff.mp fits)⟩
  fits := delivery_fits wellFormed
  recalls := delivery_recalls wellFormed covers capacity
  closed := place_eq_none_of_prior wellFormed
  over := delivery_over wellFormed
  finished := delivery_finished wellFormed completes
  passes := delivery_passes wellFormed
  chance := delivery_chance wellFormed
  acting := delivery_acting wellFormed
  view_eq := delivery_view_eq wellFormed
  key_eq := delivery_key_eq wellFormed
  visible := delivery_visible wellFormed
  aware := delivery_aware wellFormed
  tells := delivery_tells wellFormed
  owner := delivery_owner wellFormed
  knows := delivery_knows wellFormed
  plays := by
    intro i h x d acting way choice
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    exact turn.plays covers capacity way choice
  strays := by
    intro i h x d acting choice stray
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    exact turn.strays (Nat.zero_lt_of_lt (capacity i)) choice stray
  fails := delivery_fails wellFormed
    (fun control trace _ => opportunity control
      ((bounds.onePacketMenu timeouts leaks).toRawTrace _ _ _ trace))
    (fun control trace _ => inclusion control
      ((bounds.onePacketMenu timeouts leaks).toRawTrace _ _ _ trace)) timely
  punctual := delivery_punctual wellFormed
  waits := delivery_waits
  steady := delivery_steady wellFormed covers capacity
  arrives := delivery_arrives wellFormed covers capacity
  overdue := delivery_overdue wellFormed

end Vegas
