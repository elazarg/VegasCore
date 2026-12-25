module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Deadlines
public import GameTheoryExtensions.Analysis.Protocol.ReachBounds
public import Vegas.Game.OnePacket.Delivery.Waiting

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
    some (setup.intendedProtocol.initHistory, ⟨none, none⟩) := stand_none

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
      d = deliveryRecord setup timeouts leaks (some control) ∧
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
    obtain rfl := Stands.eq_of_unsent stands.sent unsent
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
    have law : (D).passage ⟨none, none⟩ =
        PMF.pure (.moves (reaching (ServiceRecord.start horizon))) := rfl
    rw [law, PMF.pure_bind]
    exact follow_start before
  · obtain ⟨remaining, actor, execution⟩ := control
    cases actor with
    | some who =>
        have law : (D).passage (deliveryRecord setup timeouts leaks
            (some ⟨remaining, some who, execution⟩)) = PMF.pure (stayAt ((serviceRecord setup
              timeouts leaks ⟨remaining, some who, execution⟩).respond who none) _) := rfl
        rw [law, PMF.pure_bind, stands.record]
        exact stands.idle_law rfl idle profile
    | none =>
        rw [(N).runBehavioralFrom_one_of_idle profile running fun who active => by
          cases stands.active_iff.mp active]
        cases remaining with
        | zero => exact (running (stands.terminal_iff.mpr ⟨rfl, rfl⟩)).elim
        | succ remaining =>
            refine (stands.scheduled_law wellFormed rfl).trans ?_
            rw [stands.record]
            rfl

/-- Whoever is asked without a turn can only keep silent. -/
theorem delivery_idles (wellFormed : setup.WellFormed) (placed : (D).place h = some (x, d))
    (active : (E).active h.state who) (idle : d.turn = none)
    (choice : (N).Choice who ((N).infoOf who h.trace)) :
    choice = (D).silence who ((N).infoOf who h.trace) := by
  rcases place_cases wellFormed placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at active
    cases active
  · have acting := stands.active_iff.mp active
    revert choice
    rw [stands.info acting]
    rintro ⟨_, action, member, rfl⟩
    obtain rfl := stands.silent_of_idle acting idle member
    exact Subtype.ext AtTurn.silence_eq.symm

/-- **A stray choice leaves the regular histories.** -/
theorem delivery_strays (wellFormed : setup.WellFormed) (positive : 0 < bounds.candidateCount)
    (placed : (D).place h = some (x, d)) (active : (E).active h.state who)
    (choice : (N).Choice who ((N).infoOf who h.trace)) (stray : (D).Stray who _ choice) :
    ∀ later ∈ (h.follow ((E).singletonJoint who choice.1)).support, (D).place later = none := by
  cases turn : d.turn with
  | none => exact (stray.1 (delivery_idles wellFormed placed active turn choice)).elim
  | some mover =>
      obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn wellFormed placed turn
      obtain rfl := Option.some.inj ((turn.active_iff.mp active).symm.trans turn.acting)
      exact turn.strays positive choice stray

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
  · rcases stands.passage_cases member with ⟨same, _⟩ | ⟨_, _, _, same⟩ |
      ⟨_, _, ⟨_, same⟩ | ⟨_, _, event, ready, chance⟩⟩
    · cases same
    · cases same
    · cases same
    · have ready := (control.execution.application.publicView_eventReady event).mp ready
      have unsent := stands.openPacket_sample ready chance
      exact Stands.eq_of_unsent stands.sent unsent ▸ stands.isChance ready chance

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

/-- The delivery never drops a choice. -/
theorem not_possible_drops (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {back : setup.intendedProtocol.History → setup.intendedProtocol.History}
    {next : setup.intendedProtocol.History → DeliveryRecord setup timeouts leaks} :
    ¬ (D).Possible x d (.drops back next) := fun possible => by
  classical
  rcases possible_shape wellFormed covers capacity possible with same | ⟨_, _, _, same⟩ |
    ⟨_, _, same⟩ | ⟨_, _, _, _, same⟩
  · cases same
  · cases same
  · split at same <;> cases same
  · cases same

open Classical in
/-- **The delivery forgets nothing about the program**: from a record, a passage brings to a history
the weight that it has in the program. -/
theorem delivery_mixes (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (program : (i : Player) → setup.intendedModel.BehavioralPolicy i)
    (possible : (D).Possible x d p)
    (played : ∀ x, (D).Fits x d → ∃ h y, (D).place h = some (y, d) ∧ (D).spot y = (D).spot x)
    (moves : ∀ next, p ≠ .stays next) (rest : ENNReal) (d' : DeliveryRecord setup timeouts leaks) :
    ∃ share, ∀ y, (D).Fits y d' → ∑' x, {x | (D).Fits x d}.indicator (fun x =>
      setup.intendedModel.historyReachWeight program x *
        (D).flow program rest d x ((D).spot y, d') p) x =
          (D).reach program ((D).spot y) * share := by
  have weighs (y : setup.intendedProtocol.History) : (D).reach program ((D).spot y) =
      setup.intendedModel.historyReachWeight program y := by
    refine (tsum_eq_single y fun z different => Set.indicator_of_notMem different _).trans ?_
    exact Set.indicator_of_mem (show y ∈ {x | (D).spot x = (D).spot y} from rfl) _
  cases p with
  | fails => exact ⟨0, fun y _ => by simp [Delivery.flow]⟩
  | stays next => exact (moves next rfl).elim
  | drops back next => exact (not_possible_drops wellFormed covers capacity possible).elim
  | moves next =>
      have occurs {z : setup.intendedProtocol.History} (fits : (D).Fits z d) :
          (D).Possible z d (.moves next) := by
        obtain ⟨h, z', placed, rfl⟩ := played z fits
        obtain ⟨⟨h₀, placed₀, running⟩, chosen⟩ := possible
        exact ⟨⟨h, placed, fun over => running (delivery_over wellFormed placed placed₀ over)⟩,
          chosen⟩
      have running {z : setup.intendedProtocol.History} (fits : (D).Fits z d) :
          ¬ setup.intendedProtocol.terminal z.state := by
        cases turn : d.turn with
        | none => exact (delivery_chance wellFormed turn (occurs fits)).1
        | some i =>
            obtain ⟨h, placed, _⟩ := (occurs fits).1
            exact (delivery_acting wellFormed ⟨placed, turn⟩).2.2.1
      have flows {z : setup.intendedProtocol.History} (fits : (D).Fits z d)
          (y : setup.intendedProtocol.History) :
          (D).flow program rest d z ((D).spot y, d') (.moves next) = if next y = d' then
            setup.intendedModel.runBehavioralFrom program 1 z y else 0 := by
        have read (law : PMF setup.intendedProtocol.History) :
            law.map (fun y => ((D).spot y, next y)) ((D).spot y, d') =
              if next y = d' then law y else 0 := by
          refine (PMF.map_apply _ _ _).trans ((tsum_eq_single y fun other different =>
            ite_eq_right fun same => different (congrArg Prod.fst same).symm).trans ?_)
          split_ifs <;> simp_all
        cases turn : d.turn with
        | none =>
            have still := delivery_chance wellFormed turn (occurs fits)
            rw [setup.intendedModel.runBehavioralFrom_one_of_idle program still.1 still.2, ← read]
            simp only [Delivery.flow, show (D).turn d = none from turn, Option.elim_none]
            rw [show (D).advance _ _ = _ from Outline.complete_advance _ _ _]
            rfl
        | some i =>
            obtain ⟨h, placed, _⟩ := (occurs fits).1
            obtain ⟨_, _, going, active⟩ := delivery_acting wellFormed ⟨placed, turn⟩
            rw [setup.intendedModel.runBehavioralFrom_one_of_active program going
              fun _ other => setup.intendedProtocol_alone other active, ← read, PMF.map_bind,
              PMF.bind_apply]
            simp only [Delivery.flow, show (D).turn d = some i from turn, Option.elim_some,
              Delivery.sending, show (D).omission i (setup.intendedModel.infoOf i z.trace) = none
                from rfl, reduceCtorEq, ↓reduceIte]
            refine tsum_congr fun choice => ?_
            rw [show (D).advance _ _ = _ from Outline.complete_advance _ _ _]
            rfl
      let brought (y : setup.intendedProtocol.History) : Prop :=
        y ≠ setup.intendedProtocol.initHistory ∧ (D).Fits y.prior d ∧ next y = d'
      refine ⟨if ∃ y, brought y then 1 else 0, fun y fits => ?_⟩
      have shared : (∃ y, brought y) ↔ brought y := by
        refine ⟨fun ⟨z, moved, before, same⟩ => ?_, fun holds => ⟨y, holds⟩⟩
        obtain ⟨_, _, before', ⟨onward, same'⟩, rfl⟩ := delivery_recalls wellFormed covers
          capacity (occurs before)
            ⟨(Outline.complete_onward _).mpr ⟨moved, rfl⟩, same.symm⟩ fits
        obtain ⟨moved', rfl⟩ := (Outline.complete_onward _).mp onward
        exact ⟨moved', before', same'.symm⟩
      rw [weighs]
      by_cases holds : brought y
      · obtain ⟨moved, before, same⟩ := holds
        rw [ite_eq_left (shared.mpr ⟨moved, before, same⟩), mul_one, tsum_eq_single y.prior]
        · rw [Set.indicator_of_mem (show y.prior ∈ {x | (D).Fits x d} from before), flows before,
            ite_eq_left same]
          exact setup.intendedModel.reach_mul_step program moved rfl
        · intro z different
          refine Set.indicator_apply_eq_zero.mpr fun fitted => ?_
          rw [flows fitted, ite_eq_left same, mul_eq_zero]
          refine .inr ((PMF.apply_eq_zero_iff _ _).mpr fun member => different ?_)
          exact (setup.intendedModel.prior_of_mem_runBehavioralFrom_one program (running fitted)
            member).2.symm
      · rw [ite_eq_right (mt shared.mp holds), mul_zero, tsum_eq_zero_iff]
        refine fun z => Set.indicator_apply_eq_zero.mpr fun fitted => ?_
        rw [flows fitted, mul_eq_zero]
        refine .inr ?_
        split_ifs with same
        · refine (PMF.apply_eq_zero_iff _ _).mpr fun member => holds ?_
          obtain ⟨moved, prior⟩ := setup.intendedModel.prior_of_mem_runBehavioralFrom_one program
            (running fitted) member
          exact ⟨moved, prior ▸ fitted, same⟩
        · rfl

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
  start := ⟨_, delivery_start, rfl, rfl, fun x fits => by
    obtain ⟨reached, shows, here⟩ := fits
    rw [← (ite_eq_right fun ⟨_, none_, _⟩ => nomatch none_).mp here]
    exact eq_initHistory_of_state (shown_eq_none shows)⟩
  rests _ := id
  fits := delivery_fits wellFormed
  fits_spot := by rintro _ _ _ rfl; exact id
  recalls := delivery_recalls wellFormed covers capacity
  even := by
    intro x d p possible
    cases p with
    | fails => trivial
    | stays next | moves next => rintro _ _ rfl; rfl
    | drops back next => exact (not_possible_drops wellFormed covers capacity possible).elim
  closed := place_eq_none_of_prior wellFormed
  over := delivery_over wellFormed
  finished := delivery_finished wellFormed completes
  passes placed running idle profile _ := by
    rw [show (D).advance _ _ = _ from Outline.complete_advance _ _ _]
    exact delivery_passes wellFormed placed running idle profile
  chance := delivery_chance wellFormed
  acting := delivery_acting wellFormed
  view_eq := delivery_view_eq wellFormed
  key_eq := delivery_key_eq wellFormed
  visible placed possible := delivery_visible wellFormed placed possible.idle
  aware := delivery_aware wellFormed
  tells := delivery_tells wellFormed
  owner := delivery_owner wellFormed
  knows := delivery_knows wellFormed
  plays := by
    intro i h x d acting way choice _
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    rw [show (D).advance _ _ = _ from Outline.complete_advance _ _ _]
    exact turn.plays covers capacity way choice
  silent := by
    intro i h x d acting
    obtain ⟨_, _, _, turn, rfl⟩ := atTurn_of_turn wellFormed acting.1 acting.2
    exact turn.silence
  strays {i} _ _ _ placed _ active choice stray :=
    delivery_strays wellFormed (Nat.zero_lt_of_lt (capacity i)) placed active choice stray
  fails := delivery_fails wellFormed
    (fun control trace _ => opportunity control
      ((bounds.onePacketMenu timeouts leaks).toRawTrace _ _ _ trace))
    (fun control trace _ => inclusion control
      ((bounds.onePacketMenu timeouts leaks).toRawTrace _ _ _ trace)) timely
  drops possible := (not_possible_drops wellFormed covers capacity possible).elim
  punctual := delivery_punctual wellFormed
  waits := delivery_waits
  steady := delivery_steady wellFormed covers capacity
  arrives acting first _ := delivery_arrives wellFormed covers capacity acting first
  overdue := delivery_overdue wellFormed
  before_eq := delivery_before_eq wellFormed
  first acting := delivery_first wellFormed acting
  began := delivery_began wellFormed
  waited_kept := delivery_waited_kept wellFormed
  waited_stays := delivery_waited_stays wellFormed
  waited_moves := delivery_waited_moves wellFormed covers capacity
  waited_drops possible := (not_possible_drops wellFormed covers capacity possible).elim
  waiting := delivery_waiting wellFormed
  dropped possible := (not_possible_drops wellFormed covers capacity possible).elim
  mixes _ _ _ _ possible played moves rest _ d' :=
    delivery_mixes wellFormed covers capacity _ possible played moves rest d'

end Vegas
