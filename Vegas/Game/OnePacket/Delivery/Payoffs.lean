module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Laws
public import Vegas.Game.Replay.TerminalFailure

@[expose] public section

/-! # The payoffs of the delivered program

A history that has completed the program pays what the program pays
(`Vegas.delivery_pays`). A player that leaves the program has its disqualification utility
(`Vegas.lost_of_left`). On the ledger, a player whose packet is refused, or whose event expires,
owes a failure from then on and ends with its disqualification utility too
(`Vegas.delivery_forfeits`). So the one-packet game delivers the program for its stakes
(`Vegas.delivery_stakes`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h later : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
  {x : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup deadlines leaks}
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

local notation "E" => onePacketProtocol setup deadlines leaks bounds horizon builder
local notation "N" => onePacketInformation setup deadlines leaks bounds horizon builder
local notation "D" => delivery O deadlines leaks bounds horizon builder

/-- What a history of the one-packet game pays when it is over. -/
abbrev deliveredPayoff (who : Player) (final : (E).History) : ℝ :=
  disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks final.state who

/-- **A completed program pays what it pays without a ledger.** -/
theorem delivery_pays
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    deliveredPayoff parameter utility disqualifiedPayoff who h =
      programPayoff parameter utility disqualifiedPayoff who x := by
  have read := delivery_terminalConfig completes placed over
  obtain ⟨terminal, ends⟩ := setup.exists_terminalConfig_of_terminal
    (AdmissionRules.values setup.program) (delivery_finished completes placed over).1
  refine (disqualificationBase_eq_of_sourceConfig _ _ _ _ _ _ _ terminal (read.trans ends)
    who).trans ?_
  rw [read]

omit [Fintype Player] in
/-- **The payoff depends only on what matters**, if the inputs of players that have failed are
irrelevant. -/
theorem programPayoff_congr
    (irrelevant : omits = true → setup.FailedInputsIrrelevant parameter utility)
    {x y : (setup.offeredProtocol omits).History} (same : O.outline.spot x = O.outline.spot y) :
    programPayoff parameter utility disqualifiedPayoff who x =
      programPayoff parameter utility disqualifiedPayoff who y := by
  cases omits with
  | false => rw [O.eq_of_spot same]
  | true =>
      have shows := O.shown_congr same
      have knows {other} := O.observe_congr same (who := other)
      have here := Setup.base_of_trace x.trace
      have there := Setup.base_of_trace y.trace
      unfold programPayoff
      generalize x.state = first at *
      generalize y.state = second at *
      cases first <;> cases second
      · rfl
      · cases shows
      · cases shows
      rename_i first second
      have ends := ProtocolState.terminalConfig_shown (Option.some.inj shows)
      change (ProtocolState.terminalConfig? setup.program first).elim 0 _ =
        (ProtocolState.terminalConfig? setup.program second).elim 0 _
      cases read : ProtocolState.terminalConfig? setup.program first with
      | none =>
          rw [read] at ends
          rw [Option.map_eq_none_iff.mp ends.symm]
      | some final =>
          rw [read] at ends
          obtain ⟨final', read', ends⟩ := Option.map_eq_some_iff.mp ends.symm
          rw [read']
          have outcome : publicOutcome setup.program final' = publicOutcome setup.program final :=
            congrArg (fun view => PublicOutcome.mk view.1 view.2) ends
          change disqualificationUtility _ _ _ (_, _) who = disqualificationUtility _ _ _ (_, _) who
          rw [ProtocolState.initialState_of_terminalConfig _ _ read,
            ProtocolState.initialState_of_terminalConfig _ _ read', outcome]
          unfold disqualificationUtility
          split_ifs with failed
          · rfl
          refine irrelevant rfl _ here _ there _ who failed fun other inside => ?_
          refine ProtocolState.sourceObserve_base_eq_of_observe_eq other _ _ _
            (Option.some.inj (knows fun gone => inside ?_))
          change other ∈ final.disqualified
          rw [← ProtocolState.disqualified_eq_of_terminalConfig setup.program first read]
          exact Setup.mem_out.mp gone

omit [Fintype Player] in
include O in
/-- **A player that has left the program has its disqualification utility.** -/
theorem lost_of_left (gone : who ∈ Setup.out (setup.shown x.state)) :
    Delivery.Lost (programPayoff parameter utility disqualifiedPayoff who) (disqualifiedPayoff who)
      x := by
  intro n final reaches over
  have gone := O.out_of_reachesWithin reaches gone
  obtain ⟨terminal, read⟩ := setup.exists_terminalConfig_of_terminal
    (AdmissionRules.values setup.program) over
  unfold programPayoff
  rw [read]
  refine disqualificationTerminalUtility_of_disqualified _ _ _ _ ?_
  cases current : final.state with
  | none => rw [current] at gone; exact gone.elim
  | some point =>
      rw [current] at gone read
      exact ProtocolState.disqualified_eq_of_terminalConfig setup.program point read ▸
          Setup.mem_out.mp
        gone

/-- **A player who has failed ends with its disqualification utility.** -/
theorem Failing.lost (failing : Failing omits who h) (wellFormed : setup.WellFormed)
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder) :
    Delivery.Lost (deliveredPayoff parameter utility disqualifiedPayoff who)
      (disqualifiedPayoff who)
      h := by
  intro n final reaches over
  induction reaches with
  | refl _ h =>
      have owes : Owing who h.state := failing.resolve_right fun ⟨control, _, refused⟩ => by
        obtain ⟨event, ready, _⟩ := refused.owned
        have done : control.execution.application.config.cut.completed = Finset.univ :=
          completes control refused.rawTrace (refused.current ▸ over)
        exact ready.1 (done ▸ Finset.mem_univ event)
      cases current : h.state with
      | none => rw [current] at over; exact over.elim
      | some control =>
          have trace := h.trace
          rw [current] at over trace
          exact decoded_owesFailure_disqualificationBase_of_complete parameter utility
            disqualifiedPayoff
            who h owes control current (completes control
              ((bounds.onePacketMenu deadlines leaks).toRawTrace _ _ _ trace) over)
  | step joint legal reached _ ih =>
      exact ih (failing.persists wellFormed (History.extend_ne_initHistory _ legal reached) rfl)
        over

/-- **Breaking the rules costs the player who breaks them**: at its turn, or when its event
expires. -/
theorem delivery_forfeits
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    (placed : (D).place h = some (x, d)) (moved : later ≠ (E).initHistory)
    (prior : later.prior = h) (lost : (D).place later = none)
    (blame : d.turn = some who ∨ ((D).Possible x d .fails ∧ d.late = some who)) :
    Delivery.Lost (deliveredPayoff parameter utility disqualifiedPayoff who)
      (disqualifiedPayoff who)
      later := by
  refine Failing.lost (omits := omits) parameter utility disqualifiedPayoff ?_ O.wellFormed
    completes
  rcases blame with turn | ⟨possible, late⟩
  · obtain ⟨control, point, event, turn, _⟩ := atTurn_of_turn placed turn
    have there := turn.place_later moved prior
    rcases turn.later_cases moved prior with ⟨actor, action, acting, member, state⟩ |
      ⟨_, _, _, _, rfl, _⟩
    · obtain rfl := Option.some.inj (acting.symm.trans turn.acting)
      rw [state] at there
      obtain ⟨_ | submission⟩ := action
      · cases lost.symm.trans (there.trans (turn.toStands.silent rfl))
      · obtain ⟨other, at_, named, _⟩ := turn.atTurn_of_submits
          (turn.active turn.ready turn.owned) turn.acting member rfl
        exact .inr ⟨_, point, at_.refused named state (there.symm.trans lost)⟩
    · cases turn.acting
  · rcases place_cases placed with ⟨_, _, rfl⟩ | ⟨control, _, point, stands, rfl⟩
    · cases late
    · have there := stands.place_later moved prior
      rcases stands.later_cases moved prior with ⟨_, _, acting, _, _⟩ |
        ⟨remaining, execution, command, next, rfl, reached, state⟩
      · cases acting.symm.trans (actor_of_fails possible)
      · rw [state] at there
        obtain ⟨_, event, other, opened, acts, failed⟩ := stands.disqualified_of_lost reached
          (there.symm.trans lost)
        obtain ⟨_, _, opened', acts', _⟩ := (RunRecord.late_eq_some_iff _).mp late
        obtain rfl := PublicView.eventReady_unique opened' opened
        obtain rfl := Option.some.inj (acts.symm.trans acts')
        exact .inl (owing_of_disqualified O.wellFormed state failed)

/-- **Whoever could speak out of turn has failed.** -/
theorem delivery_speaks
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    (placed : (D).place h = some (x, d)) (active : (E).active h.state who) (idle : d.turn = none)
    (choice : (N).Choice who ((N).infoOf who h.trace))
    (loud : choice ≠ (D).silence who ((N).infoOf who h.trace))
    (same : (N).infoOf who later.trace = (N).infoOf who h.trace) :
    Delivery.Lost (deliveredPayoff parameter utility disqualifiedPayoff who)
      (disqualifiedPayoff who)
      later := by
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at active
    cases active
  have acting := stands.active_iff.mp active
  have failed : who ∈ control.execution.application.config.disqualified := by
    by_contra kept
    revert choice
    rw [stands.info acting]
    rintro ⟨_, action, member, rfl⟩ loud
    obtain ⟨_ | submission⟩ := action
    · exact loud (Subtype.ext AtTurn.silence_eq.symm)
    · obtain ⟨_, turn, _⟩ := stands.atTurn_of_submits kept acting member rfl
      cases idle.symm.trans turn.turn_eq
  refine Failing.lost (omits := omits) parameter utility disqualifiedPayoff (.inl ?_) O.wellFormed
    completes
  rw [stands.info acting] at same
  cases current : later.state with
  | none =>
      have info := ((bounds.onePacketMenu deadlines leaks).info (initialDistribution setup) horizon
        builder who later.trace).symm.trans same
      rw [current] at info
      cases info
  | some control' =>
      have ends : Ends later control' := ⟨current⟩
      by_cases acting' : control'.actor = some who
      · rw [ends.info acting'] at same
        have sees : control'.execution.application.config.disqualified =
            control.execution.application.config.disqualified :=
          congrArg (fun view : (application setup deadlines leaks).PlayerView =>
            view.application.publicView.observation.disqualifications.disqualified)
              (congrArg Prod.snd (Option.some.inj same))
        exact current ▸ owing_of_disqualified O.wellFormed current (sees ▸ failed)
      · cases (ends.info_of_idle acting').symm.trans same

/-- **A player whose packet is dropped has left the program.** -/
theorem lost_of_dropped
    {back : (setup.offeredProtocol omits).History → (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup deadlines leaks}
    (possible : (D).Possible x d (.drops back next)) (late : d.late = some who) :
    Delivery.Lost (programPayoff parameter utility disqualifiedPayoff who) (disqualifiedPayoff who)
      (back x) := by
  obtain ⟨may, other, before, _, shows, _, acts, same, _⟩ := delivery_leaves possible
  obtain ⟨⟨_, placed, _⟩, _⟩ := possible
  obtain rfl := setup.protocol_singleMover (.values setup.program) _
    (delivery_late_acts placed late shows) acts
  exact same ▸ lost_of_left (O := O) parameter utility disqualifiedPayoff (O.mem_out_left may acts)

/-- **The one-packet game delivers the program for its stakes.** If players may not omit actions,
then the program has to pay at least the disqualification utility. If they may, then the inputs of
players that have failed have to be irrelevant. -/
theorem delivery_stakes
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    (irrelevant : omits = true → setup.FailedInputsIrrelevant parameter utility)
    (below : omits = false → ∀ (final : (setup.offeredProtocol omits).History),
      (setup.offeredProtocol omits).terminal final.state → ∀ who,
        disqualifiedPayoff who ≤ programPayoff parameter utility disqualifiedPayoff who final) :
    (D).Stakes (programPayoff parameter utility disqualifiedPayoff)
      (deliveredPayoff parameter utility disqualifiedPayoff) disqualifiedPayoff where
  pays := delivery_pays parameter utility disqualifiedPayoff completes
  spot same _ := programPayoff_congr (O := O) parameter utility disqualifiedPayoff irrelevant same
  omits := by
    intro who x choice acts omitted y member
    have may : omits = true := by
      cases omits
      · cases (O.omission_eq_none rfl who _).symm.trans omitted
      · rfl
    obtain ⟨other, omitted', _, law⟩ := O.left_spec may acts
    obtain rfl := Option.some.inj (omitted.symm.trans omitted')
    have member : y ∈ (O.outline.advance x
        ((setup.offeredProtocol omits).singletonJoint who choice.1)).support := member
    rw [law, PMF.mem_support_pure_iff] at member
    exact member ▸ lost_of_left (O := O) parameter utility disqualifiedPayoff
      (O.mem_out_left may acts)
  drops := lost_of_dropped parameter utility disqualifiedPayoff
  below := by
    rintro ⟨i, info, never⟩ who x over
    refine below ?_ x over who
    cases O with
    | whole => rfl
    | omissions => cases never
  forfeits := delivery_forfeits parameter utility disqualifiedPayoff completes
  idles placed _ active idle choice loud _ same :=
    delivery_speaks parameter utility disqualifiedPayoff completes placed active idle choice loud
      same

end Vegas
