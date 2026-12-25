module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Laws
public import Vegas.Game.SourceDebtContinuation

@[expose] public section

/-! # The payoffs of the delivered program

A history that has completed the program pays what the program pays
(`Vegas.delivery_pays`). A player whose packet is refused, or whose event expires, owes a
failure from then on and ends with its exit payoff (`Vegas.delivery_forfeits`). So the
one-packet game delivers the program for its stakes (`Vegas.delivery_stakes`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h later : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control} {x : setup.intendedProtocol.History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup timeouts leaks}
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (excludedPayoff : Player → ℝ)

local notation "E" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery setup timeouts leaks bounds horizon scheduler
/-- What a history of the program pays when it is over. -/
abbrev programPayoff (who : Player) (final : setup.intendedProtocol.History) : ℝ :=
  (setup.protocolReadout final.state).elim 0
    fun terminal => utility (setup.parameterOutcome parameter terminal) who

/-- What a history of the one-packet game pays when it is over. -/
abbrev deliveredPayoff (who : Player) (final : (E).History) : ℝ :=
  exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who

/-- **A completed program pays what it pays without a ledger.** -/
theorem delivery_pays (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (over : (E).terminal h.state) :
    deliveredPayoff parameter utility excludedPayoff who h =
      programPayoff parameter utility who x := by
  obtain ⟨control, _, stands, _, _⟩ := delivery_ending wellFormed completes placed over
  have read := delivery_readout wellFormed completes placed over
  rw [stands.current] at read
  unfold deliveredPayoff
  rw [stands.current, exclusionBase_of_not_defaulted _ _ _ _ _ _ _ _
    (stands.clear ▸ Finset.notMem_empty who), read]
  exact setup.intended_exclusionReadoutUtility wellFormed parameter utility excludedPayoff x who

/-- **A player who owes a failure ends with its exit payoff**, and so does a player whose
packet was refused. -/
theorem lost_of_refused_or_owing (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (failing : (∃ control x point, Refused setup timeouts leaks bounds horizon scheduler h control
      x point who) ∨ Owing who h.state) :
    Delivery.Lost (deliveredPayoff parameter utility excludedPayoff who) (excludedPayoff who)
      h := by
  intro n final reaches over
  induction reaches with
  | refl _ h =>
      have owes : Owing who h.state := failing.resolve_left fun ⟨control, _, _, refused⟩ => by
        obtain ⟨event, ready, _⟩ := refused.owned
        have done : control.execution.application.config.cut.completed = Finset.univ :=
          completes control refused.rawTrace (refused.current ▸ over)
        exact ready.1 (done ▸ Finset.mem_univ event)
      cases current : h.state with
      | none => rw [current] at over; exact over.elim
      | some control =>
          have trace := h.trace
          rw [current] at over trace
          exact decoded_owesFailure_exclusionBase_of_complete parameter utility excludedPayoff
            who h owes control current (completes control
              ((bounds.onePacketMenu timeouts leaks).toRawTrace _ _ _ trace) over)
  | step joint legal reached _ ih =>
      refine ih ?_ over
      rcases failing with ⟨_, x, point, refused⟩ | owes
      · refine (refused.later wellFormed (fun same => ?_) rfl).imp_left
          fun ⟨after, still⟩ => ⟨after, x, point, still⟩
        cases congrArg (fun history => history.trace.length) same
      · exact Or.inr (decodedHolds_transition (owesFailure_stepClosed who) _ _ _ _ _ _ owes reached)

/-- **Leaving the program costs the player who leaves it**: at its turn, or when its event
expires. -/
theorem delivery_forfeits (wellFormed : setup.WellFormed)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (placed : (D).place h = some (x, d)) (moved : later ≠ (E).initHistory)
    (prior : later.prior = h) (lost : (D).place later = none)
    (blame : d.turn = some who ∨ ((D).Possible x d .fails ∧ d.late = some who)) :
    Delivery.Lost (deliveredPayoff parameter utility excludedPayoff who) (excludedPayoff who)
      later := by
  refine lost_of_refused_or_owing parameter utility excludedPayoff wellFormed completes ?_
  rcases blame with turn | ⟨possible, late⟩
  · obtain ⟨control, point, event, turn, _⟩ := atTurn_of_turn wellFormed placed turn
    rcases turn.later_cases moved prior with ⟨actor, action, acting, member, state, there⟩ |
      ⟨_, _, _, _, rfl, _⟩
    · obtain rfl := Option.some.inj (acting.symm.trans turn.acting)
      obtain ⟨_ | submission⟩ := action
      · cases lost.symm.trans (there.trans (turn.stands.silent rfl))
      · exact Or.inl ⟨_, x, point, turn.refused state (there.symm.trans lost)⟩
    · cases turn.acting
  · rcases place_cases wellFormed placed with ⟨_, _, rfl⟩ | ⟨control, _, point, stands, rfl⟩
    · cases late
    · rcases stands.later_cases moved prior with ⟨actor, action, acting, member, _, there⟩ |
        ⟨remaining, execution, command, next, rfl, reached, state, there⟩
      · obtain rfl := stands.silent_of_idle acting possible.idle member
        cases lost.symm.trans (there.trans (stands.silent rfl))
      · obtain ⟨event, other, opened, acts, failed⟩ := stands.defaulted_of_lost wellFormed reached
          (there.symm.trans lost)
        obtain ⟨_, _, opened', acts', _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
        obtain rfl := PublicView.eventReady_unique opened' opened
        obtain rfl := Option.some.inj (acts.symm.trans acts')
        exact Or.inr (owing_of_defaulted wellFormed state failed)

/-- **The one-packet game delivers the program for its stakes.** -/
theorem delivery_stakes (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (completes : CompletesPlay timeouts leaks (initialDistribution setup) horizon scheduler)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, excludedPayoff who ≤ utility (setup.parameterOutcome parameter terminal) who) :
    (D).Stakes (programPayoff parameter utility)
      (deliveredPayoff parameter utility excludedPayoff) excludedPayoff where
  pays := delivery_pays parameter utility excludedPayoff wellFormed completes
  spot := by rintro _ _ _ rfl _; rfl
  omits _ offered := nomatch offered
  drops possible := (not_possible_drops wellFormed covers capacity possible).elim
  below := by
    intro _ who x over
    obtain ⟨terminal, read⟩ := setup.exists_protocolReadout_of_terminal
      (CommitmentInterface.values setup.program) over
    unfold programPayoff
    rw [read]
    exact below x terminal read who
  forfeits := delivery_forfeits parameter utility excludedPayoff wellFormed completes
  idles placed _ active idle choice loud :=
    (loud (delivery_idles wellFormed placed active idle choice)).elim

end Vegas
