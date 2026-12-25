module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Fidelity

@[expose] public section

/-! # Honest play is delivered play

An honest player sends the canonical packet for the choice of the program whenever it has a
turn. This is the delivered program with the lottery that always sends
(`Vegas.honestProfile_plays`). So honest play stays on the program and sends everything at
the first opportunity (`Vegas.honest_run_intended`).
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

local notation "N" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "D" => delivery O timeouts leaks bounds horizon scheduler

/-- If players may not omit actions, then whoever is asked without a turn can only keep silent. -/
theorem delivery_idles {h : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History} {x : setup.intendedProtocol.History}
    {d : DeliveryRecord setup timeouts leaks} {who : Player} (placed : (D).place h = some (x, d))
    (active : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).active h.state who)
    (idle : d.turn = none) (choice : (N).Choice who ((N).infoOf who h.trace)) :
    choice = (D).silence who ((N).infoOf who h.trace) := by
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at active
    cases active
  · have acting := stands.active_iff.mp active
    revert choice
    rw [stands.info acting]
    rintro ⟨_, action, member, rfl⟩
    obtain ⟨_ | submission⟩ := action
    · exact Subtype.ext AtTurn.silence_eq.symm
    · obtain ⟨_, turn, _⟩ := stands.atTurn_of_submits
        (stands.clear (O := O) rfl ▸ Finset.notMem_empty who) acting member rfl
      cases idle.symm.trans turn.turn_eq

/-- **Honest play delivers the program**, and always sends. -/
theorem honestProfile_plays (laws : (D).Laws)
    (intended : setup.intendedModel.BehavioralAssessment) :
    (D).Plays (honestProfile setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler intended) intended.strategy fun _ => PMF.pure (some .send) := by
  intro who info asked
  rcases laws.own_or_idle asked with own | ⟨h, x, d, placed, _, active, idle, rfl⟩
  swap
  · rw [Delivery.carry_of_not_own (laws.not_own placed idle)]
    exact pmf_eq_pure_of_support_subset_singleton _ _ fun choice _ =>
      delivery_idles placed active idle choice
  rw [Delivery.carry_of_sure own (omits_eq_zero _ O) rfl]
  obtain ⟨h, x, d, acting, rfl⟩ := own
  obtain ⟨control, point, event, turn, -⟩ := atTurn_of_turn acting.1 acting.2
  rw [turn.info turn.acting]
  exact turn.honestChoice_eq intended

/-- **Honest play stays on the program and is never late.** -/
theorem honest_run_intended [(application setup timeouts leaks).FiniteNature
      (initialDistribution setup) scheduler]
    (laws : (D).Laws)
    (intended : setup.intendedModel.BehavioralAssessment) {fuel : Nat}
    {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
    (reached : h ∈ ((N).runBehavioral (honestProfile setup timeouts leaks bounds
      (initialDistribution setup) horizon scheduler intended) fuel).support) :
    (∀ control, h.state = some control → ∃ point,
      decodedPoint setup control.execution.application.config = some point ∧
        ProtocolState.Intended setup.program point) ∧
      ∀ who, ¬ LateDelivery setup timeouts leaks who ((N).infoOf who h.trace) := by
  classical
  obtain ⟨y, r, placed, onTime⟩ := laws.placed_of_mem (honestProfile_plays laws intended)
    (fun key way first => by
      obtain ⟨_, _, first⟩ := Option.bind_eq_some_iff.mp first
      split at first
      · cases first
      · exact congrArg PMF.pure first) delivery_start (.inl rfl) reached
  have onTime : (D).late r = none := onTime.elim id fun late => late.elim id fun silent => by
    obtain ⟨_, _, _, omitted, _⟩ := silent.exists_omission
    cases (O.omission_eq_none rfl _ _).symm.trans omitted
  refine ⟨fun control current => ?_, fun who late => ?_⟩
  · obtain ⟨_, x, point, stands⟩ := place_eq_some current placed
    exact ⟨point, stands.decoded,
      setup.intended_of_history O.wellFormed x.trace point stands.state⟩
  · obtain ⟨past, view, event, same, pending, entry, recalled, activated⟩ := late
    rcases place_cases placed with ⟨before, -, -⟩ | ⟨control, _, _, stands, same'⟩
    · have info : (N).infoOf who h.trace = none := by
        refine ((bounds.onePacketMenu timeouts leaks).info (initialDistribution setup) horizon
          scheduler who h.trace).trans ?_
        rw [before]
        rfl
      cases info.symm.trans same
    · have turn := stands.atTurn_of_pending pending
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ((turn.info turn.acting).symm.trans same))
      have acting : (D).Acting who h _ _ := ⟨turn.placed, turn.turn_eq⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (turn.placed.symm.trans placed))
      exact Option.some_ne_none who ((delivery_overdue acting
        (turn.prompt_of_again (turn.again_iff.mpr ⟨entry, recalled, activated⟩))).symm.trans
          onTime)

end Vegas
