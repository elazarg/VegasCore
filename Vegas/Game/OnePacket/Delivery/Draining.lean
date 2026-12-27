module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Shown
public import Vegas.Ledger.Contract.AutomaticCompletion

@[expose] public section

/-! # The contract skips what the program skips

After every step the contract completes the open events of players who have failed
(`Vegas.EventGraphRuntime.State.drain`). The program skips their turns. So both arrive at the same
point (`Vegas.ProgramOutline.drain_settles`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}

/-- The contract completes an event by itself exactly where the program skips a turn. -/
theorem skips_iff_automaticReady {profile : BehavioralProfile setup.program} {rank : Nat}
    {native : EventGraphRuntime.State setup.informationGraph} {point : ProtocolState setup.program}
    (residual : SourceResidual setup profile rank native.config)
    (decoded : decodedPoint setup native.config = some point) :
    PublicState.Skips setup.program (ProtocolState.shown setup.program point) ↔
      ∃ event, native.AutomaticReady event := by
  rw [ProtocolState.skips_iff]
  constructor
  · rintro ⟨event, owner, place, owned, gone⟩
    have ready : native.config.cut.Ready event := by
      have prefix_ := residual.reads.checkpoint.ordered
      have counts := decodeSourcePrefix?_remaining _ _ _ _ _ _ _ _ _ _
        ((decodedPoint_eq_of_isPrefix prefix_).symm.trans decoded)
      obtain rfl : event.val = rank := by omega
      exact prefix_.ready event.isLt
    refine ⟨event, ready, ?_⟩
    rw [show setup.informationGraph.actor? event = some owner from
      (eventOwner?_eq_actor _ _).symm.trans owned]
    exact (mem_disqualified_of_decoded decoded).mp gone
  · rintro ⟨event, eligible⟩
    obtain ⟨owner, owned, gone⟩ := eligible.owned
    exact ⟨event, owner, position_of_ready eligible.1 decoded,
      (eventOwner?_eq_actor _ _).trans owned, (mem_disqualified_of_decoded decoded).mpr gone⟩

/-- The contract stays at a program point while it completes the events of failed players. -/
theorem SourceResidual.exists_drain {profile : BehavioralProfile setup.program} {rank : Nat}
    {native : EventGraphRuntime.State setup.informationGraph}
    (residual : SourceResidual setup profile rank native.config) :
    ∃ rank, Nonempty (SourceResidual setup profile rank native.drain.config) :=
  State.drainFuel_induction (fun next => ∃ rank,
    Nonempty (SourceResidual setup profile rank next.config))
    (fun before event eligible ⟨_, ⟨residual⟩⟩ =>
      let ⟨_, member⟩ := before.completeAutomatic_step event eligible
      let ⟨next, _⟩ := residual.step event eligible.1 _ _ member
      ⟨_, ⟨next⟩⟩) _ native ⟨_, ⟨residual⟩⟩

namespace ProgramOutline

variable {omits : Bool} (O : ProgramOutline setup omits)

/-- **The contract skips the turns of failed players as the program does.** -/
theorem drain_settles {profile : BehavioralProfile setup.program} {rank : Nat}
    {native : EventGraphRuntime.State setup.informationGraph}
    (residual : SourceResidual setup profile rank native.config)
    {first : (setup.offeredProtocol omits).History}
    (state : first.state = decodedPoint setup native.config) :
    (O.outline.settle first).state = decodedPoint setup native.drain.config := by
  suffices passes : ∀ {last : EventGraphRuntime.State setup.informationGraph},
      Relation.ReflTransGen EventGraphRuntime.State.AutomaticStep native last →
        ∃ later, Relation.ReflTransGen O.outline.Skipped first later ∧
          later.state = decodedPoint setup last.config ∧
            ∃ rank, Nonempty (SourceResidual setup profile rank last.config) by
    obtain ⟨later, passes, state, _, ⟨residual⟩⟩ := passes native.drain_trace
    rw [Outline.settle_eq passes, state]
    intro skips
    rw [O.skips_iff, state, decodedPoint_eq residual] at skips
    obtain ⟨event, eligible⟩ := (skips_iff_automaticReady residual (decodedPoint_eq residual)).mp
      skips
    exact native.drain_quiescent event eligible
  intro last path
  induction path with
  | refl => exact ⟨first, .refl, state, rank, ⟨residual⟩⟩
  | @tail before _ _ step ih =>
      obtain ⟨later, passes, state, _, ⟨residual⟩⟩ := ih
      obtain ⟨event, eligible, rfl⟩ := step
      obtain ⟨action, member⟩ := before.completeAutomatic_step event eligible
      obtain ⟨next, _⟩ := residual.step event eligible.1 action _ member
      obtain ⟨point, target, decoded, decoded', reached⟩ :=
        decodedPoint_step residual event eligible.1 action _ member
      have here := state.trans decoded
      have skips := (skips_iff_automaticReady residual decoded).mpr ⟨event, eligible⟩
      have skipped : O.outline.skips later := O.skips_iff.mpr (here ▸ skips)
      obtain ⟨still, after, law⟩ := O.outline.forced skipped
      refine ⟨after, passes.tail ⟨skipped, law⟩, ?_, _, ⟨next⟩⟩
      obtain ⟨_, _, only, sure⟩ := ProtocolState.step_of_skips skips
      rw [sure, PMF.mem_support_pure_iff] at reached
      obtain ⟨final, moved, rfl⟩ := (History.mem_follow_support
        ((setup.offeredProtocol omits).noop_isLegal still.1 still.2)).mp
          (law ▸ (PMF.mem_support_pure_iff after after).mpr rfl)
      have moved' : final ∈ (setup.protocolStep later.state
        (setup.offeredProtocol omits).noop).support := moved
      rw [here] at moved'
      obtain ⟨_, moved', same⟩ := (PMF.mem_support_map_iff _ _ _).mp moved'
      rw [sure, PMF.mem_support_pure_iff] at moved'
      rw [decoded', reached, ← moved']
      exact same.symm

end ProgramOutline

end Vegas
