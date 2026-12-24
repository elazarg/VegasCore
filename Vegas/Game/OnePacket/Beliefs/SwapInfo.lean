module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.SwapRecord

@[expose] public section

/-! # The information state of a swapped history

A hidden swap acts on an information state of the one-packet game entry by entry
on the recall and on the current view (`Vegas.EventGraphRuntime.HiddenSwap.info`).
The image of a history under the swap symmetry is in the swapped information
state of the history, for every player (`Vegas.infoOf_mapTrace`). Swaps agreeing
on a player act alike on its information states (`Vegas.info_congr`), and a swap
that moves nothing keeps every information state
(`Vegas.EventGraphRuntime.HiddenSwap.info_eq_self`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- **The swap of an information state**: the recall entry by entry, and the
current view. -/
def EventGraphRuntime.HiddenSwap.info (swap : HiddenSwap setup.informationGraph) :
    (application setup timeouts leaks).Info → (application setup timeouts leaks).Info :=
  Option.map fun current => (current.1.map swap.entry, swap.view current.2)

/-- Swapping an information state twice gives it back. -/
theorem EventGraphRuntime.HiddenSwap.info_involutive (swap : HiddenSwap setup.informationGraph) :
    Function.Involutive (swap.info (timeouts := timeouts) (leaks := leaks)) := by
  rintro (_ | ⟨past, observed⟩)
  · rfl
  · change some ((past.map swap.entry).map swap.entry, swap.view (swap.view observed)) = _
    rw [List.map_map, swap.view_involutive]
    congr
    conv_rhs => rw [← List.map_id past]
    exact List.map_congr_left fun entry _ => swap.entry_involutive entry

/-- A swap moving no value, no action and no candidate keeps every information
state. -/
theorem EventGraphRuntime.HiddenSwap.info_eq_self {swap : HiddenSwap setup.informationGraph}
    (values : ∀ field, swap.values.value field = id)
    (actions : ∀ event, swap.values.action event = id) (raw : ∀ handle, swap.raw handle = id)
    (info : (application setup timeouts leaks).Info) : swap.info info = info := by
  have applicationEq : ∀ view : EventGraphRuntime.PlayerView setup.informationGraph,
      PlayerView.swap swap view = view := by
    rintro ⟨who, publicView, observation, candidates⟩
    unfold PlayerView.swap
    simp only [EventGraphRuntime.PlayerView.mk.injEq, true_and]
    refine ⟨heq_of_eq ?_, ?_⟩
    · apply EventPlayerObservation.ext
      · rfl
      · funext field
        change (observation.store field).map (swap.values.value field) = _
        rw [values field, Option.map_id, id_eq]
      · change observation.ownActions.map swap.values.completion = _
        conv_rhs => rw [← List.map_id observation.ownActions]
        refine List.map_congr_left fun completion _ => ?_
        simp only [EventGraph.ValueSwap.completion, actions, Option.map_id]
        rfl
      · rfl
    · funext slot
      rw [raw, swapCandidate_id, id_eq]
  have viewEq : ∀ view : (application setup timeouts leaks).PlayerView,
      swap.view view = view := by
    rintro ⟨messages, view, receipts⟩
    change (⟨messages, PlayerView.swap swap view, receipts⟩ :
      (application setup timeouts leaks).PlayerView) = _
    rw [applicationEq]
  have actionEq : ∀ action : (application setup timeouts leaks).Action,
      swap.action action = action := by
    rintro ⟨_ | ⟨⟨packet, opening⟩, evidence⟩⟩
    · rfl
    · change (⟨some ⟨(Submission.mk packet opening).swap swap, evidence⟩⟩ :
        (application setup timeouts leaks).Action) = _
      cases packet with
      | commitment event handle =>
          change (⟨some ⟨⟨_, opening.map (swap.raw handle)⟩, evidence⟩⟩ :
            (application setup timeouts leaks).Action) = _
          rw [raw, Option.map_id, id_eq]
      | opening | malformed => rfl
  rcases info with _ | ⟨past, view⟩
  · rfl
  · change some (past.map swap.entry, swap.view view) = _
    rw [viewEq]
    congr 2
    conv_rhs => rw [← List.map_id past]
    refine List.map_congr_left fun entry _ => ?_
    change (⟨swap.view entry.beforeView, swap.action entry.action, entry.emitted⟩ :
      (application setup timeouts leaks).PlayerEntry) = _
    rw [viewEq, actionEq]
    rfl

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph}
  {initial : PMF (application setup timeouts leaks).State} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler} {allowed : Set
    setup.informationGraph.Inputs}

/-- **The image of a history is in the swapped information state** of every
player. -/
theorem infoOf_mapTrace (swap : HiddenSwap setup.informationGraph)
    [InitialAcceptedCompleted (timeouts := timeouts) (leaks := leaks) initial]
    (initialClosed : ∀ state ∈ initial.support, state.config.inputs ∈ allowed →
      state.swap swap ∈ initial.support)
    (bounded : ∀ handle raw, raw ∈ bounds.values → swap.raw handle raw ∈ bounds.values)
    (failures : ∀ event, swap.values.ExpiryFixed event)
    (who : Player) {state : (application setup timeouts leaks).ProtocolState}
    (trace : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).Trace state) (guarded : SwapGuardState setup timeouts swap allowed state) :
    ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who
      ((onePacketSwapSymmetry (timeouts := timeouts) bounds initial horizon scheduler swap
        initialClosed
        bounded failures).mapTrace trace guarded) =
      swap.info (((bounds.onePacketMenu timeouts leaks).information initial
        horizon
        scheduler).infoOf who trace) := by
  have info : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who trace = (application setup timeouts leaks).observe who state :=
    (bounds.onePacketMenu timeouts leaks).info initial horizon scheduler who trace
  have mappedInfo : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who ((onePacketSwapSymmetry (timeouts := timeouts) bounds initial horizon
        scheduler swap
        initialClosed bounded failures).mapTrace trace guarded) =
      (application setup timeouts leaks).observe who (swap.protocolState
        state) :=
    (bounds.onePacketMenu timeouts leaks).info initial horizon scheduler who _
  rw [mappedInfo, info]
  cases state with
  | none => rfl
  | some control =>
      change (if control.actor = some who then
          some ((control.execution.logs who).map swap.entry,
            (swap.execution control.execution).observe _ who) else none) =
        swap.info (if control.actor = some who then
          some (control.execution.logs who, control.execution.observe _ who) else none)
      split
      · rw [swap.observe_execution]
        rfl
      · rfl

/-- **Swaps agreeing on a player act alike on its information states.** -/
theorem info_congr {first second : HiddenSwap setup.informationGraph} {who : Player}
    (agree : first.AgreesOn second who)
    (history : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History) :
    first.info (((bounds.onePacketMenu timeouts leaks).information initial horizon
        scheduler).infoOf who history.trace) =
      second.info (((bounds.onePacketMenu timeouts leaks).information initial horizon
        scheduler).infoOf who history.trace) := by
  cases decision : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who history.trace with
  | none => rfl
  | some current =>
      obtain ⟨past, observed⟩ := current
      change some (past.map first.entry, first.view observed) =
        some (past.map second.entry, second.view observed)
      rw [recall_swap_congr (timeouts := timeouts) agree history decision]
      have info : ((bounds.onePacketMenu timeouts leaks).information initial horizon
          scheduler).infoOf who history.trace = (application setup timeouts leaks).observe who
            history.state :=
        (bounds.onePacketMenu timeouts leaks).info initial horizon scheduler who history.trace
      rw [decision] at info
      cases stateEq : history.state with
      | none => rw [stateEq] at info; cases info
      | some control =>
          rw [stateEq] at info
          change some (past, observed) = (if control.actor = some who then
            some (control.execution.logs who, control.execution.observe _ who) else none) at info
          split at info
          · cases info
            rw [HiddenSwap.view_observe_congr agree]
          · cases info

end Vegas
