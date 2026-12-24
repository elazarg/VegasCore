module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.SwapSymmetry
public import Vegas.Game.OnePacket.History.Factorization
public import Interaction.ReactiveRecallEntries
public import Interaction.ReactiveRecallInvariant

@[expose] public section

/-! # Hidden swaps keep operational records

**Operational records.** At a guarded state the swap changes no operational
datum: not the scheduler's view or recall, not the network, and not any
player's late key, since an opening at a reveal turn reads a binding the guard
fixes (`Vegas.operationalState_swap`). So the image of a history under the swap
symmetry has the same operational record (`Vegas.operationalRecord_mapTrace`).

**One player's recall.** Two swaps agreeing at every field visible to a player,
on its actions and at its handles act alike on that player's view, and on every
one-packet response of that player
(`Vegas.EventGraphRuntime.HiddenSwap.action_congr_of_onePacket`), since a
permitted commitment names a handle of its sender. So they act alike on the
player's recall along every history (`Vegas.recall_swap_congr`).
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
  {allowed : Set setup.informationGraph.Inputs}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem swapCandidate_id : swapCandidate (id : Raw L → Raw L) = id := by
  funext candidate
  cases candidate <;> rfl

namespace EventGraphRuntime.HiddenSwap

variable (swap : HiddenSwap setup.informationGraph)

/-- The swap leaves a player's late-delivery key unchanged when every binding
read at a reveal turn of that player is fixed. -/
theorem lateKey_swap (who : Player) (past : List (application setup timeouts leaks).PlayerEntry)
    (observed : (application setup timeouts leaks).PlayerView)
    (fixed : ∀ event, observed.application.publicView.ownTurn? who = some event →
      EventGraph.ResolutionFixed swap.values event) :
    lateKey setup timeouts leaks who (some (past.map swap.entry, swap.view observed)) =
      lateKey setup timeouts leaks who (some (past, observed)) := by
  simp only [lateKey, List.map_map]
  congr 2
  · unfold deliveredValue
    change (match observed.application.publicView.ownTurn? who with
      | none => none
      | some event => _) = _
    cases turn : observed.application.publicView.ownTurn? who with
    | none => rfl
    | some event =>
        have fixedHere := fixed event turn
        unfold EventGraph.ResolutionFixed at fixedHere
        simp only
        cases view : nodeView setup.informationGraph event with
        | bind | sample => rfl
        | resolve owner payload binding checks outputEq codeEq =>
            rw [view] at fixedHere
            simp only
            congr 2
            apply binding.get?_congr
            change (observed.application.observation.store binding.field).map
              (swap.values.value binding.field) = _
            rw [fixedHere, Option.map_id, id_eq]

end EventGraphRuntime.HiddenSwap

/-- **The swap keeps the operational state** of a guarded protocol state. -/
theorem operationalState_swap (swap : HiddenSwap setup.informationGraph)
    (state : (application setup timeouts leaks).ProtocolState)
    (guarded : SwapGuardState setup timeouts swap allowed state) :
    operationalState setup timeouts leaks (swap.protocolState state) =
      operationalState setup timeouts leaks state := by
  cases state with
  | none => rfl
  | some current =>
      change some _ = some _
      congr 1
      simp only [HiddenSwap.control,
        HiddenSwap.observeEnvironment_execution, HiddenSwap.execution_environmentRecall,
        HiddenSwap.execution_network, HiddenSwap.execution_recall, HiddenSwap.observe_execution]
      congr 1
      funext who
      apply swap.lateKey_swap who
      intro event turn
      have ready := (PublicView.ownTurn?_spec _ who event turn).1
      change current.execution.application.publicView.EventReady event at ready
      rw [State.publicView_eventReady] at ready
      have reveal := guarded.reveals event (Or.inl ready)
      unfold RevealFixed at reveal
      unfold EventGraph.ResolutionFixed
      cases view : nodeView setup.informationGraph event with
      | bind | sample => trivial
      | resolve owner payload binding checks outputEq codeEq =>
          rw [view] at reveal
          exact reveal.1

variable [Fintype Player] {bounds : MessageBounds setup.informationGraph}
  {initial : PMF (application setup timeouts leaks).State} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **The image of a history has the same operational record.** -/
theorem operationalRecord_mapTrace (swap : HiddenSwap setup.informationGraph)
    (initialClosed : ∀ state ∈ (initialDistribution setup).support, state.config.inputs ∈ allowed →
      state.swap swap ∈ (initialDistribution setup).support)
    (bounded : ∀ handle raw, raw ∈ bounds.values → swap.raw handle raw ∈ bounds.values)
    (failures : ∀ event, swap.values.ExpiryFixed event) :
    ∀ {state} (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      state)
      (guarded : SwapGuardState setup timeouts swap allowed state),
    operationalRecord setup timeouts leaks bounds horizon scheduler
        ((onePacketSwapSymmetry (timeouts := timeouts) bounds
          (initialDistribution setup) horizon scheduler
          swap initialClosed
          bounded failures).mapTrace trace guarded) =
      operationalRecord setup timeouts leaks bounds horizon scheduler trace
  | _, .start, _ => rfl
  | _, .extend (target := target) prior joint isLegal reached, guarded => by
      rw [StateSymmetry.mapTrace_extend]
      simp only [operationalRecord]
      rw [operationalRecord_mapTrace swap initialClosed bounded failures prior]
      congr 1
      exact operationalState_swap (timeouts := timeouts) swap target guarded


namespace EventGraphRuntime.HiddenSwap

variable {first second : HiddenSwap setup.informationGraph}

omit [Fintype Player] in
/-- Swaps agreeing on a player act alike on that player's view. -/
theorem view_observe_congr {who : Player} (agree : first.AgreesOn second who)
    (current : (application setup timeouts leaks).Execution) :
    first.view (current.observe (application setup timeouts leaks) who) =
      second.view (current.observe (application setup timeouts leaks) who) := by
  obtain ⟨values, actions, raw⟩ := agree
  change (⟨current.network.observe who,
    PlayerView.swap first (current.application.playerView who), current.receipts⟩ :
      (application setup timeouts leaks).PlayerView) = ⟨current.network.observe who,
    PlayerView.swap second (current.application.playerView who), current.receipts⟩
  congr 1
  unfold PlayerView.swap State.playerView
  simp only [EventGraph.PlayerObservation.swap_congr values actions]
  congr 1
  funext slot
  rw [raw slot]

/-- **Swaps agreeing on a player act alike on its one-packet responses**: a
permitted commitment names a handle of its sender. -/
theorem action_congr_of_onePacket {bounds : MessageBounds setup.informationGraph} {who : Player}
    (agree : first.AgreesOn second who)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {observed : (application setup timeouts leaks).PlayerView}
    {response : (application setup timeouts leaks).Action}
    (member : response ∈ bounds.onePacketActions timeouts leaks who past observed) :
    first.action response = second.action response := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some submission =>
      obtain ⟨_, onePacket⟩ := (bounds.mem_onePacketActions _ _ _ _ _ _).mp member
      rcases onePacket with silent | ⟨material, sent, permitted⟩
      · cases silent
      · cases sent
        rw [countPermits_eq_true_iff] at permitted
        obtain ⟨_, correct, _⟩ := permitted
        unfold HiddenSwap.action
        simp only [Option.map_some]
        congr 2
        rcases submissionCall : submission with ⟨⟨packet, opening⟩, evidence⟩
        rw [submissionCall] at correct
        cases packet with
        | commitment event candidate =>
            have owned : candidate.1 = who := correct.2.2.1
            have handleEq : candidate = (who, candidate.2) := by rw [← owned]
            change WitnessedSubmission.mk ⟨_, opening.map (first.raw candidate)⟩ evidence =
              WitnessedSubmission.mk ⟨_, opening.map (second.raw candidate)⟩ evidence
            rw [handleEq, agree.2.2 candidate.2]
        | opening | malformed => rfl

end EventGraphRuntime.HiddenSwap

/-- **Swaps agreeing on a player act alike on its recall** at each of its
information states. -/
theorem recall_swap_congr {first second : HiddenSwap setup.informationGraph} {who : Player}
    (agree : first.AgreesOn second who)
    (history : ((bounds.onePacketMenu timeouts leaks).protocol initial horizon
      scheduler).History)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {observed : (application setup timeouts leaks).PlayerView}
    (decision : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who history.trace = some (past, observed)) :
    past.map first.entry = past.map second.entry := by
  apply List.map_congr_left
  intro recalled member
  obtain ⟨index, inside, rfl⟩ := List.getElem_of_mem member
  have legal := (bounds.onePacketMenu timeouts leaks).recall_entry_legal initial horizon
    scheduler who history past observed decision index inside
  have info : ((bounds.onePacketMenu timeouts leaks).information initial horizon
      scheduler).infoOf who history.trace = (application setup timeouts leaks).observe who
        history.state :=
    (bounds.onePacketMenu timeouts leaks).info initial horizon scheduler who history.trace
  rw [decision] at info
  rcases stateEq : history.state with _ | control
  · rw [stateEq] at info
    cases info
  · rw [stateEq] at info
    change some (past, observed) = (if control.actor = some who then
      some (control.execution.logs who, control.execution.observe _ who) else none) at info
    split at info
    · cases info
      have rawTrace := (bounds.onePacketMenu timeouts leaks).toRawTrace initial horizon
        scheduler (stateEq ▸ history.trace)
      obtain ⟨before, _, _, viewed⟩ := (application setup timeouts leaks).recorded_response_prefix
        initial
        horizon scheduler control rawTrace who _ member
      change (⟨first.view _, first.action _, _⟩ : (application setup timeouts leaks).PlayerEntry) =
        ⟨second.view _, second.action _, _⟩
      rw [HiddenSwap.action_congr_of_onePacket agree legal, viewed,
        HiddenSwap.view_observe_congr agree]
    · cases info

end Vegas
