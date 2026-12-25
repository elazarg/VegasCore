module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Choice.HonestResponse
public import Vegas.Game.OnePacket.History.OwnerRecall
public import Vegas.Game.OnePacket.History.OwnerSettled

@[expose] public section

/-! # What a player remembers is fixed by its record and its values

Take two histories of the one-packet game in which a player has seen the same traffic, the
same contract and the same receipts at each of its turns, and has sent the same packets. If
the player ends with the same values and the same meanings of its handles, and has followed the
rules, then it remembers the same (`Vegas.ownerInfo_eq_of_traces`): no recalled view and no
recalled response tells the two histories apart.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

omit [Fintype Player] in
private theorem outputs_eq_of_emitted
    {first second : List (application setup timeouts leaks).PlayerEntry}
    (same : first.map ReactiveApplication.PlayerEntry.emitted =
      second.map ReactiveApplication.PlayerEntry.emitted) :
    (application setup timeouts leaks).outputs first =
      (application setup timeouts leaks).outputs second := by
  have outputs : ∀ past : List (application setup timeouts leaks).PlayerEntry,
      (application setup timeouts leaks).outputs past =
        (past.map ReactiveApplication.PlayerEntry.emitted).filterMap id := fun past => by
    rw [List.filterMap_map]
    rfl
  rw [outputs, outputs, same]

omit [Fintype Player] in
private theorem view_eq {left right : (application setup timeouts leaks).PlayerView}
    (operational : operationalView setup timeouts leaks left =
      operationalView setup timeouts leaks right)
    (same : left.application = right.application) : left = right := by
  obtain ⟨_, _, _⟩ := left
  obtain ⟨_, _, _⟩ := right
  cases same
  cases operational
  rfl

/-- **A player remembers the same** in two histories with the same record, if it ends with the
same values and the same meanings, and has followed the rules. -/
theorem ownerInfo_eq_of_traces {first second : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some first))
    (trace' : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some second))
    {point point' : ProtocolState setup.program}
    (decoded : decodedPoint setup first.execution.application.config = some point)
    (decoded' : decodedPoint setup second.execution.application.config = some point')
    {who : Player} (kept : ProtocolState.IntendedFor who setup.program point)
    (kept' : ProtocolState.IntendedFor who setup.program point')
    (current : operationalView setup timeouts leaks
        (first.execution.observe (application setup timeouts leaks) who) =
      operationalView setup timeouts leaks
        (second.execution.observe (application setup timeouts leaks) who))
    (recalled : (first.execution.logs who).map (fun entry =>
        (operationalView setup timeouts leaks entry.beforeView, entry.emitted)) =
      (second.execution.logs who).map fun entry =>
        (operationalView setup timeouts leaks entry.beforeView, entry.emitted))
    (store : ∀ field, setup.informationGraph.fieldVisibleTo who field →
      first.execution.application.config.store field =
        second.execution.application.config.store field)
    (candidates : ∀ slot, first.execution.application.candidates.lookup (who, slot) =
      second.execution.application.candidates.lookup (who, slot)) :
    (first.execution.logs who,
        first.execution.observe (application setup timeouts leaks) who) =
      (second.execution.logs who,
        second.execution.observe (application setup timeouts leaks) who) := by
  have settled := ownerSettled_of_trace trace decoded kept
  have settled' := ownerSettled_of_trace trace' decoded' kept'
  have emitted : (first.execution.logs who).map ReactiveApplication.PlayerEntry.emitted =
      (second.execution.logs who).map ReactiveApplication.PlayerEntry.emitted := by
    have sent := congrArg (List.map Prod.snd) recalled
    rwa [List.map_map, List.map_map] at sent
  have publicOf : ∀ {left right : (application setup timeouts leaks).PlayerView},
      operationalView setup timeouts leaks left = operationalView setup timeouts leaks right →
        left.application.publicView = right.application.publicView := congrArg Prod.fst
  refine Prod.ext (List.ext_getElem (by simpa using congrArg List.length recalled) ?_)
    (view_eq current ?_)
  · intro k inside inside'
    obtain ⟨operational, sent⟩ : operationalView setup timeouts leaks
          (first.execution.logs who)[k].beforeView =
        operationalView setup timeouts leaks (second.execution.logs who)[k].beforeView ∧
        (first.execution.logs who)[k].emitted = (second.execution.logs who)[k].emitted := by
      have entry := congrArg (fun list => list[k]?) recalled
      simpa only [List.getElem?_map, List.getElem?_eq_getElem inside,
        List.getElem?_eq_getElem inside', Option.map_some, Option.some.injEq,
        Prod.mk.injEq] using entry
    have past : (application setup timeouts leaks).outputs ((first.execution.logs who).take k) =
        (application setup timeouts leaks).outputs ((second.execution.logs who).take k) :=
      outputs_eq_of_emitted (by rw [List.map_take, List.map_take, emitted])
    obtain ⟨before, view, earlier, recorded⟩ := recallRecord_of_trace trace first rfl who k inside
    obtain ⟨after, view', earlier', recorded'⟩ :=
      recallRecord_of_trace trace' second rfl who k inside'
    rw [← past] at earlier'
    have known : ReactiveApplication.ResponseMenu.knownPackets
        ((first.execution.logs who).take k) (first.execution.logs who)[k].beforeView =
        ReactiveApplication.ResponseMenu.knownPackets ((second.execution.logs who).take k)
          (second.execution.logs who)[k].beforeView := by
      unfold ReactiveApplication.ResponseMenu.knownPackets
      rw [past, show (first.execution.logs who)[k].beforeView.messages =
        (second.execution.logs who)[k].beforeView.messages from
          congrArg (fun view => view.2.1) operational]
    rw [known] at recorded
    have seen := view_eq operational (view.trans ((playerView_eq_of_settled settled settled' store
      candidates earlier earlier' (by
        have public_ := publicOf operational
        rw [view, view'] at public_
        exact public_)).trans view'.symm))
    have acted := recorded.action_eq candidates recorded' sent
    generalize (first.execution.logs who)[k] = left at seen acted sent
    generalize (second.execution.logs who)[k] = right at seen acted sent
    obtain ⟨_, _, _⟩ := left
    obtain ⟨_, _, _⟩ := right
    cases seen
    cases acted
    cases sent
    rfl
  · have outputs := outputs_eq_of_emitted emitted
    have earlier := OwnerEarlier.now trace who
    have earlier' := OwnerEarlier.now trace' who
    rw [← outputs] at earlier'
    exact playerView_eq_of_settled settled settled' store candidates earlier earlier'
      (publicOf current)

end Vegas
