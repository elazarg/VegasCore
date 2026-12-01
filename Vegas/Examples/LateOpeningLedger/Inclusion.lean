module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Paths

@[expose] public section

/-! # Native late inclusion, expiry and remembered disclosure -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

theorem lottery_command_law (q : Chance)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    command q 8 ((beforeLottery bit label slot seen).observeEnvironment app) =
      mix q.1 q.2.1 q.2.2 (PMF.pure (.include (alice, 0))) (PMF.pure .wait) := by
  have selected : includeLatest alice ((beforeLottery bit label slot seen).observeEnvironment app) =
      .include (alice, 0) := by
    unfold includeLatest
    change (match (beforeLottery bit label slot seen).network.pending.reverse.find?
      (fun message => message.sender == alice) with
      | none => (.wait : app.Command) | some message => .include message.id) = _
    rw [beforeLottery_pending]
    rfl
  change mix q.1 q.2.1 q.2.2 (PMF.pure (includeLatest alice _)) _ = _
  rw [selected]

theorem initial_opening_ready (bit : Bool) (label : Fin 3) :
    ({ initialPhysical bit label with clock := 2 } : app.State).config.cut.Ready aliceEvent := by
  refine ⟨?_, ?_⟩
  · change aliceEvent ∉ (∅ : Finset nativeGraph.EventId)
    decide
  · change (∅ : Finset nativeGraph.EventId) ⊆ ∅
    exact Finset.empty_subset _

def openedPhysical (bit : Bool) (label : Fin 3) : app.State :=
  ({ initialPhysical bit label with clock := 2 } : app.State).complete aliceEvent
    (initial_opening_ready bit label) true (.success bit)

/-- The actual contract accepts the certified late envelope before its
deadline and stores Alice's initialized immutable bit as a successful publication. -/
theorem handle_late_opening (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    app.handle (beforeLottery bit label slot seen).application (openingMessage bit) =
      some (openedPhysical bit label) := by
  rw [beforeLottery_physical,
    reactiveApplication_handle_of_tokenValid deadlines leaks
      _ _ (by rfl)]
  change (handle deadlines _ ⟨(alice, 0), .opening aliceEvent aliceCandidate ⟨.bool, bit⟩⟩).map
    State.drain = _
  rw [handle_opening_eq deadlines _ (alice, 0) aliceEvent aliceCandidate
    alice .bool aliceBinding [] rfl rfl (nodeView_eq_resolve rfl rfl)
    (initial_opening_ready bit label)
    (by change 2 - 0 < 3; decide) (by change alice ∉ (∅ : Finset Player); simp)
    rfl rfl rfl bit rfl rfl (.success bit) rfl, Option.map_some]
  exact congrArg some (State.drain_eq_of_empty (openedPhysical bit label) rfl)

theorem beforeLottery_lookup (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (beforeLottery bit label slot seen).network.lookup (alice, 0) = some (openingMessage bit) := by
  rw [MessageNetwork.lookup, beforeLottery_pending]
  rfl

def acceptedLottery (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) : app.Execution :=
  let pending := beforeLottery bit label slot seen
  { pending.includePending app (alice, 0) with
    environmentRecall := pending.environmentRecall ++
      [⟨pending.observeEnvironment app, .include (alice, 0)⟩] }

def omittedLottery (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) : app.Execution :=
  let pending := beforeLottery bit label slot seen
  recorded pending .wait pending.application

theorem acceptedLottery_physical (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (acceptedLottery bit label slot seen).application = openedPhysical bit label := by
  change ((beforeLottery bit label slot seen).includePending app (alice, 0)).application = _
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, beforeLottery_lookup]
  change (app.handle (beforeLottery bit label slot seen).application
    (openingMessage bit)).getD _ = _
  rw [handle_late_opening]
  rfl

theorem acceptedLottery_receipt (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    ((alice, 0), true) ∈ (acceptedLottery bit label slot seen).receipts := by
  change ((alice, 0), true) ∈ ((beforeLottery bit label slot seen).includePending app
    (alice, 0)).receipts
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, beforeLottery_lookup]
  change ((alice, 0), true) ∈ (beforeLottery bit label slot seen).receipts ++
    [((alice, 0), (app.handle (beforeLottery bit label slot seen).application
      (openingMessage bit)).isSome)]
  rw [handle_late_opening]
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem acceptedLottery_pending (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (acceptedLottery bit label slot seen).network.pending = [] := by
  change ((beforeLottery bit label slot seen).includePending app (alice, 0)).network.pending = _
  unfold ReactiveApplication.Execution.includePending
  rw [MessageNetwork.includePending, beforeLottery_lookup]
  change MessagePool.removeFirst (alice, 0) (beforeLottery bit label slot seen).network.pending = []
  rw [beforeLottery_pending]
  rfl

theorem lottery_round (q : Chance)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    app.round (scheduler q) (latePlayers bit slot)
      (beforeLottery bit label slot seen) =
      mix q.1 q.2.1 q.2.2
        (PMF.pure (acceptedLottery bit label slot seen))
        (PMF.pure (omittedLottery bit label slot seen)) := by
  rw [ReactiveApplication.round]
  change (command q 8 _).bind _ = _
  rw [lottery_command_law, mix_bind, PMF.pure_bind, PMF.pure_bind]
  congr 1
  · simp only [ReactiveApplication.dispatch, ReactiveApplication.Command.actor?,
      ReactiveApplication.Execution.environmentStep, PMF.pure_map, PMF.pure_bind]
    rfl
  · simp only [ReactiveApplication.dispatch, ReactiveApplication.Command.actor?]
    rw [recorded_wait, PMF.pure_bind]
    rfl

theorem openedPhysical_done (bit : Bool) (label : Fin 3) :
    aliceEvent ∈ (openedPhysical bit label).config.cut.completed := by
  change aliceEvent ∈ insert aliceEvent (∅ : Finset nativeGraph.EventId)
  exact Finset.mem_insert_self _ _

theorem openedPhysical_bit (bit : Bool) (label : Fin 3) :
    (openedPhysical bit label).config.store (.inr aliceEvent) = some (.success bit) := by
  rfl


end Vegas.Examples.LateOpeningLedger
