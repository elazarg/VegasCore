module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Inclusion

@[expose] public section

/-! # Joint law of publication and pending knowledge at the native expiry -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

theorem latePlayers_admissible (q : Chance) (bit : Bool) (slot : Fin 2) (who : Player) :
    menu.Admissible initial horizon (scheduler q) who (latePlayers bit slot who) := by
  intro control _ _ action supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  change (if who = alice ∧ _ then opening bit else ⟨none⟩) ∈ _
  split
  · rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    change _ ∈ bounds.submissions _
    rw [MessageBounds.submissions_mem]
    have covered : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨bit, Finset.mem_univ _, rfl⟩))
    exact ⟨⟨⟨trivial, covered⟩, trivial⟩, trivial, covered⟩
  · rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial

theorem initialPhysical_supported (bit : Bool) (label : Fin 3) :
    initialPhysical bit label ∈ initial.support := by
  apply PMF.mem_support_map_iff _ _ _ |>.mpr
  exact ⟨sourceInitial bit label, (initialDistribution_support _).mpr ⟨_, _, rfl⟩, rfl⟩

theorem initialized_lottery (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    app.runRounds (scheduler q) (latePlayers bit slot) 9 (initialExecution bit label) =
      mix q.1 q.2.1 q.2.2 (PMF.pure (acceptedLottery bit label slot (slot == 0)))
        (PMF.pure (omittedLottery bit label slot (slot == 0))) := by
  rw [show 9 = 4 + 5 from rfl, ReactiveApplication.runRounds_add, beforeBob_run, PMF.pure_bind,
    ReactiveApplication.runRounds, bob_round, PMF.pure_bind, show 4 = 3 + 1 from rfl,
    ReactiveApplication.runRounds_add, beforeLottery_run, PMF.pure_bind,
    ReactiveApplication.runRounds, lottery_round, mix_bind, PMF.pure_bind, PMF.pure_bind]
  rfl

def atDeadline (execution : app.Execution) : app.Execution :=
  recorded execution (.application .advanceClock)
    { execution.application with clock := execution.application.clock + 1 }

def failedPhysical (bit : Bool) (label : Fin 3) : app.State :=
  ({ initialPhysical bit label with clock := 3 } : app.State).complete aliceEvent
    (initial_opening_ready bit label) false .failure

theorem failed_physical_quiescent (bit : Bool) (label : Fin 3) (event : nativeGraph.EventId) :
    ¬ (failedPhysical bit label).AutomaticReady event := by
  change Fin 3 at event
  fin_cases event
  · exact fun h => h.1.1 (Finset.mem_insert_self _ _)
  · exact fun h => (show bob ∉ ({alice} : Finset Player) by decide) h.2
  · exact fun h => (show bob ∉ ({alice} : Finset Player) by decide) h.2

def afterExpiry (bit : Bool) (label : Fin 3) (slot : Fin 2) (included : Bool) : app.Execution :=
  let before := if included then acceptedLottery bit label slot (slot == 0)
    else omittedLottery bit label slot (slot == 0)
  let ticked := atDeadline before
  recorded ticked (.application (.expire aliceEvent))
    (if included then ticked.application else failedPhysical bit label)

/-- The two rounds after the lottery: the clock reaches the deadline, and Alice's event expires. If
the opening was included, then nothing is left to expire. -/
theorem deadline_steps (bit : Bool) (label : Fin 3) (slot : Fin 2) (included : Bool) :
    let start := if included then acceptedLottery bit label slot (slot == 0)
      else omittedLottery bit label slot (slot == 0)
    start.environmentStep app (.application .advanceClock) = PMF.pure (atDeadline start) ∧
      (atDeadline start).environmentStep app (.application (.expire aliceEvent)) =
        PMF.pure (afterExpiry bit label slot included) := by
  intro start
  have source : start.application = if included then openedPhysical bit label
      else { initialPhysical bit label with clock := 2 } := by
    cases included
    · exact beforeLottery_physical ..
    · exact acceptedLottery_physical ..
  have clear : start.application.config.defaulted = ∅ := by rw [source]; cases included <;> rfl
  refine ⟨recorded_clock start clear, ?_⟩
  have e : app.environment (atDeadline start).application (.expire aliceEvent) =
      PMF.pure (if included then (atDeadline start).application else failedPhysical bit label) := by
    change app.environment { start.application with clock := start.application.clock + 1 } _ =
      PMF.pure (if included then { start.application with clock := start.application.clock + 1 }
        else failedPhysical bit label)
    rw [source]
    cases included
    · let s : app.State := { initialPhysical bit label with clock := 3 }
      change (environmentStep deadlines s (.expire aliceEvent)).map State.drain = _
      rw [environmentStep_expire_resolve_eq deadlines s aliceEvent (initial_opening_ready bit label)
        0 rfl (by change 3 ≤ 3; decide) alice .bool aliceBinding [] rfl rfl
        (nodeView_eq_resolve rfl rfl),
        PMF.pure_map]
      exact congrArg PMF.pure (State.drain_eq_of_clear _ (failed_physical_quiescent bit label))
    · let s : app.State := { openedPhysical bit label with clock := 3 }
      change (environmentStep deadlines s (.expire aliceEvent)).map State.drain = PMF.pure s
      rw [environmentStep_expire_of_not_ready deadlines s aliceEvent
        (fun ready => ready.1 (openedPhysical_done bit label)), PMF.pure_map,
        State.drain_eq_of_empty _ rfl]
  simp only [ReactiveApplication.Execution.environmentStep, e, PMF.pure_map]
  rfl

theorem clock_expiry_rounds (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2)
    (included : Bool) :
    app.runRounds (scheduler q) (latePlayers bit slot) 2
        (if included then acceptedLottery bit label slot (slot == 0)
          else omittedLottery bit label slot (slot == 0)) =
      PMF.pure (afterExpiry bit label slot included) := by
  obtain ⟨tick, expire⟩ := deadline_steps bit label slot included
  rw [ReactiveApplication.runRounds, fixed_round q _ _ _ 9 (.application .advanceClock)
    (by cases included <;> rfl) rfl tick]
  refine (PMF.pure_bind _ _).trans ?_
  rw [ReactiveApplication.runRounds, fixed_round q _ _ _ 10 (.application (.expire aliceEvent))
    (by cases included <;> rfl) rfl expire]
  exact (PMF.pure_bind _ _).trans rfl

/-- The opening may expire even though Bob retains Alice's certified bit in his callback log. -/
theorem initialized_expiry (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    app.runRounds (scheduler q) (latePlayers bit slot) 11 (initialExecution bit label) =
      mix q.1 q.2.1 q.2.2 (PMF.pure (afterExpiry bit label slot true))
        (PMF.pure (afterExpiry bit label slot false)) := by
  rw [show 11 = 9 + 2 from rfl, ReactiveApplication.runRounds_add, initialized_lottery,
    mix_bind, PMF.pure_bind, PMF.pure_bind]
  exact congrArg₂ (mix q.1 q.2.1 q.2.2)
    (clock_expiry_rounds q bit label slot true) (clock_expiry_rounds q bit label slot false)

/-- Bob remembers envelopes from his first callback even if the builder omits them. -/
theorem expiry_bob_log (bit : Bool) (label : Fin 3) (slot : Fin 2) (included : Bool) :
    (afterExpiry bit label slot included).logs bob =
      [bobObservationRecord bit label (slot == 0)] := by
  have recordedLog : (beforeLottery bit label slot (slot == 0)).logs bob = _ :=
    beforeLottery_bobRecall bit label slot (slot == 0)
  have kept : (afterExpiry bit label slot included).logs bob =
      (beforeLottery bit label slot (slot == 0)).logs bob := by
    cases included
    · rfl
    · change ((beforeLottery bit label slot _).includePending app (alice, 0)).logs bob = _
      unfold ReactiveApplication.Execution.includePending
      rw [MessageNetwork.includePending, beforeLottery_lookup]
  rw [kept, recordedLog]
  fin_cases slot
  · exact bobObserved_first_recall bit label true
  · exact bobObserved_second_recall bit label

theorem expiry_publication (bit : Bool) (label : Fin 3) (slot : Fin 2) (included : Bool) :
    (afterExpiry bit label slot included).application.config.store (.inr aliceEvent) =
      some (if included then .success bit else .failure) := by
  cases included
  · rfl
  · change (acceptedLottery bit label slot _).application.config.store (.inr aliceEvent) = _
    rw [acceptedLottery_physical]
    exact openedPhysical_bit bit label

/-- The actual initialized ledger gives the same publication lottery at both late turns.
Only sending at the first late turn discloses the bit to Bob before expiry. -/
theorem publication_recall_distribution (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    (app.runRounds (scheduler q) (latePlayers bit slot) 11 (initialExecution bit label)).map
      (fun e => (e.application.config.store (.inr aliceEvent), e.logs bob)) =
    mix q.1 q.2.1 q.2.2
      (PMF.pure (some (.success bit), [bobObservationRecord bit label (slot == 0)]))
      (PMF.pure (some .failure, [bobObservationRecord bit label (slot == 0)])) := by
  rw [initialized_expiry, mix_map, PMF.pure_map, PMF.pure_map]
  simp only [expiry_publication, expiry_bob_log, ↓reduceIte, Bool.false_eq_true]

end Vegas.Examples.LateOpeningLedger
