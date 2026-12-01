module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Forfeit
public import Vegas.Examples.LateOpeningLedger.Externality

@[expose] public section

/-! # The sender's protected alternative against arbitrary receiver policies -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Enforcement
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

def publishFirst (past : List app.PlayerEntry) (view : app.PlayerView) : PMF app.Action :=
  let bit := decide (view.application.candidates (.initial aliceInput) = .openable ⟨.bool, true⟩)
  PMF.pure (if past.isEmpty then opening bit else ⟨none⟩)

private theorem protected_action (bit : Bool) (label : Fin 3) :
    publishFirst [] ((initialExecution bit label).observe app alice) = PMF.pure (opening bit) := by
  unfold publishFirst
  cases bit <;> rfl

theorem publishFirst_admissible (q : Chance) :
    menu.Admissible initial horizon (scheduler q) alice publishFirst := by
  intro control _ _ action supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  change (if _ then opening _ else ⟨none⟩) ∈ _
  split
  · rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    change _ ∈ bounds.submissions _
    apply (MessageBounds.submissions_mem ..).mpr
    have covered (bit : Bool) : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
      Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨bit, Finset.mem_univ _, rfl⟩))
    exact ⟨⟨⟨trivial, covered _⟩, trivial⟩, trivial, covered _⟩
  · rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial

private def firstSent (bit : Bool) (label : Fin 3) : app.Execution :=
  let start := initialExecution bit label
  (recorded start (.activate alice) start.application).respond app alice (opening bit)

private def firstReceipt (bit : Bool) (label : Fin 3) : app.Execution :=
  let sent := firstSent bit label
  { sent.includePending app (alice, 0) with environmentRecall := sent.environmentRecall ++
      [⟨sent.observeEnvironment app, .include (alice, 0)⟩] }

private theorem first_packet (bit : Bool) (label : Fin 3) :
    app.packet (initialPhysical bit label) alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)) =
      (openingMessage bit).payload := by
  rw [windowOpening_packet deadlines leaks alice aliceEvent aliceCandidate _ _ [] rfl rfl]
  rfl

private theorem first_network (bit : Bool) (label : Fin 3) :
    (firstSent bit label).network =
      (MessageNetwork.empty.submit alice (openingMessage bit).payload).2 := by
  change (MessageNetwork.empty.submit alice (app.packet (initialPhysical bit label) alice []
    (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)))).2 = _
  rw [first_packet]

private theorem first_rounds (q : Chance) (players : Player → app.Policy)
    (honest : players alice = publishFirst) (bit : Bool) (label : Fin 3) :
    app.runRounds (scheduler q) players 2 (initialExecution bit label) =
      PMF.pure (firstReceipt bit label) := by
  let start := initialExecution bit label
  let sent := firstSent bit label
  have first : app.round (scheduler q) players start = PMF.pure sent := by
    rw [fixed_round q _ start (recorded start (.activate alice) start.application) 0
      (.activate alice) rfl rfl (recorded_activation start)]
    change ((players alice) [] (start.observe app alice)).map _ = _
    rw [honest, protected_action, PMF.pure_map]
    rfl
  have pick : includeLatest alice (sent.observeEnvironment app) = .include (alice, 0) := by
    unfold includeLatest
    change (match sent.network.pending.reverse.find? (fun m => m.sender == alice) with
      | none => (.wait : app.Command) | some msg => .include msg.id) = _
    rw [show sent.network = _ from first_network ..]
    rfl
  have second : app.round (scheduler q) players sent = PMF.pure (firstReceipt bit label) := by
    rw [fixed_round q players sent (firstReceipt bit label) 1 (.include (alice, 0)) rfl
      (congrArg PMF.pure pick) (by
        simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]; rfl)]
    rfl
  rw [ReactiveApplication.runRounds, first, PMF.pure_bind, ReactiveApplication.runRounds, second,
    PMF.pure_bind, ReactiveApplication.runRounds]

private theorem first_stored (bit : Bool) (label : Fin 3) :
    (firstReceipt bit label).application.config.store (.inr aliceEvent) =
      some (.success bit) := by
  let s := initialPhysical bit label
  let sent := firstSent bit label
  have found : sent.network.lookup (alice, 0) = some (openingMessage bit) := by
    rw [show sent.network = _ from first_network ..]
    rfl
  change (sent.includePending app (alice, 0)).application.config.store _ = _
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  rw [found]
  change ((app.handle s (openingMessage bit)).getD s).config.store _ = _
  rw [reactiveApplication_handle_of_tokenValid deadlines leaks _ _ rfl]
  change (((handle deadlines s ⟨(alice, 0), .opening aliceEvent aliceCandidate ⟨.bool, bit⟩⟩).map
    State.drain).getD s).config.store _ = _
  let ready : s.config.cut.Ready aliceEvent := initial_opening_ready bit label
  rw [handle_opening_eq deadlines _ (alice, 0) aliceEvent aliceCandidate alice .bool aliceBinding []
    rfl rfl (nodeView_eq_resolve rfl rfl) ready (by change 0 - 0 < 3; decide)
    (by change alice ∉ (∅ : Finset Player); simp) rfl rfl rfl bit rfl rfl (.success bit) rfl,
    Option.map_some, Option.getD_some]
  exact Config.Step.path_store_of_some (State.drain_graph_steps _)
    _ _ (s.config.complete_output_same aliceEvent ready true (.success bit))

private theorem sender_clean (q : Chance) (players : Player → app.Policy)
    (honest : players alice = publishFirst) (bit : Bool) (label : Fin 3) (final : app.Execution)
    (tail : final ∈ (app.runRounds (scheduler q) players 24 (firstReceipt bit label)).support) :
    ∀ packet ∈ final.network.inputs, packet.sender = alice → packet = openingMessage bit := by
  let clean (e : app.Execution) := 0 < (e.logs alice).length ∧
    ∀ packet ∈ e.network.inputs, packet.sender = alice → packet = openingMessage bit
  have keep : app.PolicyInvariant players clean := by
    constructor
    · rintro e who action ⟨length, before⟩ chosen
      refine ⟨by rw [app.respond_recall_length]; omega, ?_⟩
      by_cases same : who = alice
      · subst who
        rw [honest] at chosen
        obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
        have quiet : (e.logs alice).isEmpty = false := by
          cases h : e.logs alice with
          | nil => simp [h] at length
          | cons => rfl
        simp only [quiet, Bool.false_eq_true, ↓reduceIte]
        exact before
      · intro packet member owned
        rcases action with ⟨_ | submission⟩
        · exact before packet member owned
        · change packet ∈ e.network.inputs ++ [_] at member
          rcases List.mem_append.mp member with earlier | added
          · exact before packet earlier owned
          · obtain rfl := List.mem_singleton.mp added
            exact (same owned).elim
    · rintro e next cmd ⟨length, before⟩ moved
      exact ⟨by rw [app.environmentStep_recall _ _ _ moved]; exact length, by
        rw [app.environmentStep_inputs _ _ _ moved]; exact before⟩
  apply (keep.runRounds (scheduler q) 24 _ final _ tail).2
  refine ⟨?_, ?_⟩
  · change 0 < (((firstSent bit label).includePending app (alice, 0)).logs alice).length
    rw [ReactiveApplication.Execution.includePending_recall]
    exact Nat.zero_lt_one
  · have inputs : (firstReceipt bit label).network.inputs = [openingMessage bit] := by
      change ((firstSent bit label).includePending app (alice, 0)).network.inputs = _
      unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
      rw [first_network]
      rfl
    intro packet member _
    rw [inputs] at member
    exact List.mem_singleton.mp member

/-- One view-dependent sender policy guarantees successful publication and a nonnegative
settled payoff for each initial draw, even against arbitrary admissible receiver traffic. -/
theorem protected_payoff_nonnegative (q : Chance) (players : Player → app.Policy)
    (honest : players alice = publishFirst)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    {reward : ℝ} (positive : 0 ≤ reward) (forfeit : ℝ) (deposit : Player → ℝ)
    (bit : Bool) (label : Fin 3) (final : app.Execution)
    (reached : final ∈ (app.runRounds (scheduler q) players horizon
      (initialExecution bit label)).support) :
    final.application.config.store (.inr aliceEvent) = some (.success bit) ∧
      0 ≤ payoff reward forfeit deposit (app.finished final) alice := by
  have tail := reached
  change final ∈ (app.runRounds (scheduler q) players (2 + 24) _).support at tail
  rw [ReactiveApplication.runRounds_add, first_rounds q players honest, PMF.pure_bind] at tail
  have stored := Config.Step.path_store_of_some
    (reactive_runRounds_graph_steps deadlines leaks (scheduler q) players 24 _ final tail)
    _ _ (first_stored bit label)
  refine ⟨stored, ?_⟩
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q)
    (initialPhysical bit label) (initialPhysical_supported bit label)
  obtain ⟨last⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) players
    allowed 0 horizon _ final initialTrace reached
  have raw := menu.toRawTrace _ _ _ last
  have clean := no_charge_of_single_opening q bit final raw (sender_clean q players honest bit
    label final tail)
  obtain ⟨source, read⟩ := serviceSourceReadout_exists_of_terminal setup
    setup.informationDependencies deadlines.duration leaks ⟨0, none, final⟩
      (completes q _ raw ⟨rfl, rfl⟩)
  change sourceReadout setup deadlines leaks (app.finished final) = some source at read
  rw [payoff, TerminalAudit.utility, clean, zero_mul, sub_zero]
  change 0 ≤ (sourceReadout setup deadlines leaks (app.finished final)).elim 0 _
  rw [read]
  change 0 ≤ grossUtility reward _ alice - forfeit *
    (failedReveals program alice (publicOutcome program source) : ℝ)
  rw [sender_failed_count final source read (.success bit) stored]
  simpa using (alice_gross_bounds positive (setup.parameterOutcome parameter source)).1

/-- A sender strategy that surely misses protected publication on a given draw has
a strictly profitable unilateral replacement whenever the expected forfeit exceeds the reward.
The receiver's entire policy is held fixed, including replies to unexpected packets. -/
theorem missing_protection_strictly_suboptimal (q : Chance) (canDrop : q.1 < 1)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (large : reward < (1 - q.1) * forfeit) (deposit : Player → ℝ) (funded : 0 ≤ deposit alice)
    (players : Player → app.Policy)
    (allowed : ∀ who, menu.Admissible initial horizon (scheduler q) who (players who))
    (bit : Bool) (label : Fin 3)
    (miss : ∀ e ∈ (app.runRounds (scheduler q) players 2 (initialExecution bit label)).support,
      aliceEvent ∉ e.application.config.cut.completed) :
    let value := fun final => payoff reward forfeit deposit (app.finished final) alice
    expect (app.runRounds (scheduler q) players horizon (initialExecution bit label)) value <
      expect (app.runRounds (scheduler q) (Function.update players alice publishFirst) horizon
        (initialExecution bit label)) value := by
  intro value
  let updated := Function.update players alice publishFirst
  have honest : updated alice = publishFirst := Function.update_self ..
  have covered (who : Player) :
      menu.Admissible initial horizon (scheduler q) who (updated who) := by
    by_cases same : who = alice
    · subst who
      rw [honest]
      exact publishFirst_admissible q
    · simpa only [updated, Function.update_of_ne same] using allowed who
  have security : 0 ≤ expect (app.runRounds (scheduler q) updated horizon
      (initialExecution bit label)) value :=
    expect_nonneg _ _ fun final reached => (protected_payoff_nonnegative q updated honest covered
      positive forfeit deposit bit label final reached).2
  apply lt_of_lt_of_le _ security
  have bound := sender_payoff_abs_bound positive penalty deposit funded
  rw [show horizon = 2 + 24 from rfl, ReactiveApplication.runRounds_add,
    expect_bind_tower_bounded _ _ value (fun e => bound (app.finished e))]
  apply lt_of_le_of_lt _ (sub_neg.mpr large)
  apply expect_le_const _ _
    (payoffIntegrable_of_bounded _ _ fun _ => expect_abs_le_of_bounded
      (show 0 ≤ reward + 2 * forfeit + deposit alice by linarith)
      (fun e => bound (app.finished e))) _
  intro early supported
  obtain ⟨initialTrace⟩ := menu.trace_initial initial horizon (scheduler q)
    (initialPhysical bit label) (initialPhysical_supported bit label)
  obtain ⟨earlyTrace⟩ := menu.trace_runRounds_of_admissible initial horizon (scheduler q) players
    allowed 24 2 _ early initialTrace supported
  exact missed_protected_payoff_le q canDrop positive penalty deposit funded players allowed early
    earlyTrace (miss early supported)

end Vegas.Examples.LateOpeningLedger
