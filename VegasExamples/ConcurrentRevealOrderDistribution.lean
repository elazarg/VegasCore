module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.Auction.CommitRevealAuction
public import Vegas.Compile.Policy.Basic
public import Vegas.EventGraph.Canonical.Distribution
public import Vegas.EventGraph.Canonical.Step

@[expose] public section

/-! # Withholding decisions depend on the order of concurrent reveals

The value-only auction profile reveals conditionally. Its two ready foreign
publications have different terminal store laws under its actual raw policies.
This concerns unrestricted source profiles, not profiles of the abstract game
profiles or sequential-equilibrium preservation.
-/

noncomputable section
namespace Vegas.Examples.ConcurrentRevealOrderDistribution
open SourceProgram EventGraph
open CommitRevealAuction
abbrev graph := (toProgramOrderGraph program).relaxReveals
instance : NeZero (toProgramOrderGraph program).order.eventCount := ⟨by decide⟩
instance : NeZero graph.order.eventCount := ⟨by decide⟩
abbrev initial : graph.Config := Config.initial (encodeInputs (Env.empty (CellVal simpleExpr)))
theorem first_ready : initial.cut.Ready 0 := by decide
abbrev first : graph.Config := initial.complete 0 first_ready (some (.success 6)) (.success 6)
theorem second_ready : first.cut.Ready 1 := by
  constructor
  · decide
  · intro prior member
    have earlier := graph.order.predecessor_lt member
    change prior.val < 1 at earlier
    have same : prior = 0 := Fin.ext (by change prior.val = 0; omega)
    subst prior
    decide
abbrev bound : graph.Config := first.complete 1 second_ready (some (.success 4)) (.success 4)
theorem reveals_independent : (toProgramOrderGraph program).IndependentReveals 2 3 := by
  constructor
  · trivial
  constructor
  · trivial
  constructor
  · decide
  · decide

theorem alice_ready : bound.cut.Ready 2 := by
  constructor
  · decide
  · intro prior member
    have earlier := graph.order.predecessor_lt member
    change prior.val < 2 at earlier
    fin_cases prior
    · decide
    · decide
    · norm_num [graph, toProgramOrderGraph, program, eventCount, EventOrder.sequential] at earlier
    · norm_num [graph, toProgramOrderGraph, program, eventCount, EventOrder.sequential] at earlier

theorem bob_ready : bound.cut.Ready 3 := by
  constructor
  · decide
  · intro prior member
    have earlier := graph.order.predecessor_lt member
    change prior.val < 3 at earlier
    fin_cases prior
    · decide
    · decide
    · exact False.elim ((((toProgramOrderGraph program).relaxReveals_predecessors 2 3).mp
        member).2 reveals_independent)
    · norm_num [graph, toProgramOrderGraph, program, eventCount, EventOrder.sequential] at earlier
abbrev attempted : graph.Config := bound.complete 2 alice_ready true (.success 6)
abbrev compiled := id
  (compileEventProfile program (fun who => (profile 6 who).1))
theorem bob_actor : graph.actor? 3 = some Player.bob := by rfl
theorem bob_before_alice :
    compiled Player.bob 3 bob_actor (graph.playerObserve Player.bob bound) (by decide) =
    PMF.pure true := by rfl
theorem bob_after_alice :
    compiled Player.bob 3 bob_actor (graph.playerObserve Player.bob attempted) (by decide) =
    PMF.pure false := by rfl
theorem initial_step : initial.step 0 first_ready (some (.success 6)) = PMF.pure first := by
  rw [initial.step_eq_map_of_eval 0 first_ready (some (.success 6))
    (PMF.pure (PublicationResult.success (6 : Int))) (by rfl)]
  exact PMF.pure_map _ _

theorem first_step : first.step 1 second_ready (some (.success 4)) = PMF.pure bound := by
  rw [first.step_eq_map_of_eval 1 second_ready (some (.success 4))
    (PMF.pure (PublicationResult.success (4 : Int))) (by rfl)]
  exact PMF.pure_map _ _

theorem bound_reachable : Config.Reachable initial.inputs bound := by
  have previous : Config.Reachable initial.inputs first :=
    .step .initial 0 first_ready (some (.success 6)) first (by rw [initial_step]; simp)
  exact .step previous 1 second_ready (some (.success 4)) bound (by rw [first_step]; simp)
theorem attempted_bob_ready : attempted.cut.Ready 3 :=
  bob_ready.after_complete alice_ready (by decide)

abbrev bobFirst : graph.Config := bound.complete 3 bob_ready true (.success 4)
abbrev bobSecond : graph.Config := attempted.complete 3 attempted_bob_ready false .failure

theorem bob_first_step : bound.step 3 bob_ready true = PMF.pure bobFirst := by
  rw [bound.step_eq_map_of_eval 3 bob_ready true
    (PMF.pure (PublicationResult.success (4 : Int))) (by rfl)]
  exact PMF.pure_map _ _

theorem bob_second_step : attempted.step 3 attempted_bob_ready false = PMF.pure bobSecond := by
  rw [attempted.step_eq_map_of_eval 3 attempted_bob_ready false
    (PMF.pure (PublicationResult.failure : PublicationResult Int)) (by rfl)]
  exact PMF.pure_map _ _

abbrev bobFirst_alice_ready : bobFirst.cut.Ready 2 :=
  alice_ready.after_complete bob_ready (by decide)
abbrev bobFirst_terminal : graph.Config :=
  bobFirst.complete 2 bobFirst_alice_ready true (.success 6)

theorem bob_first_alice_step :
    bobFirst.step 2 bobFirst_alice_ready true = PMF.pure bobFirst_terminal := by
  rw [bobFirst.step_eq_map_of_eval 2 bobFirst_alice_ready true
    (PMF.pure (PublicationResult.success (6 : Int))) (by rfl)]
  exact PMF.pure_map _ _

theorem alice_step : bound.step 2 alice_ready true = PMF.pure attempted := by
  rw [bound.step_eq_map_of_eval 2 alice_ready true
    (PMF.pure (PublicationResult.success (6 : Int))) (by rfl)]
  exact PMF.pure_map _ _

theorem terminals_differ : bobFirst_terminal.store ≠ bobSecond.store := by
  intro same
  have stored := congrFun same (.inr 3)
  change some (PublicationResult.success (4 : Int)) = some PublicationResult.failure at stored
  cases stored

theorem alice_actor : graph.actor? 2 = some Player.alice := by rfl

theorem alice_before :
    compiled Player.alice 2 alice_actor
      (graph.playerObserve Player.alice bound) (by decide) = PMF.pure true := by rfl

theorem alice_after_bob :
    compiled Player.alice 2 alice_actor
      (graph.playerObserve Player.alice bobFirst) (by decide) = PMF.pure true := by rfl

/-- Prefer Bob's ready reveal, then use the ordinary canonical scheduler. -/
def bobFirstScheduler : graph.PublicScheduler := fun observation enabled nonempty =>
  if member : (3 : graph.EventId) ∈ enabled then PMF.pure ⟨3, member⟩
  else graph.canonicalScheduler observation enabled nonempty

private theorem bound_bobFirst_plan (notTerminal : ¬ bound.cut.Terminal) :
    graph.policyPlan compiled bobFirstScheduler bound notTerminal =
      PMF.pure ⟨⟨3, bob_ready⟩, true⟩ := by
  have readyMem : (3 : graph.EventId) ∈ bound.cut.enabled :=
    (EventOrder.Cut.mem_enabled _ _).2 bob_ready
  unfold policyPlan bobFirstScheduler
  dsimp only
  rw [dite_eq_left readyMem, PMF.pure_bind]
  change (compiled Player.bob 3 bob_actor (graph.playerObserve Player.bob bound)
    (by decide)).map _ = _
  rw [bob_before_alice, PMF.pure_map]

private theorem bobFirst_plan_eq_canonical (config : graph.Config)
    (notTerminal : ¬ config.cut.Terminal) (unavailable : (3 : graph.EventId) ∉ config.cut.enabled) :
    graph.policyPlan compiled bobFirstScheduler config notTerminal =
      graph.policyPlan compiled graph.canonicalScheduler config notTerminal := by
  unfold policyPlan bobFirstScheduler
  dsimp only
  rw [dite_eq_right unavailable]

/-- Serving Bob first executes the actual two raw policy activations. -/
theorem bob_first_policy_distribution :
    graph.runPlan (graph.policyPlan compiled bobFirstScheduler) 2 bound =
      PMF.pure bobFirst_terminal := by
  have notTerminal : ¬ bound.cut.Terminal := by decide
  rw [runPlan, dite_eq_right notTerminal, bound_bobFirst_plan, PMF.pure_bind,
    bob_first_step, PMF.pure_bind]
  have sameRun : graph.runPlan (graph.policyPlan compiled bobFirstScheduler) 1 bobFirst =
      graph.runPlan (graph.policyPlan compiled graph.canonicalScheduler) 1 bobFirst := by
    rw [runPlan, runPlan, dite_eq_right (by decide), dite_eq_right (by decide),
      bobFirst_plan_eq_canonical bobFirst _ (by
        intro enabled
        exact ((EventOrder.Cut.mem_enabled _ _).1 enabled).1 (by decide))]
    simp only [runPlan]
  rw [sameRun, graph.runPlan_canonical_actor compiled 0 bobFirst 2 bobFirst_alice_ready
    (by decide) Player.alice alice_actor (by decide), alice_after_bob, PMF.pure_bind,
    bob_first_alice_step, PMF.pure_bind]
  rfl

/-- Serving Alice first executes Bob's resulting withholding activation. -/
theorem alice_first_policy_distribution :
    graph.runPlan (graph.policyPlan compiled graph.canonicalScheduler) 2 bound =
      PMF.pure bobSecond := by
  rw [graph.runPlan_canonical_actor compiled 1 bound 2 alice_ready (by decide)
    Player.alice alice_actor (by decide), alice_before, PMF.pure_bind,
    alice_step, PMF.pure_bind]
  rw [graph.runPlan_canonical_actor compiled 0 attempted 3 attempted_bob_ready (by decide)
    Player.bob bob_actor (by decide), bob_after_alice, PMF.pure_bind,
    bob_second_step, PMF.pure_bind]
  rfl

theorem bobFirst_cut_terminal : bobFirst_terminal.cut.Terminal := by decide

theorem bobSecond_cut_terminal : bobSecond.cut.Terminal := by decide

private theorem canonical_binding_prefix :
    graph.runPlan (graph.policyPlan compiled graph.canonicalScheduler) 2 initial =
      PMF.pure bound := by
  rw [graph.runPlan_canonical_actor compiled 1 initial 0 first_ready (by decide)
    Player.alice (by rfl) (by decide)]
  change (PMF.pure (some (PublicationResult.success (6 : Int)))).bind _ = _
  rw [PMF.pure_bind, initial_step, PMF.pure_bind]
  rw [graph.runPlan_canonical_actor compiled 0 first 1 second_ready (by decide)
    Player.bob (by rfl) (by decide)]
  change (PMF.pure (some (PublicationResult.success (4 : Int)))).bind _ = _
  rw [PMF.pure_bind, first_step, PMF.pure_bind]
  rfl

private theorem bob_first_binding_prefix :
    graph.runPlan (graph.policyPlan compiled bobFirstScheduler) 2 initial =
      PMF.pure bound := by
  have initialPlan (notTerminal : ¬ initial.cut.Terminal) :
      graph.policyPlan compiled bobFirstScheduler initial notTerminal =
        PMF.pure ⟨⟨0, first_ready⟩, some (.success (6 : Int))⟩ := by
    rw [bobFirst_plan_eq_canonical initial notTerminal (by
      intro enabled
      have ready := (EventOrder.Cut.mem_enabled _ _).1 enabled
      exact (show (1 : graph.EventId) ∉ initial.cut.completed by decide)
        (ready.2 (graph.reads_available 3 (.inr 1) (by decide))))]
    have selected := canonical_selected_eq initial 0 first_ready (by decide)
    have scheduled : graph.canonicalScheduler (graph.publicObserve initial) initial.cut.enabled
        (enabled_nonempty_of_not_terminal initial notTerminal) =
          PMF.pure ⟨0, (EventOrder.Cut.mem_enabled _ _).2 first_ready⟩ := by
      apply congrArg PMF.pure
      exact Subtype.ext selected
    unfold policyPlan
    dsimp only
    rw [scheduled, PMF.pure_bind]
    change (PMF.pure (some (PublicationResult.success (6 : Int)))).map _ = _
    exact PMF.pure_map _ _
  have firstPlan (notTerminal : ¬ first.cut.Terminal) :
      graph.policyPlan compiled bobFirstScheduler first notTerminal =
        PMF.pure ⟨⟨1, second_ready⟩, some (.success (4 : Int))⟩ := by
    rw [bobFirst_plan_eq_canonical first notTerminal (by
      intro enabled
      have ready := (EventOrder.Cut.mem_enabled _ _).1 enabled
      exact (show (1 : graph.EventId) ∉ first.cut.completed by decide)
        (ready.2 (graph.reads_available 3 (.inr 1) (by decide))))]
    have selected := canonical_selected_eq first 1 second_ready (by decide)
    have scheduled : graph.canonicalScheduler (graph.publicObserve first) first.cut.enabled
        (enabled_nonempty_of_not_terminal first notTerminal) =
          PMF.pure ⟨1, (EventOrder.Cut.mem_enabled _ _).2 second_ready⟩ := by
      apply congrArg PMF.pure
      exact Subtype.ext selected
    unfold policyPlan
    dsimp only
    rw [scheduled, PMF.pure_bind]
    change (PMF.pure (some (PublicationResult.success (4 : Int)))).map _ = _
    exact PMF.pure_map _ _
  rw [runPlan, dite_eq_right (by decide), initialPlan, PMF.pure_bind,
    initial_step, PMF.pure_bind, runPlan, dite_eq_right (by decide), firstPlan,
    PMF.pure_bind, first_step, PMF.pure_bind]
  rfl

/-- The same compiled profile has different complete store laws from the same initial input. -/
theorem terminal_store_distributions_differ :
    (graph.runPolicies bobFirstScheduler compiled initial.inputs).map Config.store ≠
      (graph.runPolicies graph.canonicalScheduler compiled initial.inputs).map Config.store := by
  change (graph.runPlan (graph.policyPlan compiled bobFirstScheduler) (2 + 2) initial).map _ ≠
    (graph.runPlan (graph.policyPlan compiled graph.canonicalScheduler) (2 + 2) initial).map _
  rw [graph.runPlan_add, graph.runPlan_add, bob_first_binding_prefix,
    canonical_binding_prefix, PMF.pure_bind, PMF.pure_bind]
  rw [bob_first_policy_distribution, alice_first_policy_distribution, PMF.pure_map, PMF.pure_map]
  intro same
  have values := congrArg (fun law : PMF (EventGraph.Store graph.layout) =>
    law bobFirst_terminal.store) same
  have different := terminals_differ
  simp [PMF.pure_apply, different] at values

end Vegas.Examples.ConcurrentRevealOrderDistribution
