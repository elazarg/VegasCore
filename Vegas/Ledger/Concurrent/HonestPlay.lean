module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Canonical.RevealRuns
public import Vegas.Ledger.Concurrent.BindingRun
public import Vegas.Ledger.Event.PublicationTimeliness
public import Vegas.Ledger.Event.Untouched
public import Vegas.Ledger.Outcome.Accepted
public import Vegas.Ledger.ProgramOrder.SoleEvent

@[expose] public section

/-! # Everybody follows the rules

If all clients follow the rules and open every commitment that will be accepted, and nobody can be
disqualified in the graph, then the ledger has the same distribution of outcomes as the graph. The
proof goes through the program in phases. A phase is a run of commitments, a run of reveals or a
random draw.
-/

noncomputable section

namespace Vegas

open Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

/-- Clients that open only the commitments that will be accepted have the outcomes of clients that
open all of them. -/
private theorem outcomeDistribution_effectiveOpening {profile : graph.BehavioralProfile}
    (opens : graph.OpensPublications profile) {Outcome : Type} (read : graph.Config → Outcome)
    (invariant : ∀ config, read config.erase = read config) (config : graph.Config) :
    outcomeDistribution (effectiveOpening profile) read config =
      outcomeDistribution profile read config :=
  (erasureTwins_effectiveOpening_honest profile opens).runPlan_map_of_erase_invariant
    graph.canonicalScheduler read invariant _ config

private theorem continuation_pure_of_bind {α β : Type*} {law : PMF α} {next : α → PMF β}
    {point : β} (same : law.bind next = PMF.pure point) {value : α}
    (selected : value ∈ law.support) : next value = PMF.pure point := by
  apply pmf_eq_pure_of_support_subset_singleton
  intro result member
  have supported : result ∈ (law.bind next).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr ⟨value, selected, member⟩
  rwa [same, PMF.mem_support_pure_iff] at supported

variable {horizon turns : Nat} {builder : (reactiveApplication deadlines leaks).Builder}
  {delay bound : graph.EventId → Nat} (relaxed : graph.RevealRelaxedOrdered)
  (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder delay bound)
  (meets : MeetsDeadlines deadlines delay bound)

include relaxed timely meets

/-- A run of reveals keeps the distribution of outcomes at every single end of the run. -/
private theorem revealRun_outcomeDistribution {profile : graph.BehavioralProfile}
    (independent : ReadyIndependent profile) (opens : graph.OpensPublications profile)
    {Outcome : Type} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    {start finish : Nat} (reveals : RevealRun graph start finish) {origin final : (app).Execution}
    (inside : origin.application.config.cut.Within start finish)
    (supported : origin ∈ ((app).roundsFrom (inputs.map State.initial) builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming (effectiveOpening profile))
      origin.environmentRecall.length).support)
    (reached : final ∈ ((app).runUntilHorizon builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming (effectiveOpening profile))
      (fun current => BlockDone finish current.application.config) horizon origin).support) :
    outcomeDistribution profile read final.application.config =
      outcomeDistribution profile read origin.application.config := by
  have shaped := reveals.shaped relaxed
  refine (ReactiveApplication.runUntilHorizon_induction (fun current : (app).Execution =>
    current ∈ ((app).roundsFrom (inputs.map State.initial) builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming (effectiveOpening profile))
      current.environmentRecall.length).support ∧
    (¬ BlockDone finish current.application.config →
      current.application.config.cut.Within start finish) ∧
    outcomeDistribution profile read current.application.config =
      outcomeDistribution profile read origin.application.config) ?_
    ⟨supported, fun _ => inside, rfl⟩ reached).2.2
  intro current ⟨currentSupport, currentInside, currentLaw⟩ within running next moved
  have publication (event : graph.EventId) (ready : current.application.config.cut.Ready event) :
      (graph.outputLayout event).IsPublication :=
    have interval := shaped _ (currentInside running) running event ready
    reveals.publications event interval.1 interval.2
  refine ⟨?_, fun unfinished => (currentInside running).path shaped
    (reactive_round_graph_steps deadlines leaks builder _ current next moved) unfinished,
    ((reactive_round_outcome_iff independent opens read keyed invariant deadlines leaks _ current
      publication).mpr ?_ builder next moved).trans currentLaw⟩
  · rw [(app).round_environmentRecall_length builder _ current next moved, (app).roundsFrom_succ]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨current, currentSupport, moved⟩
  · intro event owner due actor _ accepted
    exact (due.not_within (effectivePublication_withinDeadline timely meets _ owner
      (effectiveOpening profile) (effectiveOpening_opensAccepted profile) rfl _ within.le current
      currentSupport event (relaxed.actorSerial event) actor due.ready
      (publication event due.ready) accepted)).elim

variable (profile : graph.BehavioralProfile) (submits : graph.SubmitsBindings profile)
  (opens : graph.OpensPublications profile)

include submits opens

/-- From every point of the program there is a next phase, and it keeps the distribution of
outcomes. -/
private theorem honest_phase_outcomeDistribution {rank : Nat} {origin : (app).Execution}
    (boundary : PrefixBoundary (inputs.map State.initial) builder (turnPolicy deadlines leaks bound
      turns firstTurnTiming (effectiveOpening (graph.prefixProfile profile))) rank origin)
    (budget : origin.environmentRecall.length ≤ horizon)
    (pending : rank < graph.order.eventCount)
    (clear : origin.application.config.disqualified = ∅) :
    ∃ finish, rank < finish ∧ finish ≤ graph.order.eventCount ∧
      BlockShaped (graph := graph) rank finish ∧
      ∀ {Outcome : Type} (read : graph.Config → Outcome),
        (∀ left right, runKey left = runKey right → read left = read right) →
        (∀ config, read config.erase = read config) →
        ((app).runUntilHorizon builder (turnPolicy deadlines leaks bound turns firstTurnTiming
            (effectiveOpening (graph.prefixProfile profile)))
          (fun current => BlockDone finish current.application.config) horizon origin).bind
            (fun final => outcomeDistribution (graph.prefixProfile profile) read
              final.application.config) =
          outcomeDistribution (graph.prefixProfile profile) read origin.application.config := by
  have ordinary : ReadyIndependent (graph.prefixProfile profile) :=
    relaxed.readyIndependent_prefixProfile profile opens.oblivious
  have independent := ordinary.effectiveOpening
  let event : graph.EventId := ⟨rank, pending⟩
  by_cases publication : (graph.outputLayout event).IsPublication
  · obtain ⟨finish, reveals⟩ := exists_revealRun publication
    refine ⟨finish, reveals.nonempty, reveals.bounded, reveals.shaped relaxed,
      fun read keyed invariant => ?_⟩
    exact (bind_congr_on_support _ fun final reached => revealRun_outcomeDistribution relaxed timely
      meets ordinary opens.prefix read keyed invariant reveals
      (boundary.ordered.within reveals.nonempty.le) boundary.supported reached).trans
        (PMF.bind_const _ _)
  by_cases isPublic : (graph.outputLayout event).IsPublic
  · have solitary := relaxed.solitary isPublic publication
    refine ⟨rank + 1, Nat.lt_succ_self _, pending, solitary.shaped, fun read keyed invariant => ?_⟩
    simp only [← outcomeDistribution_effectiveOpening opens.prefix read invariant]
    refine (congrArg (fun law => PMF.bind law _) ?_).trans
      (soleSegment_outcomeDistribution (turns := turns) builder delay bound timely meets _
        independent read keyed _ event (fun _ _ => rfl) solitary
        (relaxed.leading isPublic publication) publication origin (boundary.ordered.ready pending)
        boundary.supported (boundary.untouched event le_rfl) budget)
    refine (app).runUntil_stop_congr builder _ _ _
      (fun current => BlockDone rank current.application.config)
      (fun current earlier => ⟨fun done => done event (Nat.lt_succ_self _),
        fun done query below => (Nat.lt_succ_iff_lt_or_eq.mp below).elim (earlier query)
          fun same => (Fin.ext same : query = event) ▸ done⟩)
      (fun current earlier _ next reached => earlier.path (reactive_round_graph_steps deadlines
        leaks builder _ current next reached)) _ _
      fun query earlier => (boundary.ordered.2 query).mpr earlier
  · obtain ⟨finish, commits⟩ := exists_commitRun isPublic
    have began : HonestPrefix inputs horizon builder bound (fun _ => True) rank origin :=
      boundary.honest relaxed.actorSerial (fun _ _ => rfl) budget
    refine ⟨finish, commits.nonempty, commits.bounded, commits.shaped relaxed,
      fun read keyed invariant => ?_⟩
    simp only [← outcomeDistribution_effectiveOpening opens.prefix read invariant,
      ← prefixProfile_effectiveOpening]
    exact ledger_commitRun_outcomeDistribution relaxed timely meets commits
      (effectiveOpening profile) submits.effectiveOpening began clear
      (by rw [prefixProfile_effectiveOpening]; exact independent) read keyed

/-- **From every point of the program**, the ledger has the distribution of outcomes of the graph,
if the graph disqualifies nobody. -/
private theorem honest_runToHorizon_outcomeDistribution {Outcome : Type}
    (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config) {rank : Nat}
    {origin : (app).Execution}
    (boundary : PrefixBoundary (inputs.map State.initial) builder (turnPolicy deadlines leaks bound
      turns firstTurnTiming (effectiveOpening (graph.prefixProfile profile))) rank origin)
    (budget : origin.environmentRecall.length ≤ horizon)
    (safe : outcomeDistribution (graph.prefixProfile profile) Config.disqualified
      origin.application.config = PMF.pure ∅) :
    ((app).runToHorizon builder (turnPolicy deadlines leaks bound turns firstTurnTiming
      (effectiveOpening (graph.prefixProfile profile))) horizon origin).map
        (fun final => read final.application.config) =
      outcomeDistribution (graph.prefixProfile profile) read origin.application.config := by
  classical
  induction left : graph.order.eventCount - rank using Nat.strong_induction_on
    generalizing rank origin with
  | ind left ih =>
    by_cases pending : rank < graph.order.eventCount
    · have clear := disqualified_eq_empty_of_outcomeDistribution _ _ safe
      obtain ⟨finish, later, bounded, shaped, phase⟩ := honest_phase_outcomeDistribution
        (turns := turns) relaxed timely meets profile submits opens boundary budget pending clear
      rw [(app).runToHorizon_eq_runUntilHorizon_bind builder _
        fun current => BlockDone finish current.application.config, PMF.map_bind,
        ← phase read keyed invariant]
      refine bind_congr_on_support _ fun final reached => ?_
      have safeFinal := continuation_pure_of_bind ((phase Config.disqualified
        (fun _ _ => disqualified_eq_of_runKey_eq)
        Config.erase_disqualified).trans safe) reached
      have start := boundary.ordered.within later.le
      have ends : ∀ current : (app).Execution, BlockDone finish current.application.config →
        BlockDone finish current.application.config := fun _ done => done
      have history := (app).raw_trace_roundsFrom (inputs.map State.initial) horizon builder _ _
        budget origin boundary.supported
      have done := runUntilHorizon_stop timely _ _
        (fun current terminal query _ => by
          rw [show current.application.config.cut.completed = Finset.univ from terminal]
          exact Finset.mem_univ query) origin history budget final reached
      obtain ⟨supported, within⟩ := (app).roundsFrom_runUntilHorizon _ _ boundary.supported budget
        reached
      exact ih _ (by omega) ⟨supported,
        (blockRun_within_of_clear deadlines leaks builder _ _ shaped ends _ origin final start
          reached (disqualified_eq_empty_of_outcomeDistribution _ _ safeFinal)).isPrefix bounded
          done,
        blockRun_untouched shaped builder _ _ ends _ origin final start
          (fun event beyond => boundary.untouched event (later.le.trans beyond)) reached⟩
        within safeFinal rfl
    · have finished : origin.application.config.remaining = 0 := by
        have := boundary.ordered.1
        simp only [Config.remaining, boundary.ordered.card]
        omega
      have terminal := origin.application.config.terminal_iff_remaining_zero.mpr finished
      refine (map_congr_on_support _ fun final reached => congrArg read
        (runRounds_config_eq_of_terminal builder _ _ origin final terminal reached)).trans ?_
      simp only [pmf_map_fun_const, outcomeDistribution, finished, EventGraph.runPlan, PMF.pure_map]

/-- **Honest play.** If everybody follows the rules and the graph disqualifies nobody, then the
ledger has the distribution of outcomes of the graph. -/
theorem honest_roundsFrom_outcomeDistribution {Outcome : Type} (read : graph.Config → Outcome)
    (keyed : ∀ left right, runKey left = runKey right → read left = read right)
    (invariant : ∀ config, read config.erase = read config)
    (safe : (inputs.map State.initial).bind (fun state => outcomeDistribution
      (graph.prefixProfile profile) Config.disqualified state.config) = PMF.pure ∅) :
    ((app).roundsFrom (inputs.map State.initial) builder (turnPolicy deadlines leaks bound turns
      firstTurnTiming (effectiveOpening (graph.prefixProfile profile))) horizon).map
        (fun final => read final.application.config) =
      (inputs.map State.initial).bind fun state =>
        outcomeDistribution (graph.prefixProfile profile) read state.config := by
  unfold ReactiveApplication.roundsFrom
  rw [PMF.map_bind]
  refine bind_congr_on_support _ fun state selected => ?_
  exact honest_runToHorizon_outcomeDistribution (turns := turns) relaxed timely meets profile
    submits opens read keyed invariant (PrefixBoundary.initial _ builder _ state selected (by
      obtain ⟨seed, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp selected
      exact EventOrder.Cut.empty_isPrefix _)) (Nat.zero_le _)
    (continuation_pure_of_bind safe selected)

end Vegas
