module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Event.FirstTurnDeadline
public import Vegas.Ledger.Event.TerminalRuns
public import Vegas.Ledger.Concurrent.BindingTableSampling
public import Vegas.EventGraph.Canonical.Blocks
public import Vegas.Ledger.Outcome.Publication

@[expose] public section

/-! # Runs of commitments on the ledger

The ledger may take the commitments of a run in any order. If all of them are fixed before the run
starts, then the clients send them in time, nobody is disqualified, and the ledger ends with exactly
those commitments. Since the commitments can also be drawn before the run starts, the ledger ends a
run of commitments with the same distribution as the graph.

The first two theorems allow some players not to follow the rules. They then speak about the runs
in which the ledger already has the commitments of these players, or in which these players stay
active.
-/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction Ledger EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {deadlines : EventDeadlines graph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication deadlines leaks

variable {horizon turns start finish : Nat}
  {builder : (reactiveApplication deadlines leaks).Builder} {delay bound : graph.EventId → Nat}
  (relaxed : graph.RevealRelaxedOrdered)
  (timely : TimelyBuilder deadlines leaks (inputs.map State.initial) horizon builder delay bound)
  (meets : MeetsDeadlines deadlines delay bound) (commits : CommitRun graph start finish)

section Fixed

variable {honest : Player → Prop} {players : Player → (reactiveApplication deadlines leaks).Policy}
  {reference : graph.BehavioralProfile} {table : graph.Config}
  {anchor current final : (reactiveApplication deadlines leaks).Execution}
  (follows : ∀ owner, honest owner →
    players owner = turnPolicy deadlines leaks bound turns firstTurnTiming reference owner)
  (began : HonestPrefix inputs horizon builder bound honest start anchor)
  (fixed : CommitsFrom reference honest start finish table)

include relaxed timely meets commits follows began fixed

/-- A client with fixed commitments is never late with one of them. -/
private theorem fixed_commitment_withinDeadline
    (advanced : (app).Leads builder players horizon anchor current) {event : graph.EventId}
    (lower : start ≤ event.val) (upper : event.val < finish) {owner : Player}
    (owned : graph.actor? event = some owner) (member : honest owner)
    (ready : current.application.config.cut.Ready event) :
    current.application.WithinDeadline deadlines event := by
  obtain ⟨within, count, reached⟩ := advanced
  have length := (app).runRounds_environmentRecall_length builder players count anchor current
    reached
  obtain ⟨trace⟩ := began.trace
  have submissions := began.submissions owner member
  obtain ⟨actor, payload, binding⟩ := commits.bindings event lower upper
  obtain rfl : actor = owner := Option.some.inj
    ((EventCode.actor_eq_of_binding (graph.nodes event) binding).symm.trans owned)
  obtain ⟨result, constant, _⟩ := fixed event lower upper actor payload binding member
  refine firstTurn_withinDeadline_runRounds
    (remaining := horizon - current.environmentRecall.length) timely meets players actor reference
    event (relaxed.actorSerial event) (follows actor member) anchor current
    (by rwa [show horizon - current.environmentRecall.length + count =
      horizon - anchor.environmentRecall.length by omega]) submissions.atTurn began.answered
    submissions.packets submissions.once owned ?_ ?_ reached ready
  · rintro ⟨entry, remembered, turn⟩
    exact (began.untouched event lower actor entry remembered
      (entry.beforeView.application.publicView.ownTurn?_spec actor event turn).1).elim
  intro config _ _ active action supported
  have law : reference actor event owned (graph.playerObserve actor config) active = PMF.pure _ :=
    constant (graph.playerObserve actor config) active
  rw [actionDistribution_of_actor reference config owned, dite_eq_right active, law,
    PMF.mem_support_pure_iff] at supported
  subst action
  have code : cast (congrArg (EventCode graph.layout) binding)
      (graph.nodes event) = .bind actor payload :=
    EventCode.cast_eq_bind _ binding
  have node := nodeView_eq_bind binding code
  simp only [EffectiveAction, SilentAction, node, cast_cast, cast_eq, reduceCtorEq,
    not_false_eq_true, and_self]

/-- **Fixed commitments keep the ledger clear.** Every other player either has its commitments of
the run on the ledger already, or is still active at the end. Then nobody is disqualified, and the
run reaches its stop. -/
theorem fixed_commitments_clear (stop : (app).Execution → Prop) [DecidablePred stop]
    (stops : ∀ next : (app).Execution, BlockDone finish next.application.config → stop next)
    (advanced : (app).Leads builder players horizon anchor current)
    (clear : current.application.config.disqualified = ∅)
    (inside : current.application.config.cut.Within start finish)
    (reached : final ∈ ((app).runUntilHorizon builder players stop horizon current).support)
    (others : ∀ event : graph.EventId, start ≤ event.val → event.val < finish → ∀ owner,
      graph.actor? event = some owner → ¬ honest owner →
        event ∈ current.application.config.cut.completed ∨
          owner ∉ final.application.config.disqualified) :
    final.application.config.disqualified = ∅ ∧
      final.application.config.cut.Within start finish ∧ stop final ∧
      (app).Leads builder players horizon anchor final := by
  have shaped := commits.shaped relaxed
  have kept := ReactiveApplication.runUntilHorizon_induction (fun next =>
      (app).Leads builder players horizon anchor next ∧
        Relation.ReflTransGen Config.Step current.application.config next.application.config ∧
        ((∃ (event : graph.EventId) (owner : Player), start ≤ event.val ∧ event.val < finish ∧
            graph.actor? event = some owner ∧ ¬ honest owner ∧
            event ∉ current.application.config.cut.completed ∧
            owner ∈ next.application.config.disqualified) ∨
          (next.application.config.disqualified = ∅ ∧
            next.application.config.cut.Within start finish)))
    (fun next valid within running later moved => by
      obtain ⟨leads, path, safe⟩ := valid
      have step := reactive_round_graph_steps deadlines leaks builder players next later moved
      refine ⟨leads.round within moved, path.trans step, ?_⟩
      rcases safe with ⟨event, owner, lower, upper, owned, foreign, missing, failed⟩ |
        ⟨clearNext, withinNext⟩
      · exact .inl ⟨event, owner, lower, upper, owned, foreign, missing,
          Config.Step.path_disqualified_mono step failed⟩
      have block := shaped _ withinNext fun done => running (stops next done)
      rcases reactive_round_bindings_clear_or_disqualified deadlines leaks builder players next
        later honest clearNext (fun event ready => commits.bindings event (block event ready).1
          (block event ready).2)
        (fun event owner ready owned member => fixed_commitment_withinDeadline relaxed timely meets
          commits follows began fixed leads (block event ready).1 (block event ready).2 owned member
          ready) moved with
        ⟨event, owner, ready, owned, foreign, failed⟩ | ⟨clearLater, same | ⟨event, ready, action,
          selected⟩⟩
      · exact .inl ⟨event, owner, (block event ready).1, (block event ready).2, owned, foreign,
          fun done => ready.1 (Config.Step.path_completed_mono path done), failed⟩
      · exact .inr ⟨clearLater, same ▸ withinNext⟩
      · refine .inr ⟨clearLater, ?_⟩
        rw [next.application.config.step_cut event ready action later.application.config selected]
        exact withinNext.complete event ready (block event ready).2)
    ⟨advanced, .refl, .inr ⟨clear, inside⟩⟩ reached
  obtain ⟨leads, _, safe⟩ := kept
  obtain ⟨clearFinal, withinFinal⟩ := safe.resolve_left fun
    ⟨event, owner, lower, upper, owned, foreign, missing, failed⟩ =>
      (others event lower upper owner owned foreign).elim missing fun active => active failed
  have history := began.toHonestHistory.leads relaxed.actorSerial follows advanced
  exact ⟨clearFinal, withinFinal, runUntilHorizon_stop timely players stop
    (fun next terminal => stops next fun event _ => by
      rw [show next.application.config.cut.completed = Finset.univ from terminal]
      exact Finset.mem_univ event) current history.trace history.bounded final reached, leads⟩

/-- **The ledger ends with the fixed commitments.** The table is a point of the graph after the run,
and the ledger already has what the table says for the other players. -/
theorem fixed_commitments_runKey
    (path : Relation.ReflTransGen Config.Step anchor.application.config table)
    (complete : table.cut.IsPrefix finish)
    (advanced : (app).Leads builder players horizon anchor current)
    (clear : current.application.config.disqualified = ∅)
    (inside : current.application.config.cut.Within start finish)
    (others : ∀ event : graph.EventId, start ≤ event.val → event.val < finish → ∀ owner,
      graph.actor? event = some owner → ¬ honest owner →
        completionOf current.application.config event = completionOf table event)
    (reached : final ∈ ((app).runUntilHorizon builder players
      (fun next => BlockDone finish next.application.config) horizon current).support) :
    final.application.config.cut.IsPrefix finish ∧
      runKey final.application.config = runKey table := by
  have recorded (event : graph.EventId) (upper : event.val < finish) :
      (completionOf table event).isSome :=
    (completionOf_isSome_iff table event).mpr ((complete.2 event).mpr upper)
  obtain ⟨clearFinal, withinFinal, done, _, count, rounds⟩ := fixed_commitments_clear relaxed timely
    meets commits follows began fixed _ (fun _ done => done) advanced clear inside reached
    fun event lower upper owner owned foreign => .inl
      ((completionOf_isSome_iff _ event).mp (by
        rw [others event lower upper owner owned foreign]
        exact recorded event upper))
  have ordered : final.application.config.cut.IsPrefix finish :=
    withinFinal.isPrefix commits.bounded done
  have onLedger := reactive_runRounds_graph_steps deadlines leaks builder players count anchor final
    rounds
  have tail := (app).runUntilHorizon_induction (holds := fun next =>
      Relation.ReflTransGen Config.Step current.application.config next.application.config)
    (fun next before _ _ later moved => before.trans
      (reactive_round_graph_steps deadlines leaks builder players next later moved)) .refl reached
  have records : completionOf final.application.config = completionOf table := by
    funext event
    by_cases early : event.val < start
    · obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp
        ((completionOf_isSome_iff anchor.application.config event).mpr
          ((began.ordered.2 event).mpr early))
      rw [Config.Step.path_completionOf_of_some onLedger event record found,
        Config.Step.path_completionOf_of_some path event record found]
    by_cases upper : event.val < finish
    · have lower : start ≤ event.val := Nat.le_of_not_gt early
      obtain ⟨owner, payload, binding⟩ := commits.bindings event lower upper
      by_cases member : honest owner
      · obtain ⟨result, constant, committed⟩ := fixed event lower upper owner payload binding member
        have onFinal := (fixed_commitment_recorded constant (follows owner member)
          began.toHonestHistory member (began.untouched event lower)
          (fun done => early ((began.ordered.2 event).mp done)) rounds
          ((ordered.2 event).mpr upper)).resolve_left
            (by rw [clearFinal]; exact Finset.notMem_empty owner)
        exact onFinal.record.trans committed.record.symm
      · have same := others event lower upper owner
          (EventCode.actor_eq_of_binding (graph.nodes event) binding) member
        obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp (recorded event upper)
        exact (Config.Step.path_completionOf_of_some tail event record (same.trans found)).trans
          found.symm
    · rw [(completionOf_eq_none_iff final.application.config event).mpr
          fun done => upper ((ordered.2 event).mp done),
        (completionOf_eq_none_iff table event).mpr fun done => upper ((complete.2 event).mp done)]
  obtain ⟨_, reachable⟩ := began.reachable
  have stores := store_eq_of_binding_paths anchor.application.config final.application.config
    table start finish reachable began.ordered onLedger path ordered complete commits.bindings
    records
  have cuts : final.application.config.cut = table.cut := by
    apply EventOrder.Cut.ext
    ext event
    exact (ordered.2 event).trans (complete.2 event).symm
  refine ⟨ordered, ?_⟩
  change (final.application.config.cut, final.application.config.store,
    completionOf final.application.config) = (table.cut, table.store, completionOf table)
  rw [cuts, stores, records]

end Fixed

section Honest

variable (profile : graph.BehavioralProfile) (submits : graph.SubmitsBindings profile)
  {origin : (reactiveApplication deadlines leaks).Execution}
  (began : HonestPrefix inputs horizon builder bound (fun _ => True) start origin)
  (clear : origin.application.config.disqualified = ∅)

include relaxed timely meets commits submits began clear

/-- **A run of commitments on the ledger and in the graph.** If everybody follows the rules, then
the ledger ends the run with the same distribution of the cut, the store and the records as the
graph. -/
theorem ledger_commitRun_runKey_distribution :
    ((app).runUntilHorizon builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming (graph.prefixProfile profile))
      (fun current => BlockDone finish current.application.config) horizon origin).map
        (fun final => runKey final.application.config) =
      (graph.runPlan (graph.policyPlan (graph.prefixProfile profile) graph.canonicalScheduler)
        (finish - start) origin.application.config).map runKey := by
  have within : start + (finish - start) = finish := Nat.add_sub_of_le commits.nonempty.le
  have drawn := ledger_binding_subfamily_mixture (turns := turns) relaxed profile submits commits
    (fun current => BlockDone finish current.application.config) (fun _ => True)
    (fun _ => (app).silentPolicy) began clear
  simp only [ite_true] at drawn
  refine (congrArg _ drawn).trans ?_
  rw [PMF.map_bind, ← PMF.bind_pure_comp]
  refine bind_congr_on_support _ fun ghost sampled => ?_
  obtain ⟨complete, path, _, committed⟩ := runPlan_submitted_binding_frame _ submits.prefix
    (finish - start) start origin.application.config began.ordered clear
    (within.trans_le commits.bounded)
    (fun event lower upper => commits.bindings event lower (upper.trans_eq within)) ghost sampled
  rw [within] at complete
  refine (map_congr_on_support _ fun final reached => ?_).trans (pmf_map_fun_const _ (runKey ghost))
  exact (fixed_commitments_runKey relaxed timely meets commits (fun _ _ => rfl) began
    (freezeBindingsBefore_commitsFrom profile (fun _ => True)
      (fun event lower upper => committed event lower (upper.trans_eq within.symm))).prefix path
    complete (.refl began.bounded) clear (began.ordered.within commits.nonempty.le)
    (fun _ _ _ _ _ foreign => (foreign trivial).elim) reached).2

/-- A run of commitments on the ledger preserves the distribution of the outcome of the graph. -/
theorem ledger_commitRun_outcomeDistribution
    (independent : ReadyIndependent (graph.prefixProfile profile))
    {Outcome : Type} (read : graph.Config → Outcome)
    (keyed : ∀ left right : graph.Config, runKey left = runKey right → read left = read right) :
    ((app).runUntilHorizon builder
      (turnPolicy deadlines leaks bound turns firstTurnTiming (graph.prefixProfile profile))
      (fun current => BlockDone finish current.application.config) horizon origin).bind
        (fun final => outcomeDistribution (graph.prefixProfile profile) read
          final.application.config) =
      outcomeDistribution (graph.prefixProfile profile) read origin.application.config := by
  have law := ledger_commitRun_runKey_distribution (turns := turns) relaxed timely meets commits
    profile submits began clear
  rw [← runPlan_bind_outcomeDistribution (graph.prefixProfile profile) read (finish - start)]
  refine (PMF.bind_map _ (fun final : (app).Execution => final.application.config)
    (outcomeDistribution (graph.prefixProfile profile) read)).symm.trans ?_
  refine bind_eq_of_map_key_eq runKey Set.univ _ _ (Set.subset_univ _) (Set.subset_univ _)
    ((PMF.map_comp _ _ _).trans law) _ fun left _ right _ same =>
      outcomeDistribution_eq_of_canonicalDistribution_eq read keyed
        (independent.canonicalDistribution_congr left.remaining left right rfl same)

end Honest

end Vegas
