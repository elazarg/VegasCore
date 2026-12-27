module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.ConditionalObservation
public import Vegas.EventGraph.PolicyCongruence
public import Vegas.EventGraph.StoredBindingProfile
public import Vegas.Pending.BindingTableSampling
public import Vegas.Game.PrefixDeviation.CommitmentStep

@[expose] public section

/-! # The comparison at a run of commitments

At the start of the run, the other clients can just as well draw all their commitments at once.
At its end, every commitment is on the ledger, with the same results as in the program. In
between, the comparison goes through the commitments one at a time.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

private theorem completionOf_of_bindingObservers_eq {graph : EventGraph Player L}
    {focal owner : Player} (other : owner ≠ focal) {left right : graph.Config}
    (same : bindingObservers focal left = bindingObservers focal right) (event : graph.EventId)
    (owned : graph.actor? event = some owner) {action : graph.Action event}
    {value : (graph.outputLayout event).Value}
    (found : completionOf left event = some (EventGraph.completion graph event (some action)
      value)) :
    completionOf right event = some (EventGraph.completion graph event (some action) value) := by
  have member := ((completionOf_eq_some_iff left event _).mp found).1
  have own := (mem_ownCompletions owner left.history _).mpr ⟨member, owned, rfl⟩
  have history := congrArg EventPlayerObservation.ownActions
    (congrFun (congrArg Prod.snd same) ⟨owner, other⟩)
  change graph.ownCompletions owner left.history = graph.ownCompletions owner right.history
    at history
  rw [history] at own
  exact (completionOf_eq_some_iff right event _).mpr
    ⟨((mem_ownCompletions owner right.history _).mp own).1, rfl⟩

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem optional_binding_value_cast {field : EventField Player L} {owner : Player}
    {payload : L.Ty} (binding : field = .binding owner payload) (stored : Option field.Value)
    (value : PublicationResult (L.Val payload))
    (filled : stored = some (cast (congrArg EventField.Value binding.symm) value)) :
    cast (congrArg (fun kind => Option kind.Value) binding) stored = some value := by
  cases binding
  exact filled

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  {D : ClientDeviation setup Parameter} {Γ : SourceCtx Player L} {names : Finset VarId}
  {rest : SourceProgram Player L Γ names} {rank start finish : Nat}

section Finish

/-- Once the commitments are complete, the ledger has the results of the program. -/
private theorem CommittingRun.At.after_commitments
    {last : ProgramPoint setup D.profile rest finish} {run : D.CommittingRun Γ}
    (at_ : run.At last start finish) (commits : CommitRun D.graph start finish)
    (tabled : D.others run.table = D.others run.ghost) {final : D.app.Execution}
    (reached : final ∈ (run.runUntil fun current =>
      BlockDone finish current.application.config).support) :
    (run.after run.hidden final).At last := by
  have shaped := commits.shaped D.relaxed
  obtain ⟨native, path, key⟩ := at_.replay
  have records := congrFun (congrArg (fun key => key.2.2) key)
  have ordered : native.cut.IsPrefix finish := by
    rw [show native.cut = _ from congrArg Prod.fst key]
    exact at_.position.reads.checkpoint.ordered
  obtain ⟨used, enough, counted⟩ := at_.advanced
  have remaining : D.horizon - run.execution.environmentRecall.length =
      D.horizon - run.anchor.environmentRecall.length - used := by
    have := D.app.runRounds_environmentRecall_length D.scheduler (D.players run.members) used
      run.anchor run.execution counted
    omega
  obtain ⟨trace⟩ := at_.anchored.history.trace
  obtain ⟨_, originReach⟩ := at_.anchored.reachable
  have mine {owner : Player} (own : ¬ owner ≠ D.focal) {node : D.graph.EventId}
      (actor : D.graph.actor? node = some owner) : D.graph.actor? node = some D.focal :=
    actor.trans (congrArg some (not_not.mp own))
  obtain ⟨_, finalOrdered, finalKey, _⟩ := fixedBinding_block_key D.scheduler D.bound
    D.relaxed.actorSerial D.contract D.timely
    (effectiveOpening (D.graph.prefixProfile run.members)) (fun owner => owner ≠ D.focal)
    (D.players run.members) (fun _ other => D.players_of_ne run.members other) run.anchor trace
    (fun _ other => (at_.anchored.history.honest _ other).1)
    (roundsFrom_activationsAnswered _ run.anchor at_.anchored.supported)
    (fun _ other => (at_.anchored.calls other).1) (fun _ other => (at_.anchored.calls other).2)
    start finish shaped at_.began.ordered commits.bindings native originReach path ordered
    (fun node first last owner actor other =>
      let ⟨payload, binding, result, constant, record⟩ :=
        at_.constant commits node first last owner actor other
      ⟨payload, binding, result, constant,
        (records node).trans (completionOf_of_bindingObservers_eq other tabled node actor record)⟩)
    (fun _ _ node first _ _ => at_.began.untouched node first) run.execution (by omega) counted
    at_.clear at_.inside
    (fun node _ last owner actor own => by
      apply (completionOf_isSome_iff _ node).mp
      rw [at_.own node last (mine own actor)]
      exact (completionOf_isSome_iff _ node).mpr
        ((at_.position.reads.checkpoint.ordered.2 node).mpr last))
    (fun node _ last owner actor own =>
      (at_.own node last (mine own actor)).trans (records node).symm)
    final (by rw [← remaining]; exact reached)
  have later := at_.reached.runUntil reached
  exact {
    position := at_.position
    submits := at_.submits
    future := fun owner node actor observation active late =>
      at_.future owner node actor observation active late
    boundary := ⟨later.supported, finalOrdered, blockRun_untouched shaped D.scheduler
      (D.players run.members) _ (fun _ done => done) _ run.execution final at_.inside
      at_.untouched reached⟩
    within := later.within
    key := finalKey.trans key }

/-- **The end of the run of commitments.** -/
private theorem BoundedAt.within_commitments {last : ProgramPoint setup D.profile rest finish}
    (commits : CommitRun D.graph start finish) (continuation : D.BoundedAt last) :
    D.BoundedWithin last start finish := by
  classical
  intro prior at_ ⟨noise, factor⟩
  have drawn (config : setup.informationGraph.Config) :
      D.drawTable (finish - finish) config = PMF.pure config := by
    rw [Nat.sub_self]
    rfl
  simp only [drawn, PMF.pure_bind] at factor
  have tabled (run) (supported : run ∈ prior.support) :
      D.others run.table = D.others run.ghost := by
    have present := (PMF.mem_support_map_iff (fun run : D.CommittingRun Γ =>
      (run.hidden, D.others run.table, D.traffic run.execution)) prior _).mpr
        ⟨run, supported, rfl⟩
    rw [factor] at present
    obtain ⟨hidden, _, present⟩ := (PMF.mem_support_bind_iff _ _ _).mp present
    obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp present
    have same' := Prod.ext_iff.mp same
    exact (congrArg Prod.fst same'.2).symm.trans
      (congrArg (fun hidden => D.others hidden.2) same'.1)
  have marginal := congrArg (PMF.map fun seen => (seen.1, seen.2.2)) factor
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at marginal
  let phase := fun run : D.CommittingRun Γ =>
    run.runUntil fun current => BlockDone finish current.application.config
  obtain ⟨nextNoise, joint⟩ := exists_updated_observation_kernel_of_readout prior
    (fun run => run.hidden) (fun run => D.traffic run.execution)
    (fun hidden => hidden.1.view D.focal) noise marginal (fun _ => PMF.pure ())
    (fun hidden _ => hidden) (fun hidden => hidden.1.view D.focal)
    (fun run _ => (phase run).map D.traffic) (fun _ _ _ _ _ _ _ _ same => same)
    (fun left leftSupported _ _ right rightSupported _ _ _ same =>
      CommittingRun.runUntil_traffic_congr commits (at_ left leftSupported)
        (at_ right rightSupported) same _ (fun _ done => done) fun first second cuts => by
          simp only [BlockDone, cuts])
  simp only [PMF.pure_bind, PMF.pure_map, PMF.bind_pure, PMF.map_comp] at joint
  let staged : PMF (D.Run Γ) := prior.bind fun run =>
    (phase run).map fun final => run.after run.hidden final
  have hiddenLaw : staged.map Run.hidden = prior.map fun run => run.hidden := by
    simp only [staged, PMF.map_bind, PMF.map_comp]
    exact (bind_congr_on_support _ fun run _ => PMF.map_const _ run.hidden).trans
      (PMF.bind_pure_comp _ _)
  obtain ⟨policy, compare⟩ := continuation staged
    (fun after member => by
      obtain ⟨run, supported, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
      obtain ⟨final, reached, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact (at_ run supported).after_commitments commits (tabled run supported) reached)
    ⟨nextNoise, by
      rw [hiddenLaw]
      simpa only [staged, PMF.map_bind, PMF.map_comp, Function.comp_def] using joint⟩
  refine ⟨policy, ?_⟩
  rw [Run.bind_finish_after prior CommittingRun.toRun] at compare
  simpa only [staged, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const] using compare

end Finish

section Start

/-- Clients whose behavior differs only at events that nobody has seen yet can have led to the
same state of the ledger. -/
private theorem Reached.of_untouched {left right : D.graph.BehavioralProfile}
    {execution : D.app.Execution} (reached : D.Reached left execution)
    (changed : D.graph.EventId → Prop)
    (same : ∀ who event actor observation active, ¬ changed event →
      left who event actor observation active = right who event actor observation active)
    (unseen : ∀ event, changed event → Untouched event execution) :
    D.Reached right execution := by
  have kernels : ∀ who event actor observation active, ¬ changed event →
      effectiveOpening left who event actor observation active =
        effectiveOpening right who event actor observation active := by
    intro who event actor observation active outside
    cases node : nodeView D.graph event with
    | bind owner payload outputEq codeEq =>
        simpa only [effectiveOpening, node] using same who event actor observation active outside
    | sample payload law outputEq codeEq =>
        simpa only [effectiveOpening, node] using same who event actor observation active outside
    | resolve owner payload binding checks outputEq codeEq =>
        simp only [effectiveOpening, node]
  have supported := roundsFrom_support_of_untouched D.scheduler D.bound D.turns
    (effectiveOpening left) (effectiveOpening right) changed kernels D.focal D.deviation _
    execution unseen (by
      rw [prefixProfile_effectiveOpening]
      exact reached.supported)
  rw [prefixProfile_effectiveOpening] at supported
  exact ⟨supported, reached.within⟩

/-- The run when the commitments begin. The other clients will commit what the table says. -/
private abbrev Run.begin (run : D.Run Γ) (start finish : Nat)
    (table : setup.informationGraph.Config) : D.CommittingRun Γ :=
  ⟨⟨run.source, run.ghost,
    setup.informationGraph.freezeBindingsBefore run.members start finish table, run.execution⟩,
      table, run.execution⟩

variable {point : ProgramPoint setup D.profile rest start} {run : D.Run Γ}

private theorem Run.At.begin (at_ : run.At point) (commits : CommitRun D.graph start finish)
    {table : setup.informationGraph.Config}
    (drawn : table ∈ (D.drawTable (finish - start) run.ghost).support) :
    (run.begin start finish table).At point start finish := by
  have lower := commits.nonempty
  have split : start + (finish - start) = finish := by omega
  have records := (runPlan_submitted_binding_frame D.passive (finish - start) start run.ghost
    at_.position.reads.checkpoint.ordered at_.position.ghost_clear
    (split.trans_le commits.bounded)
    (fun node _ _ owner actor observation active action selected =>
      D.passive_submits owner node actor observation active action selected)
    (fun node first last => commits.bindings node first (split ▸ last)) table drawn).2.2.2.2
  have frozen (owner node actor observation active)
      (outside : ¬ (start ≤ (node : D.graph.EventId).val ∧ node.val < finish)) :
      (run.begin start finish table).members owner node actor observation active =
        run.members owner node actor observation active := by
    simp only [freezeBindingsBefore, ite_eq_right outside]
  have before (node : D.graph.EventId) :=
    congrFun (congrArg (fun key => key.2.2) at_.key) node
  have ordered := at_.boundary.ordered
  exact {
    position := at_.position
    submits := SubmitsBindings.freezeBindingsBefore (graph := setup.informationGraph)
      at_.submits start finish table
    future := fun owner node actor observation active late =>
      (frozen owner node actor observation active (by omega)).trans
        (at_.future owner node actor observation active (by omega))
    fixed := fun node first last owner payload binding _ => by
      obtain ⟨_, _, output, result, recorded, stored⟩ := records node first (by omega)
      obtain ⟨rfl, rfl⟩ := EventField.binding.inj (output.symm.trans binding)
      exact ⟨result, recorded, stored, fun observation active =>
        freezeBindingsBefore_binding (graph := setup.informationGraph) run.members start finish
          table _ node _ observation active ⟨first, last⟩ binding result
          (optional_binding_value_cast binding _ result stored)⟩
    began := ⟨(at_.reached.of_untouched (fun node => start ≤ node.val ∧ node.val < finish)
      (fun owner node actor observation active outside =>
        (frozen owner node actor observation active outside).symm)
      fun node inside => at_.boundary.untouched node inside.1).supported, ordered,
        at_.boundary.untouched⟩
    advanced := ⟨0, at_.within, (PMF.mem_support_pure_iff _ _).mpr rfl⟩
    clear := at_.clear
    inside := ⟨fun node before => (ordered.2 node).mpr before,
      fun node late done => absurd ((ordered.2 node).mp done) (by omega)⟩
    untouched := fun node late => at_.boundary.untouched node (by omega)
    replay := ⟨_, .refl, at_.key⟩
    own := fun node _ _ => before node
    pending := fun node late _ _ done => absurd ((ordered.2 node).mp done) (by omega) }

/-- The other clients can draw their commitments when the run begins. -/
private theorem Run.At.finish_eq (at_ : run.At point) (commits : CommitRun D.graph start finish) :
    run.finish = (D.drawTable (finish - start) run.ghost).bind fun table =>
      (run.begin start finish table).finish := by
  have lower := commits.nonempty
  have split : start + (finish - start) = finish := by omega
  obtain ⟨_, reachable⟩ := at_.reached.reachable
  obtain ⟨trace⟩ := at_.reached.history.trace
  have law := native_binding_unilateral_effective_source_mixture (turns := D.turns)
    (remaining := 0) D.scheduler D.bound D.relaxed run.members at_.submits D.focal D.deviation
    (fun _ => False) run.execution reachable run.ghost at_.key start (finish - start)
    at_.position.reads.checkpoint.ordered at_.position.ghost_clear
    (split.trans_le commits.bounded)
    (fun node first last => commits.bindings node first (split ▸ last))
    (fun _ other => (at_.reached.history.honest _ other).1)
    (fun _ _ node first _ _ => at_.boundary.untouched node first)
    (by rw [Nat.zero_add]; exact trace)
  have drawn : D.graph.sequentialize.runPlan (D.graph.sequentialize.policyPlan
      (D.graph.sequentialize.prefixProfile (Function.update run.members D.focal
        (submittedFailurePolicy (graph := D.graph.sequentialize) D.focal)))
        D.graph.sequentialize.canonicalScheduler) (finish - start) run.ghost =
      D.drawTable (finish - start) run.ghost := by
    refine runPlan_canonical_prefix_congr _ _ _ start run.ghost
      at_.position.reads.checkpoint.ordered (split.trans_le commits.bounded) ?_
    intro node first _ owner actor observation active
    simp only [passive, prefixProfile, prefixPolicy]
    by_cases own : owner = D.focal
    · subst own
      simp only [Function.update_self]
      rfl
    · simp only [Function.update_of_ne own]
      exact at_.future owner node actor _ _ first
  dsimp only at law
  rw [drawn, split] at law
  simp only [ReactiveApplication.runUntil_false_eq_runRounds] at law
  simp only [Run.finish, ReactiveApplication.runToHorizon]
  exact law

/-- **The start of the run of commitments.** -/
private theorem BoundedWithin.of_start (commits : CommitRun D.graph start finish)
    (continuation : D.BoundedWithin point start finish) : D.BoundedAt point := by
  intro prior at_ ⟨noise, factor⟩
  let staged : PMF (D.CommittingRun Γ) := prior.bind fun run =>
    (D.drawTable (finish - start) run.ghost).map (run.begin start finish)
  have hiddenLaw : (staged.map fun run => run.hidden) = prior.map Run.hidden := by
    simp only [staged, PMF.map_bind, PMF.map_comp]
    exact (bind_congr_on_support _ fun run _ => PMF.map_const _ run.hidden).trans
      (PMF.bind_pure_comp _ _)
  obtain ⟨policy, compare⟩ := continuation staged
    (fun after member => by
      obtain ⟨run, supported, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
      obtain ⟨table, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact (at_ run supported).begin commits drawn)
    ⟨noise, by
      have extended := congrArg (fun law => law.bind fun seen =>
        (D.drawTable (finish - start) seen.1.2).map fun table =>
          (seen.1, D.others table, seen.2)) factor
      rw [hiddenLaw]
      simp only [staged, PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_bind,
        Function.comp_def] at extended ⊢
      refine extended.trans (bind_congr_on_support _ fun run _ => ?_)
      exact PMF.bind_comm _ _ _⟩
  refine ⟨policy, ?_⟩
  have ledger : (staged.bind fun run => run.finish) = prior.bind Run.finish := by
    simp only [staged, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact bind_congr_on_support _ fun run supported =>
      ((at_ run supported).finish_eq commits).symm
  rw [ledger] at compare
  simpa only [staged, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const] using compare

end Start

/-- **A run of commitments.** The comparison from the point after it gives the comparison from
the point before it. -/
theorem BoundedAt.commits [Finite Player] {point : ProgramPoint setup D.profile rest start}
    (commits : CommitRun D.graph start finish)
    (continuation : ∀ {Δ : SourceCtx Player L} {later : Finset VarId}
      {tail : SourceProgram Player L Δ later} (last : ProgramPoint setup D.profile tail finish),
      D.BoundedAt last) : D.BoundedAt point := by
  suffices interval : ∀ (left : Nat) {Δ : SourceCtx Player L} {later : Finset VarId}
      {tail : SourceProgram Player L Δ later} {rank : Nat}
      (here : ProgramPoint setup D.profile tail rank), start ≤ rank → rank + left = finish →
        D.BoundedWithin here start finish from
    BoundedWithin.of_start commits (interval (finish - start) point le_rfl
      (Nat.add_sub_of_le commits.nonempty.le))
  intro left
  induction left with
  | zero =>
      intro Δ later tail rank here _ atEnd
      obtain rfl : rank = finish := atEnd
      exact (continuation here).within_commitments commits
  | succ left ih =>
      intro Δ later tail rank here lower atEnd
      have upper : rank < finish := by omega
      cases tail with
      | ret payoff =>
          have := here.count_eq
          have : finish ≤ setup.informationGraph.order.eventCount := commits.bounded
          simp only [eventCount] at *
          omega
      | sample name fresh distribution next =>
          obtain ⟨_, _, binding⟩ := commits.bindings here.event
            (here.event_val _ ▸ lower) (here.event_val _ ▸ upper)
          cases here.sample_layout.symm.trans binding
      | reveal published owner name fresh selected unresolved next =>
          obtain ⟨_, _, binding⟩ := commits.bindings here.event
            (here.event_val _ ▸ lower) (here.event_val _ ▸ upper)
          cases here.reveal_layout.symm.trans binding
      | commit name owner fresh guard next =>
          have tail := ih here.afterCommit (by omega) (by omega)
          by_cases own : owner = D.focal
          · subst own
            exact tail.own commits lower upper
          · exact tail.other own upper

end ClientDeviation

end Vegas
