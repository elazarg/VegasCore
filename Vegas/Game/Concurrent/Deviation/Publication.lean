module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Canonical.PolicyPatch
public import Vegas.Game.Concurrent.Deviation.Boundary
public import Vegas.Ledger.Concurrent.PublicationSurvival
public import Vegas.Game.Ledger.Observation
public import GameTheoryExtensions.Math.Probability.ObservedChoice

@[expose] public section

/-! # The comparison at a run of reveals

Clients that follow the program open every commitment, so a run of reveals takes the program
from one state to one later state. The deviating client can keep a commitment closed. It is then
disqualified, and the charge for that makes it no better off than any player of the program. If
it is not disqualified, the ledger ends the run in the state of the program.
-/

noncomputable section

namespace Vegas

open SourceProgram SourceProgram.Setup EventGraph Ledger Interaction
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

private theorem canonicalDistribution_eq_of_pure_prefix {graph : EventGraph Player L}
    (profile : graph.BehavioralProfile) (before after : graph.Config) (start finish : Nat)
    (lower : start ≤ finish) (beforeOrdered : before.cut.IsPrefix start)
    (afterOrdered : after.cut.IsPrefix finish)
    (head : graph.runPlan (graph.policyPlan profile graph.canonicalScheduler)
      (finish - start) before = PMF.pure after) :
    canonicalDistribution profile before = canonicalDistribution profile after := by
  have remaining : before.remaining = finish - start + after.remaining := by
    have finishBound := afterOrdered.1
    simp only [Config.remaining, beforeOrdered.card, afterOrdered.card]
    omega
  unfold canonicalDistribution
  rw [remaining, graph.runPlan_add, head, PMF.pure_bind]

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  {D : ClientDeviation setup Parameter} {Γ Δ : SourceCtx Player L} {names later : Finset VarId}
  {rest : SourceProgram Player L Γ names} {tail : SourceProgram Player L Δ later}
  {rank start finish : Nat}

/-- The behavior of the program's players on the ledger. -/
private abbrev prescribed (D : ClientDeviation setup Parameter) : D.graph.BehavioralProfile :=
  compilePrescribedProfile setup.program D.deps D.profile

private theorem prescribed_opens (D : ClientDeviation setup Parameter) :
    OpensPublications D.prescribed :=
  fun _ event owner actor publication _ =>
    compilePrescribedProfile_publication setup.program D.deps D.profile D.disclosing
      owner event actor publication _ _

private theorem prescribed_independent (D : ClientDeviation setup Parameter) :
    ReadyIndependent D.prescribed := by
  have opens (owner : Player) (event : D.graph.EventId) (actor : D.graph.actor? event = some owner)
      (publication : (D.graph.outputLayout event).IsPublication)
      (observation : D.graph.PlayerObservation owner) (active : owner ∉ observation.disqualified) :
      D.graph.submitProfile (compileEventProfile setup.program D.profile) owner event actor
        observation active = PMF.pure (EventField.openAction _ publication) := by
    change (compileEventPolicy setup.program owner (D.profile owner) event actor observation
      active).map (EventField.submitAction _) = _
    rw [compileEventPolicy_publication setup.program owner (D.profile owner)
      (D.disclosing owner) event actor publication, PMF.pure_map]
    congr 1
    exact EventField.submitAction_eq_self _ _
      (EventField.submitted_of_publication _ publication _)
  exact D.relaxed.readyIndependent_prefixProfile
    (D.graph.submitProfile (compileEventProfile setup.program D.profile))
    (fun owner event actor publication left right leftActive rightActive =>
      (opens owner event actor publication left leftActive).trans
        (opens owner event actor publication right rightActive).symm)

section Positions

variable {point : ProgramPoint setup D.profile rest start}
  {last : ProgramPoint setup D.profile tail finish}

/-- From a position on, the program's players are never disqualified. -/
private theorem Position.outcome_clear [Finite Player] {hidden}
    (position : D.Position point hidden) :
    outcomeDistribution D.prescribed Config.disqualified (D.graph.fromSequentialConfig hidden.2) =
      PMF.pure ∅ := by
  obtain ⟨_, reachable⟩ := position.reachable
  obtain ⟨history, historyAt⟩ := position.history
  exact position.residual.prescribed_disqualificationDistribution_fromSequential D.deps D.wellFormed
    (CommitmentInterface.forfeiture setup.program) D.intended D.target D.agrees D.submits reachable
    history (historyAt.trans position.reads.decode.symm)

/-- What a player sees at a later position tells it what it saw before. -/
private theorem Position.view_reflects {left right leftLast rightLast}
    (atLeft : D.Position point left) (atRight : D.Position point right)
    (atLeftLast : D.Position last leftLast) (atRightLast : D.Position last rightLast)
    (leftPath : Relation.ReflTransGen Config.Step left.2 leftLast.2)
    (rightPath : Relation.ReflTransGen Config.Step right.2 rightLast.2) (who : Player)
    (same : leftLast.1.view who = rightLast.1.view who) :
    left.1.view who = right.1.view who := by
  obtain ⟨_, leftReachable⟩ := atLeft.reachable
  obtain ⟨_, rightReachable⟩ := atRight.reachable
  exact SourceCheckpoint.sourceView_reflects_at_path_end point.refs last.refs start finish
    last.covers who left.1 right.1 leftLast.1 rightLast.1 left.2 right.2 leftLast.2 rightLast.2
    leftReachable rightReachable leftPath rightPath
    (by rw [atLeftLast.ghost_clear]; exact Finset.notMem_empty who)
    (by rw [atRightLast.ghost_clear]; exact Finset.notMem_empty who)
    atLeft.reads.checkpoint atRight.reads.checkpoint atLeftLast.reads.checkpoint
    atRightLast.reads.checkpoint same

/-- What a player of the program sees determines what its client sees on the ledger. -/
private theorem Position.keyView_eq {left right}
    (atLeft : D.Position point left) (atRight : D.Position point right) (who : Player)
    (same : left.1.view who = right.1.view who) :
    keyView who (runKey (D.graph.fromSequentialConfig left.2)) =
      keyView who (runKey (D.graph.fromSequentialConfig right.2)) := by
  obtain ⟨_, leftReachable⟩ := atLeft.reachable
  obtain ⟨_, rightReachable⟩ := atRight.reachable
  exact SourceCheckpoint.keyView_eq_of_sourceView point.refs start point.covers who left.1 right.1
    left.2 right.2 leftReachable rightReachable
    (by rw [atLeft.ghost_clear]; exact Finset.notMem_empty who)
    (by rw [atRight.ghost_clear]; exact Finset.notMem_empty who)
    atLeft.reads.checkpoint atRight.reads.checkpoint same

end Positions

/-- The program's players open the next commitment. -/
private theorem Position.run_reveal {published name : VarId} {owner : Player} {payload : L.Ty}
    {fresh : published ∉ Γ.map Prod.fst} {selected : HasVar Γ name (.commitment owner payload)}
    {unresolved : name ∈ names}
    {next : SourceProgram Player L ((published, .publication payload) :: Γ) (names.erase name)}
    {point : ProgramPoint setup D.profile
      (.reveal published owner name fresh selected unresolved next) rank}
    {hidden} (position : D.Position point hidden) (count : Nat) :
    setup.informationGraph.runPlan (setup.informationGraph.policyPlan
        (setup.informationGraph.prefixProfile D.reference)
        setup.informationGraph.canonicalScheduler) (count + 1) hidden.2 =
      setup.informationGraph.runPlan (setup.informationGraph.policyPlan
        (setup.informationGraph.prefixProfile D.reference)
        setup.informationGraph.canonicalScheduler) count (point.revealNext true hidden).2 := by
  have active : owner ∉ hidden.2.disqualified := by
    rw [position.ghost_clear]
    exact Finset.notMem_empty owner
  have publication : (setup.informationGraph.outputLayout point.event).IsPublication := by
    rw [point.reveal_layout]; trivial
  have opens : setup.informationGraph.prefixProfile D.reference owner point.event
      point.reveal_actor (setup.informationGraph.playerObserve owner hidden.2) active =
        PMF.pure (EventField.openAction _ publication) :=
    compilePrescribedProfile_publication setup.program setup.informationDependencies
      D.profile D.disclosing owner point.event point.reveal_actor publication
      (setup.informationGraph.playerObserve owner hidden.2) active
  rw [runPlan_canonical_actor _ count hidden.2 point.event (position.reads.ready _)
    (position.reads.least _) owner point.reveal_actor active, opens,
    Ledger.openAction_eq_cast_true point.reveal_layout, PMF.pure_bind,
    position.reads.reveal_step, PMF.pure_bind]
  simp only [position.reads.record_eq]

/-- When every commitment is opened, a run of reveals takes each position to one position at the
end of the run. -/
private theorem exists_reveals [Finite Player] (D : ClientDeviation setup Parameter)
    (count : Nat) : ∀ {rank : Nat} {Γ : SourceCtx Player L} {names : Finset VarId}
      {rest : SourceProgram Player L Γ names} (point : ProgramPoint setup D.profile rest rank),
      rank + count ≤ setup.informationGraph.order.eventCount →
      (∀ event : setup.informationGraph.EventId, rank ≤ event.val → event.val < rank + count →
        (setup.informationGraph.outputLayout event).IsPublication) →
    ∃ (Δ : SourceCtx Player L) (later : Finset VarId) (tail : SourceProgram Player L Δ later)
      (last : ProgramPoint setup D.profile tail (rank + count)),
      eventCount rest = count + eventCount tail ∧
      ∀ hidden, D.Position point hidden → ∃ next, D.Position last next ∧
        setup.informationGraph.runPlan (setup.informationGraph.policyPlan
          (setup.informationGraph.prefixProfile D.reference)
          setup.informationGraph.canonicalScheduler) count hidden.2 = PMF.pure next.2 := by
  induction count with
  | zero =>
      intro rank Γ names rest point _ _
      exact ⟨Γ, names, rest, point, (Nat.zero_add _).symm,
        fun hidden position => ⟨hidden, position, rfl⟩⟩
  | succ count ih =>
      intro rank Γ names rest point bounded publications
      have counted := point.count_eq
      have more : 0 < eventCount rest := by omega
      have publication := publications (point.event more) (point.event_val more).ge
        (by rw [point.event_val]; omega)
      cases rest with
      | ret payoffs => exact absurd more (Nat.lt_irrefl 0)
      | sample name fresh distribution next =>
          rw [point.sample_layout] at publication
          exact publication.elim
      | commit name owner fresh guard next =>
          rw [point.commit_layout] at publication
          exact publication.elim
      | reveal published owner name fresh selected unresolved next =>
          have shift : rank + 1 + count = rank + (count + 1) := by omega
          obtain ⟨Δ, later, tail, last, length, advance⟩ := ih point.afterReveal (by omega)
            (fun event lower upper => publications event (by omega) (by omega))
          rw [← shift]
          refine ⟨Δ, later, tail, last, ?_, fun hidden position => ?_⟩
          · simp only [eventCount] at length ⊢
            omega
          · obtain ⟨next, atNext, law⟩ := advance _ position.reveal
            exact ⟨next, atNext, (position.run_reveal count).trans law⟩

/-- The deviating client has not been disqualified. -/
private abbrev Run.survives (run : D.Run Γ) : Bool :=
  decide (D.deviator ∉ run.execution.application.config.disqualified)

private theorem Run.At.phaseBoundary {run : D.Run Γ}
    {point : ProgramPoint setup D.profile rest rank} (at_ : run.At point) :
    PhaseBoundary (timeouts := D.timeouts) (leaks := D.leaks)
      (setup.initialDistribution.map setup.eventInputs) D.builder (D.players run.members)
      D.horizon rank run.execution where
  supported := at_.boundary.supported
  bounded := at_.within
  earlier := fun event lower => (at_.boundary.ordered.2 event).mpr lower
  later := fun event late done => absurd ((at_.boundary.ordered.2 event).mp done) (by omega)
  seen := by
    intro owner entry member event ready
    by_contra late
    exact at_.boundary.untouched event (Nat.le_of_not_gt late) owner entry member ready

/-- If the deviating client is not disqualified in a run of reveals, the ledger ends the run
where the program does. -/
private theorem Run.At.after_reveals [Finite Player]
    {point : ProgramPoint setup D.profile rest start}
    {last : ProgramPoint setup D.profile tail finish} {run : D.Run Γ} (at_ : run.At point)
    (reveals : RevealRun D.graph start finish) {hidden} (position : D.Position last hidden)
    (potential : canonicalDistribution D.prescribed run.execution.application.config =
      canonicalDistribution D.prescribed (D.graph.fromSequentialConfig hidden.2))
    {final : D.app.Execution}
    (reached : final ∈ (run.runUntil fun current =>
      BlockDone finish current.application.config).support)
    (survived : D.deviator ∉ final.application.config.disqualified) :
    (run.after hidden final).At last := by
  have ordered : (D.graph.fromSequentialConfig hidden.2).cut.IsPrefix finish :=
    position.reads.checkpoint.ordered
  obtain ⟨_, key⟩ := publication_surviving_endpoint_key D.builder D.bound D.relaxed D.timely
    D.meets D.prescribed (D.graph.prefixProfile run.members) D.prescribed_independent
    D.prescribed_opens D.deviator D.deviation reveals run.execution at_.phaseBoundary
    (D.graph.fromSequentialConfig hidden.2) ordered position.outcome_clear potential final reached
    survived
  have nonempty := reveals.nonempty
  obtain ⟨supported, within⟩ := at_.reached.runUntil reached
  refine ⟨position, at_.submits, fun owner node actor observation active late =>
    at_.future owner node actor observation active (by omega), ⟨supported, ?_, ?_⟩, within, key⟩
  · rw [show final.application.config.cut = (D.graph.fromSequentialConfig hidden.2).cut from
      congrArg Prod.fst key]
    exact ordered
  · exact blockRun_untouched (reveals.shaped D.relaxed) D.builder (D.players run.members)
      (fun current => BlockDone finish current.application.config) (fun _ done => done)
      (D.horizon - run.execution.environmentRecall.length) run.execution final
      ⟨at_.phaseBoundary.earlier, fun event late done =>
        absurd ((at_.boundary.ordered.2 event).mp done) (by omega)⟩
      (fun event late => at_.boundary.untouched event (by omega)) reached

/-- **Runs of reveals.** If the comparison holds after the run, it holds before it. -/
theorem BoundedAt.reveals [Finite Player] (point : ProgramPoint setup D.profile rest start)
    (reveals : RevealRun D.graph start finish)
    (continuation : ∀ {Δ : SourceCtx Player L} {later : Finset VarId}
      {tail : SourceProgram Player L Δ later} (last : ProgramPoint setup D.profile tail finish),
      D.BoundedAt last) : D.BoundedAt point := by
  classical
  have nonempty := reveals.nonempty
  have bounded := reveals.bounded
  have whole : start + (finish - start) = finish := by omega
  have typed := exists_reveals D (finish - start) point (whole.le.trans bounded)
    (fun event lower upper => reveals.publications event lower (by omega))
  rw [whole] at typed
  obtain ⟨Δ, later, tail, last, length, advanceExists⟩ := typed
  intro prior at_ informed
  obtain ⟨noise, factor⟩ := informed
  have : Nonempty (Config Player L Δ × setup.informationGraph.Config) :=
    ⟨(advanceExists _ (at_ _ prior.support_nonempty.choose_spec).position).choose⟩
  choose! advance atLast law using advanceExists
  have path {hidden} (position : D.Position point hidden) :
      Relation.ReflTransGen Config.Step hidden.2 (advance hidden).2 := by
    apply runPlan_graph_steps (setup.informationGraph.policyPlan
      (setup.informationGraph.prefixProfile D.reference)
        setup.informationGraph.canonicalScheduler) (finish - start)
    rw [law hidden position]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  have potential (run) (supported : run ∈ prior.support) :
      canonicalDistribution D.prescribed run.execution.application.config =
        canonicalDistribution D.prescribed (D.graph.fromSequentialConfig
          (advance run.hidden).2) := by
    have here := at_ run supported
    have head := D.graph.runPlan_canonical_fromSequential
      (setup.informationGraph.prefixProfile D.reference) (finish - start) run.ghost
    change (setup.informationGraph.runPlan
      (setup.informationGraph.policyPlan (setup.informationGraph.prefixProfile D.reference)
        setup.informationGraph.canonicalScheduler) (finish - start) run.ghost).map
          D.graph.fromSequentialConfig =
        D.graph.runPlan (D.graph.policyPlan D.prescribed D.graph.canonicalScheduler)
          (finish - start) (D.graph.fromSequentialConfig run.ghost) at head
    rw [law run.hidden here.position, PMF.pure_map] at head
    exact (D.prescribed_independent.canonicalDistribution_congr _ _ _ rfl here.key).trans
      (canonicalDistribution_eq_of_pure_prefix D.prescribed _ _ start finish nonempty.le
        here.position.reads.checkpoint.ordered
        (atLast run.hidden here.position).reads.checkpoint.ordered head.symm)
  obtain ⟨optional, joint⟩ := publication_surviving_joint D.builder D.bound D.relaxed
    D.timely D.meets D.prescribed (fun run : D.Run Γ => D.graph.prefixProfile run.members)
    D.prescribed_independent D.prescribed_opens D.deviator D.deviation reveals prior Run.hidden
    (fun hidden => hidden.1.view D.deviator) advance (fun next => next.1.view D.deviator)
    (fun next => D.graph.fromSequentialConfig next.2) Run.execution noise factor
    (fun run supported => (at_ run supported).phaseBoundary)
    (fun run supported => by
      obtain ⟨inputs, reached⟩ := (atLast run.hidden (at_ run supported).position).reachable
      exact ⟨inputs, Config.Reachable.fromSequentialConfig D.graph reached⟩)
    (fun run supported => (atLast run.hidden (at_ run supported).position).reads.checkpoint.ordered)
    (fun run supported => (atLast run.hidden (at_ run supported).position).outcome_clear)
    potential
    (fun left leftSupported right rightSupported same => by
      obtain ⟨leftRun, leftMember, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp leftSupported
      obtain ⟨rightRun, rightMember, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp rightSupported
      have atLeft := (at_ leftRun leftMember).position
      have atRight := (at_ rightRun rightMember).position
      exact atLeft.view_reflects atRight (atLast _ atLeft) (atLast _ atRight) (path atLeft)
        (path atRight) D.deviator same)
    (fun left leftSupported right rightSupported same =>
      (atLast _ (at_ left leftSupported).position).keyView_eq
        (atLast _ (at_ right rightSupported).position) D.deviator same)
  let phase := fun run : D.Run Γ =>
    run.runUntil fun current => BlockDone finish current.application.config
  let staged : PMF (D.Run Δ) := prior.bind fun run =>
    (phase run).map fun final => run.after (advance run.hidden) final
  have stagedFrom {run} (member : run ∈ staged.support) : ∃ before ∈ prior.support,
      ∃ final ∈ (phase before).support, before.after (advance before.hidden) final = run := by
    obtain ⟨before, supported, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
    obtain ⟨final, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    exact ⟨before, supported, final, reached, same⟩
  have stagedInformed (present : true ∈ (staged.map Run.survives).support) :
      TrafficFromView (fiberPosterior staged Run.survives true) := by
    let fallback := D.traffic prior.support_nonempty.choose.execution
    refine ⟨fun view => (fiberPosterior (optional view) Option.isSome true).map
      fun extra => extra.getD fallback, surviving_channel_posterior staged
        ((prior.map Run.hidden).map advance) Run.hidden (fun run => D.traffic run.execution)
        Run.survives (fun next => next.1.view D.deviator) optional fallback ?_ present⟩
    rw [← joint]
    simp only [staged, PMF.map_bind, PMF.map_comp]
    apply bind_congr_on_support _
    intro run _
    apply map_congr_on_support _
    intro final _
    by_cases failed : D.deviator ∈ final.application.config.disqualified <;>
      simp [Run.survives, failed]
  obtain ⟨policy, compare⟩ := exists_policy_of_good staged id Run.survives (eventCount tail)
    (fun run member failed => by
      obtain ⟨before, supported, final, reached, rfl⟩ := stagedFrom member
      exact ((at_ before supported).reached.runUntil reached).charged
        (not_not.mp (of_decide_eq_false failed)))
    (fun present => continuation last _
      (fun run member => by
        obtain ⟨survived, member⟩ := mem_support_fiberPosterior present member
        obtain ⟨before, supported, final, reached, rfl⟩ := stagedFrom member
        have here := at_ before supported
        exact here.after_reveals reveals (atLast _ here.position) (potential before supported)
          reached (of_decide_eq_true survived))
      (stagedInformed present))
  obtain ⟨spliced, splice⟩ := exists_canonical_policy_splice
    (setup.informationGraph.prefixProfile D.reference) D.deviator
    ((setup.informationGraph.prefixProfile D.reference) D.deviator) policy start (finish - start)
    (eventCount tail) (whole.le.trans bounded)
  refine ⟨spliced, ?_⟩
  have program : (prior.bind fun run => D.play spliced (eventCount rest) run.ghost) =
      staged.bind fun run => D.play policy (eventCount tail) run.ghost := by
    simp only [staged, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
    apply bind_congr_on_support _
    intro run supported
    have here := (at_ run supported).position
    rw [length, play, splice run.ghost here.reads.checkpoint.ordered, Function.update_eq_self,
      law run.hidden here, PMF.pure_bind]
  rw [program, show prior.bind Run.finish = staged.bind Run.finish from
    (Run.bind_finish_after prior id _ _).symm]
  exact compare

end ClientDeviation

end Vegas
