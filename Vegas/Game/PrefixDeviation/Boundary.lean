module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Math.Probability.ExpectationConditioning
public import Vegas.Game.GraphCharge
public import Vegas.Game.IntendedPrefixContinuation
public import Vegas.Game.NativeChargedContinuation
public import Vegas.Game.RevealPhaseBoundary
public import Vegas.Game.RevealService
public import Vegas.Game.SourceServiceCanonicalSlots
public import Vegas.Game.SourceServiceCompletion
public import Vegas.Game.SourceServiceTurnPolicy
public import Vegas.Pending.ReactiveBindingLikelihood
public import Vegas.Source.IntendedGame

@[expose] public section

/-! # A client that deviates, compared with the program at one of its points

`Vegas.ClientDeviation` is the situation the comparison is about: every client but one follows
the clients of a program, and the remaining one runs any policy. `Vegas.ClientDeviation.Run` is
a run of the ledger next to the run of the program that it is compared with, and
`Vegas.ClientDeviation.Run.At` says that both have reached the same point of the program.

`Vegas.ClientDeviation.BoundedAt` is the statement that is proved for every point: whatever the
deviating client gains from there on, a player of the program gains as well.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The clients of a program with one of them replaced, and what is assumed of the program, the
network and the payoffs. The profile `target` of the program extends the profile `intended` of
its players, and every player of `target` submits each binding and opens each commitment. -/
structure ClientDeviation (setup : Setup (Player := Player) (L := L)) (Parameter : Type) where
  deps : setup.dataflowGraph.Dependencies
  duration : (serviceGraph setup deps).EventId → Nat
  leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))
  horizon : Nat
  scheduler : (serviceApplication setup deps duration leaks).Scheduler
  bound : (serviceGraph setup deps).EventId → Nat
  turns : Nat
  {delay : (serviceGraph setup deps).EventId → Nat}
  wellFormed : setup.WellFormed
  relaxed : (serviceGraph setup deps).RevealRelaxedOrdered
  contract : AsyncContract (serviceTimeouts setup deps duration) leaks
    (serviceInitialDistribution setup deps) horizon scheduler delay bound
  timely : AsyncTimely (serviceTimeouts setup deps duration) delay bound
  intended : GameTheory.Profile setup.intendedModel.behavioralSignature
  target : GameTheory.Profile (setup.informationModel
    (CommitmentInterface.forfeiture setup.program)).behavioralSignature
  agrees : (setup.intendedRestriction
    (CommitmentInterface.forfeiture setup.program)).ExtendsProfile intended target
  submits : ∀ who, SourceProgram.SubmitsBindings setup.program (setup.decodeBehavioralProfile
    (CommitmentInterface.forfeiture setup.program) target who)
  disclosing : ∀ who, Disclosing setup.program (setup.decodeBehavioralProfile
    (CommitmentInterface.forfeiture setup.program) target who)
  parameter : State L setup.context → Parameter
  utility : Parameter × PublicOutcome setup.program → Player → ℝ
  charged : Parameter × PublicOutcome setup.program → Player → ℝ
  excluded : Player → ℝ
  charge : setup.ChargesFailures parameter charged utility excluded
  focal : Player
  deviation : (serviceApplication setup deps duration leaks).Policy

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  (D : ClientDeviation setup Parameter)

/-- The compiled graph with the dependencies that the ledger enforces. -/
abbrev graph : EventGraph Player L := serviceGraph setup D.deps

/-- The ledger, its network and the clients' interface to it. -/
abbrev app := serviceApplication setup D.deps D.duration D.leaks

abbrev timeouts : EventTimeouts D.graph := serviceTimeouts setup D.deps D.duration

/-- The behavior of the players of the program. -/
abbrev profile : BehavioralProfile setup.program :=
  setup.decodeBehavioralProfile (CommitmentInterface.forfeiture setup.program) D.target

/-- The same behavior in the compiled graph. -/
abbrev reference : setup.informationGraph.BehavioralProfile :=
  setup.informationGraph.submitProfile (compileEventProfile setup.program D.profile)

/-- Clients that follow the profile `members` of the graph, except the deviating one. -/
abbrev players (members : D.graph.BehavioralProfile) : Player → D.app.Policy :=
  Function.update (turnPolicy D.timeouts D.leaks D.bound D.turns
    (firstTurnTiming setup D.turns D.deps) (effectiveOpening (D.graph.prefixProfile members)))
      D.focal D.deviation

/-- Everything the deviating client has seen, and everything public. -/
abbrev traffic := bindingTraffic D.timeouts D.leaks D.focal

/-- The event has happened on the ledger. -/
abbrev Done (event : D.graph.EventId) (execution : D.app.Execution) : Prop :=
  event ∈ execution.application.config.cut.completed

abbrev ledgerPayoff (final : D.app.Execution) : ℝ :=
  setup.graphConfigPayoff D.deps D.parameter D.charged final.application.config D.focal

abbrev programPayoff : setup.informationGraph.Config → ℝ :=
  setup.graphPayoff setup.informationDependencies D.parameter D.utility D.excluded D.focal

/-- Run the next `count` events of the program in order. The player at the position of the
deviating client follows `policy`. -/
abbrev play (policy : setup.informationGraph.BehavioralPolicy D.focal) (count : Nat)
    (config : setup.informationGraph.Config) : PMF setup.informationGraph.Config :=
  setup.informationGraph.runPlan (setup.informationGraph.policyPlan
    (Function.update (setup.informationGraph.prefixProfile D.reference) D.focal policy)
      setup.informationGraph.canonicalScheduler) count config

theorem players_of_ne (members : D.graph.BehavioralProfile) {owner : Player}
    (other : owner ≠ D.focal) :
    D.players members owner = turnPolicy D.timeouts D.leaks D.bound D.turns
      (firstTurnTiming setup D.turns D.deps) (effectiveOpening (D.graph.prefixProfile members))
        owner :=
  Function.update_of_ne other _ _

/-- The ledger can be in the state `execution` when the other clients follow `members`. -/
structure Reached (members : D.graph.BehavioralProfile) (execution : D.app.Execution) : Prop where
  supported : execution ∈ (D.app.roundsFrom (serviceInitialDistribution setup D.deps) D.scheduler
    (D.players members) execution.environmentRecall.length).support
  within : execution.environmentRecall.length ≤ D.horizon

namespace Reached

variable {D} {members : D.graph.BehavioralProfile} {execution final : D.app.Execution}
  {stop : D.app.Execution → Prop} [DecidablePred stop]

theorem runUntil (reached : D.Reached members execution)
    (later : final ∈ (D.app.runUntilHorizon D.scheduler (D.players members) stop D.horizon
      execution).support) : D.Reached members final :=
  have next := runUntilHorizon_bounded reached.supported reached.within later
  ⟨next.1, next.2⟩

/-- If the end of the program stops the ledger, the ledger does not run out of time before. -/
theorem stops (reached : D.Reached members execution)
    (terminal : ∀ current : D.app.Execution, current.application.config.cut.Terminal →
      stop current)
    (later : final ∈ (D.app.runUntilHorizon D.scheduler (D.players members) stop D.horizon
      execution).support) : stop final :=
  runUntilHorizon_stop D.contract (D.players members) stop terminal execution reached.supported
    reached.within final later

theorem trace (reached : D.Reached members execution) :
    Nonempty ((D.app.protocol (serviceInitialDistribution setup D.deps) D.horizon
      D.scheduler).Trace
        (some ⟨D.horizon - execution.environmentRecall.length, none, execution⟩)) :=
  D.app.raw_trace_roundsFrom (serviceInitialDistribution setup D.deps) D.horizon D.scheduler
    (D.players members) _ reached.within execution reached.supported

theorem reachable (reached : D.Reached members execution) :
    ∃ initial : State L setup.context, Config.Reachable (graph := D.graph)
      (setup.eventInputs initial) execution.application.config := by
  obtain ⟨trace⟩ := reached.trace
  rw [serviceInitialDistribution_eq_inputs setup] at trace
  obtain ⟨inputs, selected, valid⟩ := reactive_history_invariant D.timeouts D.leaks
    (setup.initialDistribution.map setup.eventInputs) D.horizon D.scheduler trace
  obtain ⟨initial, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp selected
  exact ⟨initial, same ▸ valid.reachable⟩

/-- The other clients have submitted what they were due to submit, at their turns. -/
theorem slots (reached : D.Reached members execution) {owner : Player} (other : owner ≠ D.focal) :
    OwnSubmissionsAtTurn D.timeouts D.leaks execution owner ∧
      CanonicalSlotsUsed D.timeouts D.leaks execution owner :=
  canonicalSlots_roundsFrom_reference D.relaxed.actorSerial D.scheduler (D.players members) owner
    (firstTurnTiming setup D.turns D.deps) (effectiveOpening (D.graph.prefixProfile members))
    (D.players_of_ne members other) _ execution reached.supported

theorem calls (reached : D.Reached members execution) {owner : Player} (other : owner ≠ D.focal) :
    OwnFreshCalls setup D.leaks D.bound execution owner ∧
      OneCallPerEvent setup D.leaks execution owner :=
  sourceServiceTurnPolicy_freshCalls_reference D.scheduler (D.players members) owner
    (firstTurnTiming setup D.turns D.deps) (effectiveOpening (D.graph.prefixProfile members))
    (D.players_of_ne members other) _ execution reached.supported

/-- Once the deviating client is disqualified, it gets no more than the charge leaves it. -/
theorem charged (reached : D.Reached members execution)
    (disqualified : D.focal ∈ execution.application.config.defaulted) :
    expect (D.app.runToHorizon D.scheduler (D.players members) D.horizon execution)
      D.ledgerPayoff ≤ D.excluded D.focal :=
  expect_runToHorizon_charged_le_of_defaulted D.scheduler D.contract (D.players members)
    D.parameter D.charge D.focal execution reached.supported reached.within disqualified

end Reached

/-- A run of the ledger next to a run of the program: a state of the program with the variables
`Γ`, the same state as a configuration of the graph, the behavior that the clients follow, and
the run of the ledger. -/
structure Run (Γ : SourceCtx Player L) where
  source : Config Player L Γ
  ghost : setup.informationGraph.Config
  members : D.graph.BehavioralProfile
  execution : D.app.Execution

variable {D} {Γ : SourceCtx Player L} {names : Finset VarId} {rest : SourceProgram Player L Γ names}
  {rank : Nat}

namespace Run

/-- The part of the run that belongs to the program. -/
abbrev hidden (run : D.Run Γ) : Config Player L Γ × setup.informationGraph.Config :=
  (run.source, run.ghost)

/-- Run the ledger to its end. -/
abbrev finish (run : D.Run Γ) : PMF D.app.Execution :=
  D.app.runToHorizon D.scheduler (D.players run.members) D.horizon run.execution

/-- Run the ledger until `stop` holds. -/
abbrev runUntil (run : D.Run Γ) (stop : D.app.Execution → Prop) [DecidablePred stop] :
    PMF D.app.Execution :=
  D.app.runUntilHorizon D.scheduler (D.players run.members) stop D.horizon run.execution

/-- The run after a phase that ended in `final`, next to a later state of the program. -/
abbrev after {next : SourceCtx Player L} (run : D.Run Γ)
    (hidden : Config Player L next × setup.informationGraph.Config) (final : D.app.Execution) :
    D.Run next :=
  ⟨hidden.1, hidden.2, run.members, final⟩

/-- Running a phase and then the rest is running to the end. -/
theorem bind_finish_after {Seed : Type} {next : SourceCtx Player L} (prior : PMF Seed)
    (run : Seed → D.Run Γ) (stop : D.app.Execution → Prop) [DecidablePred stop]
    (hidden : Seed → D.app.Execution → Config Player L next × setup.informationGraph.Config) :
    (prior.bind fun seed => ((run seed).runUntil stop).map fun final =>
      (run seed).after (hidden seed final) final).bind finish =
        prior.bind fun seed => (run seed).finish := by
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
  apply bind_congr_on_support _
  intro seed _
  exact (D.app.runToHorizon_eq_runUntilHorizon_bind D.scheduler (D.players (run seed).members)
    stop D.horizon (run seed).execution).symm

end Run

/-- It is enough to compare the good runs, if in the bad ones the deviating client gets no more
than the least that the program pays. -/
theorem exists_policy_of_good {Seed : Type} (prior : PMF Seed) (run : Seed → D.Run Γ)
    (good : Seed → Bool) (count : Nat)
    (bad : ∀ seed ∈ prior.support, good seed = false →
      expect (run seed).finish D.ledgerPayoff ≤ D.excluded D.focal)
    (compare : true ∈ (prior.map good).support → ∃ policy,
      expect ((fiberPosterior prior good true).bind fun seed => (run seed).finish)
          D.ledgerPayoff ≤
        expect ((fiberPosterior prior good true).bind fun seed =>
          D.play policy count (run seed).ghost) D.programPayoff) :
    ∃ policy, expect (prior.bind fun seed => (run seed).finish) D.ledgerPayoff ≤
      expect (prior.bind fun seed => D.play policy count (run seed).ghost) D.programPayoff := by
  classical
  obtain ⟨ledgerBound, ledgerNonnegative, ledgerBounded⟩ :=
    setup.graphConfigPayoff_abs_bound D.deps D.parameter D.charge D.focal
  obtain ⟨programBound, programNonnegative, programBounded⟩ :=
    setup.graphPayoff_abs_bound setup.informationDependencies D.parameter D.charge D.focal
  have ledgerIntegrable (law : PMF D.app.Execution) : PayoffIntegrable law D.ledgerPayoff :=
    payoffIntegrable_of_bounded law _ fun final => ledgerBounded _
  have programIntegrable (law : PMF setup.informationGraph.Config) :
      PayoffIntegrable law D.programPayoff := payoffIntegrable_of_bounded law _ programBounded
  let ledgerValue := fun seed => expect (run seed).finish D.ledgerPayoff
  let programValue := fun policy seed =>
    expect (D.play policy count (run seed).ghost) D.programPayoff
  have ledgerValueBound : ∀ seed, |ledgerValue seed| ≤ ledgerBound :=
    fun seed => expect_abs_le_of_bounded ledgerNonnegative fun final => ledgerBounded _
  have programValueBound : ∀ policy seed, |programValue policy seed| ≤ programBound :=
    fun policy seed => expect_abs_le_of_bounded programNonnegative programBounded
  have ledgerTower (law : PMF Seed) :
      expect (law.bind fun seed => (run seed).finish) D.ledgerPayoff = expect law ledgerValue :=
    expect_bind_tower law _ _ (ledgerIntegrable _)
  have programTower (law : PMF Seed) (policy) :
      expect (law.bind fun seed => D.play policy count (run seed).ghost) D.programPayoff =
        expect law (programValue policy) := expect_bind_tower law _ _ (programIntegrable _)
  obtain ⟨policy, compare⟩ : ∃ policy, true ∈ (prior.map good).support →
      expect (fiberPosterior prior good true) ledgerValue ≤
        expect (fiberPosterior prior good true) (programValue policy) := by
    by_cases present : true ∈ (prior.map good).support
    · obtain ⟨policy, compare⟩ := compare present
      exact ⟨policy, fun _ => by rwa [ledgerTower, programTower] at compare⟩
    · exact ⟨D.reference D.focal, fun impossible => (present impossible).elim⟩
  refine ⟨policy, ?_⟩
  rw [ledgerTower, programTower]
  apply expect_fiberwise_le prior good ledgerValue (programValue policy)
    (payoffIntegrable_of_bounded prior _ ledgerValueBound)
    (payoffIntegrable_of_bounded prior _ (programValueBound policy))
  intro outcome possible
  cases outcome with
  | true => exact compare possible
  | false =>
      refine expect_mono (fun seed supported => ?_)
        (payoffIntegrable_of_bounded _ _ ledgerValueBound)
        (payoffIntegrable_of_bounded _ _ (programValueBound policy))
      obtain ⟨failed, member⟩ := mem_support_fiberPosterior possible supported
      have floor : D.excluded D.focal ≤ programValue policy seed := by
        have least := expect_mono (μ := D.play policy count (run seed).ghost)
          (f := fun _ => D.excluded D.focal) (g := D.programPayoff)
          (fun config _ => setup.excluded_le_graphPayoff setup.informationDependencies D.parameter
            D.charge D.focal config) (payoffIntegrable_constant _ _) (programIntegrable _)
        simpa only [expect_constant] using least
      exact (bad seed member failed).trans floor

/-- A state of the program at a point, reached by its players' intended moves. -/
structure Position (point : ProgramPoint setup D.profile rest rank)
    (hidden : Config Player L Γ × setup.informationGraph.Config) : Prop where
  reads : point.Reads hidden.1 hidden.2
  reachable : ∃ inputs, hidden.2.Reachable inputs
  history : ∃ history : setup.intendedProtocol.History,
    history.state = some (point.lift (ProtocolState.entry rest hidden.1))

/-- Both runs are at the point: the state of the program is a possible one, the ledger has
completed exactly the events before the point, with the same results, and the clients behave as
in the program from there on. -/
structure Run.At (run : D.Run Γ) (point : ProgramPoint setup D.profile rest rank) : Prop where
  position : D.Position point run.hidden
  submits : D.graph.SubmitsBindings run.members
  future : ∀ owner node actor observation active, rank ≤ node.val →
    run.members owner node actor observation active =
      D.reference owner node actor observation active
  boundary : CompletionBoundary setup D.leaks D.scheduler (D.players run.members) rank
    run.execution
  within : run.execution.environmentRecall.length ≤ D.horizon
  key : runKey run.execution.application.config = runKey (D.graph.fromSequentialConfig run.ghost)

/-- Of the state of the program, the deviating client has seen no more than the player at its
position sees: given what that player sees, the rest of the state says nothing about the
client's traffic. -/
def TrafficFromView (prior : PMF (D.Run Γ)) : Prop :=
  ∃ noise : DecisionView D.focal Γ → PMF _,
    prior.map (fun run => (run.hidden, D.traffic run.execution)) =
      (prior.map Run.hidden).bind fun hidden =>
        (noise (hidden.1.view D.focal)).map fun observed => (hidden, observed)

/-- From this point on, a player of the program can gain at least what the deviating client
gains, for every distribution of runs that are at the point. -/
def BoundedAt (D : ClientDeviation setup Parameter)
    (point : ProgramPoint setup D.profile rest rank) : Prop :=
  ∀ prior : PMF (D.Run Γ), (∀ run ∈ prior.support, run.At point) → TrafficFromView prior →
    ∃ policy : setup.informationGraph.BehavioralPolicy D.focal,
      expect (prior.bind Run.finish) D.ledgerPayoff ≤
        expect (prior.bind fun run => D.play policy (eventCount rest) run.ghost) D.programPayoff

section Position

variable {point : ProgramPoint setup D.profile rest rank}
  {hidden : Config Player L Γ × setup.informationGraph.Config}

/-- The state of the graph, read at the point. -/
abbrev Position.residual (position : D.Position point hidden) :
    SourceResidual setup D.profile rank hidden.2 :=
  ⟨rest, point, hidden.1, position.reads⟩

/-- Nobody is disqualified in a state that intended moves reach. -/
theorem Position.ghost_clear (position : D.Position point hidden) : hidden.2.defaulted = ∅ := by
  obtain ⟨history, historyAt⟩ := position.history
  exact position.residual.clear_of_intended_history D.wellFormed history
    (historyAt.trans position.reads.decode.symm)

theorem Position.source_clear (position : D.Position point hidden) : hidden.1.defaulted = ∅ :=
  position.reads.defaulted_eq.symm.trans position.ghost_clear

theorem Position.active (position : D.Position point hidden) (who : Player) :
    who ∉ hidden.1.defaulted := by
  rw [position.source_clear]
  exact Finset.notMem_empty who

theorem Position.active_view (position : D.Position point hidden) (who : Player) :
    who ∉ (hidden.1.view who).defaulted :=
  position.active who

/-- A move that the players of the program make leads to a state that intended moves reach. -/
theorem Position.history_of_step [Fintype Player] (position : D.Position point hidden)
    (after : ProtocolState rest)
    (selected : after ∈ (ProtocolState.behavioralStateStep rest point.restProfile
      (ProtocolState.entry rest hidden.1)).support) :
    ∃ next : setup.intendedProtocol.History, next.state = some (point.lift after) := by
  obtain ⟨history, historyAt⟩ := position.history
  exact position.residual.intendedHistory_of_step D.intended D.target D.agrees history
    (historyAt.trans position.reads.decode.symm) after selected

/-- A random draw leads from one position to the next. -/
theorem Position.sample [Finite Player] {name : VarId} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst} {distribution : L.DistExpr (SourcePublicCtx L Γ) payload}
    {next : SourceProgram Player L ((name, .publicData payload) :: Γ) names}
    {point : ProgramPoint setup D.profile (.sample name fresh distribution next) rank}
    (position : D.Position point hidden) {value : L.Val payload}
    (drawn : value ∈ (L.evalDist distribution (sourcePublicEnv hidden.1.state)).support) :
    D.Position point.afterSample (point.sampleNext value hidden) where
  reads := by simpa only [position.reads.record_eq] using position.reads.sample value
  reachable := by
    obtain ⟨inputs, reached⟩ := position.reachable
    refine ⟨inputs, Config.Step.path_reachable
      (.single ⟨point.event, position.reads.ready _, point.sampleAction, ?_⟩) reached⟩
    simp only [position.reads.sample_step, position.reads.record_eq]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨value, drawn, rfl⟩
  history := by
    let _ := Fintype.ofFinite Player
    refine position.history_of_step (.inr (ProtocolState.entry next
      (sampleSuccessor name hidden.1 value))) ?_
    change _ ∈ (ProtocolState.behavioralStateStep (.sample name fresh distribution next)
      point.restProfile (.inl hidden.1)).support
    rw [ProtocolState.behavioralStateStep_sample_entry]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨value, drawn, rfl⟩

/-- After a commitment, the graph again reads as the state of the program. -/
theorem Position.reads_commit {name : VarId} {owner : Player} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst} {guard : SourceGuard L Γ owner name payload}
    {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ) (insert name names)}
    {point : ProgramPoint setup D.profile (.commit name owner fresh guard next) rank}
    (position : D.Position point hidden) (choice : Option (PublicationResult (L.Val payload))) :
    point.afterCommit.Reads (point.commitNext choice hidden).1
      (point.commitNext choice hidden).2 := by
  simpa only [position.reads.record_eq] using position.reads.commit choice

/-- Committing to a value leads from one position to the next, if intended moves reach the state
of the program after it. -/
theorem Position.commit {name : VarId} {owner : Player} {payload : L.Ty}
    {fresh : name ∉ Γ.map Prod.fst} {guard : SourceGuard L Γ owner name payload}
    {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ) (insert name names)}
    {point : ProgramPoint setup D.profile (.commit name owner fresh guard next) rank}
    (position : D.Position point hidden) (choice : Option (PublicationResult (L.Val payload)))
    (history : ∃ history : setup.intendedProtocol.History, history.state =
      some (point.lift (.inr (ProtocolState.entry next
        (commitSuccessor name guard hidden.1 choice))))) :
    D.Position point.afterCommit (point.commitNext choice hidden) where
  reads := position.reads_commit choice
  reachable := by
    obtain ⟨inputs, reached⟩ := position.reachable
    refine ⟨inputs, Config.Step.path_reachable
      (.single ⟨point.event, position.reads.ready _, point.commitAction choice, ?_⟩) reached⟩
    simp only [position.reads.commit_step, position.reads.record_eq]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  history := history

/-- Opening a commitment leads from one position to the next. -/
theorem Position.reveal [Finite Player] {published name : VarId} {owner : Player} {payload : L.Ty}
    {fresh : published ∉ Γ.map Prod.fst} {selected : HasVar Γ name (.commitment owner payload)}
    {unresolved : name ∈ names}
    {next : SourceProgram Player L ((published, .publication payload) :: Γ) (names.erase name)}
    {point : ProgramPoint setup D.profile
      (.reveal published owner name fresh selected unresolved next) rank}
    (position : D.Position point hidden) :
    D.Position point.afterReveal (point.revealNext true hidden) where
  reads := by simpa only [position.reads.record_eq] using position.reads.reveal true
  reachable := by
    obtain ⟨inputs, reached⟩ := position.reachable
    refine ⟨inputs, Config.Step.path_reachable
      (.single ⟨point.event, position.reads.ready _, point.revealAction true, ?_⟩) reached⟩
    simp only [position.reads.reveal_step, position.reads.record_eq]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  history := by
    let _ := Fintype.ofFinite Player
    refine position.history_of_step (.inr (ProtocolState.entry next
      (revealSuccessor published selected hidden.1 true))) ?_
    have active := position.active_view owner
    have opens : revealKernel point.restProfile (hidden.1.view owner) active = PMF.pure true :=
      eq_pure_true_of_false_not_mem
        ((point.disclosing D.disclosing owner).1 rfl (hidden.1.view owner) active)
    change _ ∈ (ProtocolState.behavioralStateStep
      (.reveal published owner name fresh selected unresolved next)
      point.restProfile (.inl hidden.1)).support
    rw [ProtocolState.behavioralStateStep_reveal_entry, dite_eq_right active, opens,
      PMF.pure_map]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl

end Position

namespace Run.At

variable {point : ProgramPoint setup D.profile rest rank} {run : D.Run Γ}

theorem reached (at_ : run.At point) : D.Reached run.members run.execution :=
  ⟨at_.boundary.supported, at_.within⟩

/-- Nobody is disqualified on the ledger. -/
theorem clear (at_ : run.At point) : run.execution.application.config.defaulted = ∅ :=
  (defaulted_eq_of_completionOf_eq (congrArg (fun key => key.2.2) at_.key)).trans
    at_.position.ghost_clear

/-- The ledger stores the values of the program. -/
theorem agrees (at_ : run.At point) :
    point.refs.Agrees run.source.state run.execution.application.config.store := by
  have stores := congrArg (fun key => key.2.1) at_.key
  change run.execution.application.config.store =
    (D.graph.fromSequentialConfig run.ghost).store at stores
  have converted : (D.graph.fromSequentialConfig run.ghost).store = run.ghost.store := by
    funext field
    cases field <;> rfl
  rw [stores, converted]
  intro name cell ref
  exact at_.position.reads.checkpoint.agrees ref

end Run.At

end ClientDeviation

end Vegas
