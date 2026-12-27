module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.PrescribedProfile
public import Vegas.EventGraph.Prefix.BindingChain
public import Vegas.EventGraph.Prefix.Deviation
public import Vegas.EventGraph.Canonical.RunKey
public import Vegas.Ledger.Concurrent.BindingRun
public import Vegas.Game.Concurrent.Deviation.Boundary
public import Vegas.Ledger.View.Round

@[expose] public section

/-! # Runs inside a run of commitments

The ledger takes the commitments of a run in any order, while the program makes them one after
the other. What the other clients commit does not depend on what happens during the run, so the
comparison draws their commitments before it starts, as a table. It then goes through the
commitments in the order of the program. At each one, the program either copies the value from
the table or waits until the ledger has the commitment of the deviating client.

`Vegas.ClientDeviation.CommittingRun` is a run of the ledger in the middle of this, and
`Vegas.ClientDeviation.BoundedWithin` is the comparison from there on.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraph Ledger Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Runs with the same results still have the same results after one more commitment. -/
private theorem exists_path_commit {graph : EventGraph Player L}
    (origin onLedger : graph.Config) (source : graph.sequentialize.Config)
    (path : Relation.ReflTransGen Config.Step origin onLedger)
    (same : runKey onLedger = runKey (graph.fromSequentialConfig source))
    (clear : source.disqualified = ∅) (event : graph.EventId) (ready : source.cut.Ready event)
    (owner : Player) (payload : L.Ty)
    (binding : graph.outputLayout event = .binding owner payload)
    (result : PublicationResult (L.Val payload)) :
    ∃ next : graph.Config, Relation.ReflTransGen Config.Step origin next ∧
      runKey next = runKey (graph.fromSequentialConfig (source.complete event ready
        (cast (congrArg EventField.Action binding.symm) (some result))
        (cast (congrArg EventField.Value binding.symm) result))) := by
  have liftedReady : (graph.fromSequentialConfig source).cut.Ready event := by
    refine ⟨ready.1, ?_⟩
    intro prior predecessor
    exact ready.2 ((EventOrder.sequential.mem_predecessors prior event).mpr
      (graph.order.predecessor_lt predecessor))
  have cuts : onLedger.cut = (graph.fromSequentialConfig source).cut := congrArg Prod.fst same
  have ledgerReady : onLedger.cut.Ready event := cuts.symm ▸ liftedReady
  have ledgerClear : onLedger.disqualified = ∅ :=
    (disqualified_eq_of_runKey_eq same).trans
      ((graph.fromSequentialConfig_disqualified source).trans clear)
  have active : owner ∉ onLedger.disqualified := by rw [ledgerClear]; simp
  have code : cast (congrArg (EventCode graph.layout) binding) (graph.nodes event) =
      .bind owner payload :=
    EventCode.cast_eq_bind _ binding
  let action := cast (congrArg EventField.Action binding.symm) (some result)
  let value := cast (congrArg EventField.Value binding.symm) result
  have step : onLedger.step event ledgerReady action =
      PMF.pure (onLedger.complete event ledgerReady action value) := by
    rw [onLedger.step_eq_map_of_code event ledgerReady binding (.bind owner payload) code
      (some result) (PMF.pure result) (by
        simp only [EventCode.effectiveAction, EventCode.actor, ite_eq_right active,
          EventCode.eval?, Option.getD_some]), PMF.pure_map]
  refine ⟨onLedger.complete event ledgerReady action value,
    path.tail ⟨event, ledgerReady, action, ?_⟩,
    runKey_complete_congr same event ledgerReady liftedReady action value⟩
  rw [step]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  (D : ClientDeviation setup Parameter)

/-- What everybody but the deviating client sees of a state of the program. -/
abbrev others (config : setup.programOrderGraph.Config) :=
  bindingObservers (graph := setup.programOrderGraph) D.deviator config

/-- The players of the program, except that the one at the position of the deviating client
commits failures. -/
abbrev passive : setup.programOrderGraph.BehavioralProfile :=
  setup.programOrderGraph.prefixProfile (Function.update D.reference D.deviator
    (submittedFailurePolicy (graph := setup.programOrderGraph) D.deviator))

theorem passive_submits : setup.programOrderGraph.SubmitsBindings D.passive :=
  EventGraph.SubmitsBindings.prefix (EventGraph.SubmitsBindings.update setup.programOrderGraph
    (setup.programOrderGraph.submitsBindings_submitProfile _) D.deviator _
    (setup.programOrderGraph.policySubmitsBindings_submitPolicy D.deviator _))

/-- Draw the next `count` commitments of the other players. -/
abbrev drawTable (count : Nat) (config : setup.programOrderGraph.Config) :
    PMF setup.programOrderGraph.Config :=
  setup.programOrderGraph.runPlan (setup.programOrderGraph.policyPlan D.passive
    setup.programOrderGraph.canonicalScheduler) count config

/-- A run of the ledger during a run of commitments. The other clients take their commitments
from the `table`, and the ledger was in the state `anchor` when the commitments began. -/
structure CommittingRun (Γ : SourceCtx Player L) extends D.Run Γ where
  table : setup.programOrderGraph.Config
  anchor : D.app.Execution

variable {D} {Γ : SourceCtx Player L} {names : Finset VarId} {rest : SourceProgram Player L Γ names}
  {rank start finish : Nat}

/-- The program is at the point, which lies in the run of commitments from `start` to `finish`.
The ledger already has the commitments of the deviating client from before the point and none of
its later ones. The other clients' commitments may or may not have reached the ledger. -/
structure CommittingRun.At (run : D.CommittingRun Γ)
    (point : ProgramPoint setup D.profile rest rank) (start finish : Nat) : Prop where
  position : D.Position point run.hidden
  submits : D.graph.SubmitsBindings run.members
  future : ∀ owner node actor observation active, finish ≤ node.val →
    run.members owner node actor observation active =
      D.reference owner node actor observation active
  fixed : CommitsFrom (graph := setup.programOrderGraph) run.members (· ≠ D.deviator) start finish
    run.table
  began : PrefixBoundary (ledgerInitialDistribution setup D.deps) D.builder
    (D.players run.members) start run.anchor
  advanced : D.app.Leads D.builder (D.players run.members) D.horizon run.anchor run.execution
  clear : run.execution.application.config.disqualified = ∅
  inside : run.execution.application.config.cut.Within start finish
  untouched : ∀ node : D.graph.EventId, finish ≤ node.val →
    Untouched node run.execution
  replay : ∃ onLedger : D.graph.Config,
    Relation.ReflTransGen Config.Step run.anchor.application.config onLedger ∧
      runKey onLedger = runKey (D.graph.fromSequentialConfig run.ghost)
  own : ∀ node : D.graph.EventId, node.val < rank → D.graph.actor? node = some D.deviator →
    completionOf run.execution.application.config node =
      completionOf (D.graph.fromSequentialConfig run.ghost) node
  pending : ∀ node : D.graph.EventId, rank ≤ node.val → node.val < finish →
    D.graph.actor? node = some D.deviator →
      node ∉ run.execution.application.config.cut.completed

/-- The table holds the next `count` commitments of the other players, and the traffic of the
deviating client depends on neither the table nor what is hidden from it in the program. -/
def TrafficFromTable (count : Nat) (prior : PMF (D.CommittingRun Γ)) : Prop :=
  ∃ noise : DecisionView D.deviator Γ → PMF _,
    prior.map (fun run => (run.hidden, D.others run.table, D.traffic run.execution)) =
      (prior.map fun run => run.hidden).bind fun hidden =>
        (D.drawTable count hidden.2).bind fun table =>
          (noise (hidden.1.view D.deviator)).map fun observed => (hidden, D.others table, observed)

/-- The comparison from a point in the run of commitments from `start` to `finish`. -/
def BoundedWithin (D : ClientDeviation setup Parameter)
    (point : ProgramPoint setup D.profile rest rank) (start finish : Nat) : Prop :=
  ∀ prior : PMF (D.CommittingRun Γ), (∀ run ∈ prior.support, run.At point start finish) →
    TrafficFromTable (finish - rank) prior →
      ∃ policy : setup.programOrderGraph.BehavioralPolicy D.deviator,
        expect (prior.bind fun run => run.finish) D.ledgerPayoff ≤
          expect (prior.bind fun run => D.play policy (eventCount rest) run.ghost)
            D.programPayoff

section Commit

variable {name : VarId} {owner : Player} {payload : L.Ty} {fresh : name ∉ Γ.map Prod.fst}
  {guard : SourceGuard L Γ owner name payload}
  {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ) (insert name names)}
  {point : ProgramPoint setup D.profile (.commit name owner fresh guard next) rank}
  {hidden : Config Player L Γ × setup.programOrderGraph.Config}

/-- What a player of the program commits at a position. -/
theorem Position.commit_distribution (position : D.Position point hidden)
    (behavior : setup.programOrderGraph.BehavioralProfile)
    (same : behavior owner = setup.programOrderGraph.prefixProfile D.reference owner) :
    actionDistribution behavior hidden.2 point.event =
      (commitKernel point.restProfile (hidden.1.view owner) (position.active_view owner)).map
        point.commitAction := by
  have active : owner ∉ hidden.2.disqualified := position.reads.disqualified_eq ▸ position.active
      owner
  have ordered : hidden.2.cut.IsPrefix (point.event (by simp [eventCount])).val := by
    rw [point.event_val]
    exact position.reads.checkpoint.ordered
  obtain ⟨inputs, reached⟩ := position.reachable
  have observed : setup.programOrderGraph.prefixObservation owner point.event
      (setup.programOrderGraph.playerObserve owner hidden.2) =
        setup.programOrderGraph.playerObserve owner hidden.2 :=
    (prefixObservation_playerObserve_of_prefix owner point.event hidden.2 ordered
      (Config.NoBindingDisqualifications.of_clear position.ghost_clear)).trans
      (setup.programOrderGraph.normalizeObservation_playerObserve_of_rankOrdered owner hidden.2
        (rankSort_history_of_reachable setup.programOrderGraph_total reached))
  have atObservation (policy : setup.programOrderGraph.BehavioralPolicy owner)
      (left right : setup.programOrderGraph.PlayerObservation owner) (equal : left = right)
      (leftActive : owner ∉ left.disqualified) (rightActive : owner ∉ right.disqualified) :
      policy point.event point.commit_actor left leftActive =
        policy point.event point.commit_actor right rightActive := by
    cases equal
    rfl
  have compiled := position.reads.commit_distribution (position.active owner)
  rw [actionDistribution_of_actor _ _ point.commit_actor, dite_eq_right active] at compiled ⊢
  rw [same]
  refine (atObservation (D.reference owner) _ _ observed _ active).trans ?_
  exact (compileEventPolicy_submit_eq_of_prefix setup.program owner (D.profile owner)
    (D.submits owner) point.event hidden.2 ordered point.commit_actor active).trans compiled

/-- The graph records a commitment at its event. -/
theorem Position.completion_commit (position : D.Position point hidden)
    (result : PublicationResult (L.Val payload)) :
    completionOf (D.graph.fromSequentialConfig (point.commitNext (some result) hidden).2)
        point.event =
      some (EventGraph.completion D.graph point.event (some (point.commitAction (some result)))
        (point.commitValue result)) := by
  have active : owner ∉ hidden.2.disqualified := position.reads.disqualified_eq ▸ position.active
      owner
  have lifted (config : setup.programOrderGraph.Config) :
      completionOf (D.graph.fromSequentialConfig config) point.event =
        completionOf (graph := setup.programOrderGraph) config point.event := rfl
  rw [position.reads.commitNext_some (position.active owner), lifted, completionOf_complete,
    Function.update_self,
    hidden.2.actualDecision_of_active point.event owner point.commit_actor active]
  rfl

/-- A commitment leaves the other events as they are. -/
theorem Position.completion_commit_of_ne (position : D.Position point hidden)
    (result : PublicationResult (L.Val payload)) {node : D.graph.EventId}
    (other : node ≠ point.event) :
    completionOf (D.graph.fromSequentialConfig (point.commitNext (some result) hidden).2) node =
      completionOf (D.graph.fromSequentialConfig hidden.2) node := by
  have lifted (config : setup.programOrderGraph.Config) :
      completionOf (D.graph.fromSequentialConfig config) node =
        completionOf (graph := setup.programOrderGraph) config node := rfl
  rw [position.reads.commitNext_some (position.active owner), lifted, completionOf_complete,
    Function.update_of_ne other]
  rfl

theorem Position.replay_commit (position : D.Position point hidden)
    (result : PublicationResult (L.Val payload)) {origin : D.graph.Config}
    (replay : ∃ onLedger : D.graph.Config, Relation.ReflTransGen Config.Step origin onLedger ∧
      runKey onLedger = runKey (D.graph.fromSequentialConfig hidden.2)) :
    ∃ onLedger : D.graph.Config, Relation.ReflTransGen Config.Step origin onLedger ∧
      runKey onLedger = runKey (D.graph.fromSequentialConfig
        (point.commitNext (some result) hidden).2) := by
  obtain ⟨onLedger, path, key⟩ := replay
  rw [position.reads.commitNext_some (position.active owner)]
  exact exists_path_commit (graph := D.graph) origin onLedger hidden.2 path key position.ghost_clear
    point.event (position.reads.ready _) owner payload point.commit_layout result

end Commit

namespace CommittingRun

variable {point : ProgramPoint setup D.profile rest rank} {run : D.CommittingRun Γ}

theorem At.anchored (at_ : run.At point start finish) : D.Reached run.members run.anchor := by
  obtain ⟨enough, used, counted⟩ := at_.advanced
  have length := D.app.runRounds_environmentRecall_length D.builder (D.players run.members) used
    run.anchor run.execution counted
  exact ⟨at_.began.supported, by omega⟩

theorem At.reached (at_ : run.At point start finish) :
    D.Reached run.members run.execution := by
  obtain ⟨enough, used, counted⟩ := at_.advanced
  refine ⟨?_, enough⟩
  rw [D.app.runRounds_environmentRecall_length D.builder (D.players run.members) used run.anchor
    run.execution counted]
  exact D.app.roundsFrom_runRounds D.builder (D.players run.members)
    (ledgerInitialDistribution setup D.deps) _ used run.anchor run.execution at_.began.supported
    counted

theorem At.path (at_ : run.At point start finish) :
    Relation.ReflTransGen Config.Step run.anchor.application.config
      run.execution.application.config := by
  obtain ⟨_, used, counted⟩ := at_.advanced
  exact reactive_runRounds_graph_steps D.deadlines D.leaks D.builder (D.players run.members)
    used run.anchor run.execution counted

theorem At.honest (at_ : run.At point start finish) :
    HonestPrefix (deadlines := D.deadlines) (leaks := D.leaks)
      (setup.initialDistribution.map setup.eventInputs) D.horizon D.builder D.bound
      (· ≠ D.deviator) start run.anchor :=
  at_.began.honest D.relaxed.actorSerial (fun _ other => D.players_of_ne run.members other)
    at_.anchored.within

/-- Whatever the other clients see, they commit what the table says. The ledger can have the
commitments of any table that looks the same to these clients. -/
theorem At.commitsFrom (at_ : run.At point start finish) {table : setup.programOrderGraph.Config}
    (same : D.others run.table = D.others table) {onLedger : D.graph.Config}
    (key : runKey onLedger = runKey (D.graph.fromSequentialConfig table)) :
    CommitsFrom (effectiveOpening (D.graph.prefixProfile run.members)) (· ≠ D.deviator)
      start finish onLedger := by
  refine CommitsFrom.effectiveOpening (CommitsFrom.prefix
    fun node lower upper owner payload binding other => ?_)
  obtain ⟨result, constant, committed⟩ :=
    at_.fixed.of_bindingObservers same node lower upper owner payload binding other
  have lifted : (D.graph.fromSequentialConfig table).Committed binding result :=
    ⟨committed.record, committed.output⟩
  exact ⟨result, constant, lifted.congr (congrArg Prod.snd key).symm⟩

/-- During the run, the deviating client learns nothing about the other commitments: the same
traffic so far means the same law of the traffic at the end of a phase. -/
theorem runUntil_traffic_congr (commits : CommitRun D.graph start finish)
    {left right : D.CommittingRun Γ} (atLeft : left.At point start finish)
    (atRight : right.At point start finish)
    (same : D.traffic left.execution = D.traffic right.execution)
    (stop : D.app.Execution → Prop) [DecidablePred stop]
    (done : ∀ current : D.app.Execution, BlockDone finish current.application.config →
      stop current)
    (determined : ∀ first second : D.app.Execution,
      first.application.config.cut = second.application.config.cut → (stop first ↔ stop second)) :
    (left.runUntil stop).map D.traffic = (right.runUntil stop).map D.traffic := by
  have shaped := commits.shaped D.relaxed
  have keeps (members : D.graph.BehavioralProfile) (current : D.app.Execution)
      (inside : current.application.config.cut.Within start finish ∨ stop current)
      (running : ¬ stop current) (next : D.app.Execution)
      (moved : next ∈ (D.app.round D.builder (D.players members) current).support) :
      next.application.config.cut.Within start finish ∨ stop next := by
    by_cases unfinished : BlockDone finish next.application.config
    · exact Or.inr (done next unfinished)
    · exact Or.inl ((inside.resolve_right running).path shaped (reactive_round_graph_steps
        D.deadlines D.leaks D.builder (D.players members) current next moved) unfinished)
  have shows {members : D.graph.BehavioralProfile} (submits : D.graph.SubmitsBindings members)
      {current : D.app.Execution}
      (history : HonestHistory (deadlines := D.deadlines) (leaks := D.leaks)
        (setup.initialDistribution.map setup.eventInputs) D.horizon D.builder D.bound
        (· ≠ D.deviator) current)
      {event : D.graph.EventId} {owner : Player} {payload : L.Ty}
      (outputEq : D.graph.outputLayout event = .binding owner payload)
      (actor : D.graph.actor? event = some owner)
      (ready : current.application.config.cut.Ready event) :
      (actionDistribution (effectiveOpening (D.graph.prefixProfile members))
        current.application.config event).map
          (shownAction current.application.config.store event) = PMF.pure (some none) := by
    obtain ⟨trace⟩ := history.trace
    exact actionDistribution_map_shownAction_of_submits
      (EventGraph.SubmitsBindings.prefix submits).effectiveOpening _ outputEq
      (current.application.active_of_ready_owned
        (legalFacts D.deadlines D.leaks _ D.horizon D.builder _ trace).quiescent ready actor) _
  refine runUntilHorizon_traffic_congr D.relaxed.actorSerial D.builder D.bound D.turns _ _
    D.deviator D.deviation stop
    (fun first second equal => determined first second
      (cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) equal)))
    (fun current => current.application.config.cut.Within start finish ∨ stop current)
    (fun current => current.application.config.cut.Within start finish ∨ stop current)
    (fun current _ _ => keeps left.members current) (fun current _ _ => keeps right.members current)
    (fun first second firstHistory secondHistory inside _ equal running => ?_)
    atLeft.reached.history atRight.reached.history (Or.inl atLeft.inside) (Or.inl atRight.inside)
    same
  have binding (event : D.graph.EventId) (owner : Player)
      (actor : D.graph.actor? event = some owner)
      (ready : first.application.config.cut.Ready event) :
      ∃ payload, D.graph.outputLayout event = .binding owner payload := by
    obtain ⟨lower, upper⟩ := shaped _ (inside.resolve_right running)
      (fun complete => running (done first complete)) event ready
    obtain ⟨binder, payload, outputEq⟩ := commits.bindings event lower upper
    obtain rfl : binder = owner := Option.some.inj
      ((EventCode.actor_eq_of_binding (D.graph.nodes event) outputEq).symm.trans actor)
    exact ⟨payload, outputEq⟩
  constructor
  · intro event owner actor _ ready
    obtain ⟨payload, outputEq⟩ := binding event owner actor ready
    exact (shows atLeft.submits firstHistory outputEq actor ready).trans
      (shows atRight.submits secondHistory outputEq actor
        (cut_eq_of_publicView_eq (congrArg (fun value => value.2.2.2.2.2) equal) ▸ ready)).symm
  · intro event owner actor _ ready _ action
    obtain ⟨payload, outputEq⟩ := binding event owner actor ready
    exact shownAction_congr_of_binding outputEq _ _ action

end CommittingRun

end ClientDeviation

end Vegas
