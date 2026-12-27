module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.State.ObservationEncoding
public import Vegas.Compile.Readout.Prefix
public import Vegas.Source.Protocol.StateKernel
public import Vegas.Compile.Correctness.Distribution
public import Vegas.Compile.State.Step
public import Vegas.Source.Choice.DisclosureSupport
public import Vegas.Source.Choice.DisclosureBehavioral
public import Vegas.Source.Choice.Disclosure
public import Vegas.Source.Protocol.ObservationRecall
public import Vegas.EventGraph.Information.OwnedStep

@[expose] public section

/-! # Points of a program

`Vegas.ProgramPoint` is what is left of a program from some event on, with the way it reads
the compiled graph. It does not depend on a run. `Vegas.ProgramPoint.Reads` says that a
configuration of the program and a configuration of the graph are at this point. Each kind of
instruction moves a point to the next one, and moves both configurations with it.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)

/-- What is left of the program from event `rank` on: its part of the profile, the
commitments and guards that are still open, where each variable is stored in the graph, and how
a state of the rest is a state of the whole. -/
structure ProgramPoint {Γ : SourceCtx Player L} {names : Finset VarId}
    (rest : SourceProgram Player L Γ names) (rank : Nat) : Type where
  restProfile : BehavioralProfile rest
  registry : Registry Γ
  revelations : Revelations Γ
  refs : ContextRefs setup.informationGraph.layout Γ
  embedding : OutputEmbedding (inputLayout setup.context) (outputLayout setup.program) rest
  refsBefore : ContextRefsBefore refs embedding
  aligned : CompiledPolicySuffix setup.program profile rest restProfile refs
    revelations registry embedding refsBefore rank
  covers : refs.CoversPrefix setup.program rank
  admitted : (∀ who, (profile who).Admitted setup.program
      (CommitmentInterface.values setup.program)) →
    ∀ who, (restProfile who).Admitted rest (CommitmentInterface.values rest)
  authentic : (∀ who, (profile who).AuthenticDisclosures setup.program) →
    ∀ who, (restProfile who).AuthenticDisclosures rest
  supports : (∀ who, (profile who).SupportsAuthenticChoices setup.program
      (CommitmentInterface.values setup.program)) →
    ∀ who, (restProfile who).SupportsAuthenticChoices rest (CommitmentInterface.values rest)
  disclosing : (∀ who, Disclosing setup.program (profile who)) →
    ∀ who, Disclosing rest (restProfile who)
  lift : ProtocolState rest → ProtocolState setup.program
  commutes : ∀ [Fintype Player] state,
    ProtocolState.behavioralStateStep setup.program profile (lift state) =
      (ProtocolState.behavioralStateStep rest restProfile state).map lift
  steps : ∀ state joint, ProtocolState.step setup.program (lift state) joint =
    (ProtocolState.step rest state joint).map lift
  injective : Function.Injective lift
  transport : ∀ more store history disqualifications,
    decodeSourcePrefix? setup.program
      (ContextRefs.initial setup.context (outputLayout setup.program)) []
      (Revelations.initial setup.context) (outputRef setup.program) (rank + more)
        store history disqualifications =
    (decodeSourcePrefix? rest refs registry revelations embedding.ref
      more store history disqualifications).map lift

/-- The first point: the whole program. -/
def ProgramPoint.whole : ProgramPoint setup profile setup.program 0 where
  restProfile := profile
  registry := []
  revelations := Revelations.initial setup.context
  refs := ContextRefs.initial setup.context (outputLayout setup.program)
  embedding := outputEmbedding setup.program
  refsBefore := initialRefsBefore setup.program
  aligned := CompiledPolicySuffix.whole setup.program profile
  covers := ContextRefs.initial_coversPrefix setup.program
  admitted := fun admitted => admitted
  authentic := fun authentic => authentic
  supports := fun supported => supported
  disclosing := fun disclosing => disclosing
  lift := id
  commutes := fun state => by simp only [id_eq, PMF.map_id]
  steps := fun state joint => by simp only [id_eq, PMF.map_id]
  injective := Function.injective_id
  transport := fun more store history disqualifications => by
    simp only [Nat.zero_add, Option.map_id_fun]
    rfl

variable {setup profile}

namespace ProgramPoint

variable {Γ : SourceCtx Player L} {names : Finset VarId} {rank : Nat}

section Any

variable {rest : SourceProgram Player L Γ names} (point : ProgramPoint setup profile rest rank)

/-- The graph event of the next instruction. -/
def event (more : 0 < eventCount rest := by simp [eventCount]) :
    setup.informationGraph.EventId :=
  point.embedding.event ⟨0, more⟩

@[simp] theorem event_val (more : 0 < eventCount rest) : (point.event more).val = rank := by
  have atRank := point.aligned.graphSuffix.rankEq ⟨0, more⟩
  rwa [Nat.add_zero] at atRank

theorem eq_event (more : 0 < eventCount rest) {node : setup.informationGraph.EventId}
    (atRank : node.val = rank) : node = point.event more :=
  Fin.ext (atRank.trans (point.event_val more).symm)

include point in
theorem count_eq : rank + eventCount rest = setup.informationGraph.order.eventCount :=
  point.aligned.graphSuffix.countEq

theorem refs_before (more : 0 < eventCount rest) {name cell} (ref : HasVar Γ name cell) :
    FieldBefore (point.event more) (point.refs.get ref).field :=
  point.refsBefore ref ⟨0, more⟩

open Classical in
/-- Record an action and a result for the next instruction. A configuration of the graph in
which the instruction is not due stays as it is. -/
def record (more : 0 < eventCount rest) (action : setup.informationGraph.Action (point.event more))
    (value : (setup.informationGraph.outputLayout (point.event more)).Value)
    (config : setup.informationGraph.Config) : setup.informationGraph.Config :=
  if ready : config.cut.Ready (point.event more) then
    config.complete (point.event more) ready action value else config

/-- A configuration of the program and one of the graph that are both at the point. -/
structure Reads (source : Config Player L Γ) (config : setup.informationGraph.Config) : Prop where
  revelations : @source.revelations = @point.revelations
  registry : source.registry = point.registry
  checkpoint : SourceCheckpoint setup source point.refs rank config

variable {point} {source : Config Player L Γ} {config : setup.informationGraph.Config}

/-- The graph configuration decodes to the state of the program. -/
theorem Reads.decode (reads : point.Reads source config) :
    orderedPrefix? setup rank config =
      some (point.lift (ProtocolState.entry rest source)) := by
  unfold orderedPrefix? decodedPrefix?
  have read := point.transport 0
  simp only [Nat.add_zero] at read
  rw [read, ← reads.registry, ← reads.revelations,
    reads.checkpoint.decode rest point.embedding.ref]
  rfl

theorem Reads.ready (reads : point.Reads source config) (more : 0 < eventCount rest) :
    config.cut.Ready (point.event more) := by
  have ordered := reads.checkpoint.ordered
  rw [← point.event_val more] at ordered
  exact ordered.ready (point.event more).isLt

theorem Reads.record_eq (reads : point.Reads source config) (more : 0 < eventCount rest)
    (action : setup.informationGraph.Action (point.event more))
    (value : (setup.informationGraph.outputLayout (point.event more)).Value) :
    point.record more action value config =
      config.complete (point.event more) (reads.ready more) action value :=
  dite_eq_left (reads.ready more)

/-- The next instruction is the first one that has not happened. -/
theorem Reads.least (reads : point.Reads source config) (more : 0 < eventCount rest)
    (other : setup.informationGraph.EventId) (missing : other ∉ config.cut.completed) :
    (point.event more).val ≤ other.val := by
  rw [point.event_val]
  exact Nat.le_of_not_gt fun lower => missing ((reads.checkpoint.ordered.2 other).mpr lower)

/-- The rest of the compiled program, with the bookkeeping of the run. -/
theorem Reads.aligned (reads : point.Reads source config) :
    CompiledPolicySuffix setup.program profile rest point.restProfile point.refs
      source.revelations source.registry point.embedding point.refsBefore rank := by
  simpa only [reads.revelations, reads.registry] using point.aligned

theorem Reads.disqualified_eq (reads : point.Reads source config) :
    config.disqualified = source.disqualified :=
  congrArg Disqualifications.disqualified reads.checkpoint.disqualifications

end Any

section Sample

variable {name : VarId} {payload : L.Ty} {fresh : name ∉ Γ.map Prod.fst}
  {distribution : L.DistExpr (SourcePublicCtx L Γ) payload}
  {next : SourceProgram Player L ((name, .publicData payload) :: Γ) names}
  (point : ProgramPoint setup profile (.sample name fresh distribution next) rank)

theorem sample_layout :
    setup.informationGraph.outputLayout point.event = .publicData payload := by
  change outputLayout setup.program point.event = _
  simpa [event, outputLayout, eventCount] using
    point.embedding.layout_eq ⟨0, by simp [eventCount]⟩

theorem sample_code :
    cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) point.sample_layout)
      (setup.informationGraph.nodes point.event) =
        .sample payload (compilePublicDist point.refs distribution) := by
  change cast (congrArg (EventGraph.EventCode (graphLayout setup.program)) point.sample_layout)
    ((toInformationGraph setup.program).nodes point.event) = _
  simpa [event, compileRankedNodes] using
    point.aligned.graphSuffix.nodeEq ⟨0, by simp [eventCount]⟩

/-- The trivial action of the event of a random draw. -/
abbrev sampleAction : setup.informationGraph.Action point.event :=
  cast (congrArg EventGraph.EventField.Action point.sample_layout.symm) PUnit.unit

/-- A drawn value, as an output of its event. -/
abbrev sampleValue (value : L.Val payload) :
    (setup.informationGraph.outputLayout point.event).Value :=
  cast (congrArg EventGraph.EventField.Value point.sample_layout.symm) value

theorem sample_actor : setup.informationGraph.actor? point.event = none :=
  (EventGraph.EventCode.actor_cast point.sample_layout _).symm.trans
    (by rw [point.sample_code]; rfl)

theorem sample_decode :
    decodeEventAction setup.program point.event point.sampleAction = none := by
  have lookup := point.aligned.actionEq ⟨0, by simp [eventCount]⟩ point.sampleAction
  simpa [event, point.sample_layout, decodeEventAction] using lookup

theorem eq_sampleAction (action : setup.informationGraph.Action point.event) :
    action = point.sampleAction := by
  have trivial : cast (congrArg EventGraph.EventField.Action point.sample_layout) action =
      PUnit.unit := rfl
  rw [sampleAction, ← trivial]
  simp

/-- Both configurations after a value was drawn. -/
abbrev sampleNext (value : L.Val payload)
    (hidden : Config Player L Γ × setup.informationGraph.Config) :
    Config Player L ((name, .publicData payload) :: Γ) × setup.informationGraph.Config :=
  (sampleSuccessor name hidden.1 value,
    point.record (by simp [eventCount]) point.sampleAction (point.sampleValue value) hidden.2)

/-- The point after a random draw. -/
def afterSample : ProgramPoint setup profile next (rank + 1) where
  restProfile := SourceProgram.afterSample point.restProfile
  registry := point.registry.weaken
  revelations := Revelations.weaken point.revelations
  refs := point.refs.cons ⟨.inr point.event, point.sample_layout⟩
  embedding := point.embedding.tail next (by simp [eventCount]) (fun _ => rfl)
  refsBefore :=
    ContextRefsBefore.tail_cons point.refsBefore next (by simp [eventCount]) (fun _ => rfl) _ rfl
  aligned :=
    point.aligned.sampleTail setup.program profile (_openNames := names) fresh distribution next
        point.restProfile point.refs point.revelations point.registry point.embedding
        point.refsBefore rank
  covers := point.covers.cons setup.program _ point.event rfl (point.event_val _)
  admitted := fun whole who => point.admitted whole who
  authentic := fun whole who => point.authentic whole who
  supports := fun whole who => point.supports whole who
  disclosing := fun whole who => point.disclosing whole who
  lift := point.lift ∘ Sum.inr
  commutes := fun state => by
    rw [Function.comp_apply, point.commutes, ProtocolState.behavioralStateStep_sample_tail,
      PMF.map_comp]
  steps := fun state joint => by
    rw [Function.comp_apply, point.steps]
    change PMF.map point.lift ((ProtocolState.step next state joint).map Sum.inr) = _
    rw [PMF.map_comp]
  injective := point.injective.comp Sum.inr_injective
  transport := fun more store history disqualifications => by
    rw [show rank + 1 + more = rank + (more + 1) by omega, point.transport,
      decodeSourcePrefix?_sample, Option.map_map]
    rfl

variable {point} {source : Config Player L Γ} {config : setup.informationGraph.Config}

theorem Reads.sample (reads : point.Reads source config) (value : L.Val payload) :
    point.afterSample.Reads (sampleSuccessor name source value)
      (config.complete point.event (reads.ready _) point.sampleAction
        (point.sampleValue value)) where
  revelations := by simp only [sampleSuccessor, afterSample, reads.revelations]
  registry := by simp only [sampleSuccessor, afterSample, reads.registry]
  checkpoint := reads.checkpoint.sample (onLedger := config) name point.event (point.event_val _)
    (reads.ready _) point.sample_layout (fun ref => point.refs_before _ ref) point.sample_decode
    value

theorem Reads.sample_step (reads : point.Reads source config) :
    config.step point.event (reads.ready _) point.sampleAction =
      (L.evalDist distribution (sourcePublicEnv source.state)).map fun value =>
        config.complete point.event (reads.ready _) point.sampleAction
          (point.sampleValue value) :=
  Vegas.sample_step config _ (reads.ready _) point.sample_layout point.refs distribution
    point.sample_code source.state reads.checkpoint.agrees

/-- The graph draws the value as the program does, whatever the players do. -/
theorem Reads.run_sample (reads : point.Reads source config)
    (behavior : setup.informationGraph.BehavioralProfile) (count : Nat) :
    setup.informationGraph.runPlan (setup.informationGraph.policyPlan behavior
        setup.informationGraph.canonicalScheduler) (count + 1) config =
      (L.evalDist distribution (sourcePublicEnv source.state)).bind fun value =>
        setup.informationGraph.runPlan (setup.informationGraph.policyPlan behavior
          setup.informationGraph.canonicalScheduler) count
            (point.sampleNext value (source, config)).2 := by
  rw [EventGraph.runPlan_canonical_ownerless behavior count config point.event (reads.ready _)
    (reads.least _) point.sample_actor, point.eq_sampleAction
      (EventGraph.EventCode.actionOfActorNone (setup.informationGraph.nodes point.event)
        point.sample_actor), reads.sample_step, PMF.bind_map]
  simp only [reads.record_eq, Function.comp_def]

end Sample

section Commit

variable {name : VarId} {owner : Player} {payload : L.Ty} {fresh : name ∉ Γ.map Prod.fst}
  {guard : SourceGuard L Γ owner name payload}
  {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ) (insert name names)}
  (point : ProgramPoint setup profile (.commit name owner fresh guard next) rank)

theorem commit_layout :
    setup.informationGraph.outputLayout point.event = .binding owner payload := by
  change outputLayout setup.program point.event = _
  simpa [event, outputLayout, eventCount] using
    point.embedding.layout_eq ⟨0, by simp [eventCount]⟩

theorem commit_code :
    cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) point.commit_layout)
      (setup.informationGraph.nodes point.event) = .bind owner payload := by
  change cast (congrArg (EventGraph.EventCode (graphLayout setup.program)) point.commit_layout)
    ((toInformationGraph setup.program).nodes point.event) = _
  simpa [event, compileRankedNodes] using
    point.aligned.graphSuffix.nodeEq ⟨0, by simp [eventCount]⟩

/-- A choice of the committing player, as an action of its event. -/
abbrev commitAction (choice : Option (PublicationResult (L.Val payload))) :
    setup.informationGraph.Action point.event :=
  cast (congrArg EventGraph.EventField.Action point.commit_layout.symm) choice

/-- A committed value, as an output of its event. -/
abbrev commitValue (result : PublicationResult (L.Val payload)) :
    (setup.informationGraph.outputLayout point.event).Value :=
  cast (congrArg EventGraph.EventField.Value point.commit_layout.symm) result

theorem commit_decode (choice : Option (PublicationResult (L.Val payload))) :
    decodeEventAction setup.program point.event (point.commitAction choice) =
      some (.commit owner name payload choice) := by
  have lookup := point.aligned.actionEq ⟨0, by simp [eventCount]⟩ (point.commitAction choice)
  simpa [event, point.commit_layout, decodeEventAction] using lookup

theorem commit_actor : setup.informationGraph.actor? point.event = some owner := by
  have law := (decodeEventAction_owner setup.program point.event (point.commitAction none)).symm
  rw [eventOwner?_eq_actor] at law
  simpa [point.commit_decode, sourceActionOwner] using law

theorem exists_commitAction (action : setup.informationGraph.Action point.event) :
    ∃ choice, action = point.commitAction choice :=
  ⟨cast (congrArg EventGraph.EventField.Action point.commit_layout) action, by simp⟩

/-- Both configurations after a choice of the committing player. -/
abbrev commitNext (choice : Option (PublicationResult (L.Val payload)))
    (hidden : Config Player L Γ × setup.informationGraph.Config) :
    Config Player L ((name, .commitment owner payload) :: Γ) × setup.informationGraph.Config :=
  (commitSuccessor name guard hidden.1 choice,
    point.record (by simp [eventCount]) (point.commitAction choice)
      (point.commitValue ((commitSuccessor name guard hidden.1 choice).state.get .here)) hidden.2)

/-- The point after a commitment. -/
def afterCommit : ProgramPoint setup profile next (rank + 1) where
  restProfile := SourceProgram.afterCommit point.restProfile
  registry := guard.obligations ++ point.registry.weaken
  revelations := Revelations.weaken point.revelations
  refs := point.refs.cons ⟨.inr point.event, point.commit_layout⟩
  embedding := point.embedding.tail next (by simp [eventCount]) (fun _ => rfl)
  refsBefore :=
    ContextRefsBefore.tail_cons point.refsBefore next (by simp [eventCount]) (fun _ => rfl) _ rfl
  aligned :=
    point.aligned.commitTail setup.program profile fresh guard next point.restProfile point.refs
        point.revelations point.registry point.embedding point.refsBefore rank
  covers := point.covers.cons setup.program _ point.event rfl (point.event_val _)
  admitted := fun whole who => (point.admitted whole who).2
  authentic := fun whole who => point.authentic whole who
  supports := fun whole who => (point.supports whole who).2
  disclosing := fun whole who => point.disclosing whole who
  lift := point.lift ∘ Sum.inr
  commutes := fun state => by
    rw [Function.comp_apply, point.commutes, ProtocolState.behavioralStateStep_commit_tail,
      PMF.map_comp]
  steps := fun state joint => by
    rw [Function.comp_apply, point.steps]
    change PMF.map point.lift ((ProtocolState.step next state joint).map Sum.inr) = _
    rw [PMF.map_comp]
  injective := point.injective.comp Sum.inr_injective
  transport := fun more store history disqualifications => by
    rw [show rank + 1 + more = rank + (more + 1) by omega, point.transport,
      decodeSourcePrefix?_commit, Option.map_map]
    rfl

variable {point} {source : Config Player L Γ} {config : setup.informationGraph.Config}

theorem Reads.commit (reads : point.Reads source config)
    (choice : Option (PublicationResult (L.Val payload))) :
    point.afterCommit.Reads (commitSuccessor name guard source choice)
      (config.complete point.event (reads.ready _) (point.commitAction choice)
        (point.commitValue ((commitSuccessor name guard source choice).state.get .here))) where
  revelations := by simp only [commitSuccessor, afterCommit, reads.revelations]
  registry := by simp only [commitSuccessor, afterCommit, reads.registry]
  checkpoint := reads.checkpoint.commit (onLedger := config) name guard point.event
    (point.event_val _) (reads.ready _) point.commit_layout (fun ref => point.refs_before _ ref)
    choice (point.commit_decode choice)

theorem Reads.commit_step (reads : point.Reads source config)
    (choice : Option (PublicationResult (L.Val payload))) :
    config.step point.event (reads.ready _) (point.commitAction choice) =
      PMF.pure (config.complete point.event (reads.ready _) (point.commitAction choice)
        (point.commitValue ((commitSuccessor name guard source choice).state.get .here))) := by
  simpa only [reads.disqualified_eq, commitSuccessor, Env.get, Env.cons] using
    Vegas.commit_step config _ (reads.ready _) point.commit_layout point.commit_code choice

/-- The compiled profile chooses the committed value as the program's profile does. -/
theorem Reads.commit_distribution (reads : point.Reads source config)
    (active : owner ∉ source.disqualified) :
    EventGraph.actionDistribution (compileEventProfile setup.program profile) config point.event =
      (commitKernel point.restProfile (source.view owner) active).map point.commitAction := by
  rw [EventGraph.actionDistribution_of_actor _ config point.commit_actor,
    dite_eq_right (reads.disqualified_eq.symm ▸ active)]
  exact eq_map_cast_of_cast_eq (congrArg EventGraph.EventField.Action point.commit_layout) _ _
    (commit_head_policy_eq setup.program profile next point.restProfile
      point.refs point.revelations point.registry point.embedding point.refsBefore rank
      point.aligned config source.state reads.checkpoint.agrees source.history
      reads.checkpoint.history source.disqualifications reads.checkpoint.disqualifications active
      point.commit_actor)

/-- The graph commits what the program commits, when the choice has the law `choice`. -/
theorem Reads.run_commit (reads : point.Reads source config)
    (behavior : setup.informationGraph.BehavioralProfile) (count : Nat)
    {choice : PMF (Option (PublicationResult (L.Val payload)))}
    (chosen : EventGraph.actionDistribution behavior config point.event =
      choice.map point.commitAction) :
    setup.informationGraph.runPlan (setup.informationGraph.policyPlan behavior
        setup.informationGraph.canonicalScheduler) (count + 1) config =
      choice.bind fun selected =>
        setup.informationGraph.runPlan (setup.informationGraph.policyPlan behavior
          setup.informationGraph.canonicalScheduler) count
            (point.commitNext selected (source, config)).2 := by
  have ready := reads.ready (by simp [eventCount])
  rw [EventGraph.runPlan_canonical_succ behavior count config ready.not_terminal point.event ready
    (fun other enabled => reads.least (by simp [eventCount]) other enabled.1),
    EventGraph.eventStep, chosen, PMF.bind_map, PMF.bind_bind]
  apply bind_congr_on_support _
  intro selected _
  rw [Function.comp_apply, reads.commit_step, PMF.pure_bind]
  simp only [reads.record_eq]

/-- A player that is not disqualified commits to what it chose. -/
theorem Reads.commitNext_some (reads : point.Reads source config)
    (active : owner ∉ source.disqualified) (result : PublicationResult (L.Val payload)) :
    (point.commitNext (some result) (source, config)).2 =
      config.complete point.event (reads.ready _) (point.commitAction (some result))
        (point.commitValue result) := by
  simp only [reads.record_eq, commitSuccessor, active, ite_false, Env.get, Env.cons,
    Option.getD_some]

variable (point) in
/-- Whatever way of choosing a value from what the player sees in the program is also a policy
of the player in the graph. -/
theorem exists_commit_policy
    (choose : DecisionView owner Γ → PMF (Option (PublicationResult (L.Val payload))))
    (reference : setup.informationGraph.BehavioralProfile) :
    ∃ head : setup.informationGraph.BehavioralPolicy owner, ∀ source config,
      point.Reads source config → owner ∉ source.disqualified →
        EventGraph.actionDistribution (Function.update reference owner head) config point.event =
          (choose (source.view owner)).map point.commitAction := by
  let chosen : BehavioralPolicy owner (.commit name owner fresh guard next) :=
    ((fun _ view _ => choose view), (point.restProfile owner).2)
  let atEvent := fun (_actor : setup.informationGraph.actor? point.event = some owner)
      (observation : setup.informationGraph.PlayerObservation owner)
      (_active : owner ∉ observation.disqualified) =>
    (compilePolicyTable (.commit name owner fresh guard next) point.refs point.embedding.ref owner
      chosen ⟨0, by simp [eventCount]⟩ observation.store observation.disqualifications
      (decodeCompletions setup.program observation.ownActions)).map point.commitAction
  refine ⟨Function.update (reference owner) point.event atEvent, ?_⟩
  intro source config reads active
  have decoded := decodeObservation?_playerStore_eq_some
    (graph := setup.informationGraph) point.refs owner source.state config.store
    reads.checkpoint.agrees
  have history : decodeCompletions setup.program
      (setup.informationGraph.playerObserve owner config).ownActions = source.history owner :=
    congrFun reads.checkpoint.history owner
  have active' : owner ∉ config.disqualified := reads.disqualified_eq.symm ▸ active
  rw [EventGraph.actionDistribution_of_actor _ _ point.commit_actor, dite_eq_right active',
    Function.update_self]
  simp only [Function.update_self]
  change (compilePolicyTable (.commit name owner fresh guard next) point.refs point.embedding.ref
    owner chosen ⟨0, _⟩ (setup.informationGraph.playerStore owner config.store)
      config.disqualifications
    (decodeCompletions setup.program
      (setup.informationGraph.playerObserve owner config).ownActions)).map _ = _
  rw [history, reads.checkpoint.disqualifications, compilePolicyTable_commit_of_decode point.refs
    point.embedding.ref chosen rfl _ source.disqualifications active (source.history owner)
    (sourceObserve owner source.state) decoded]
  rfl

end Commit

section Reveal

variable {published name : VarId} {owner : Player} {payload : L.Ty}
  {fresh : published ∉ Γ.map Prod.fst} {selected : HasVar Γ name (.commitment owner payload)}
  {unresolved : name ∈ names}
  {next : SourceProgram Player L ((published, .publication payload) :: Γ) (names.erase name)}
  (point : ProgramPoint setup profile
    (.reveal published owner name fresh selected unresolved next) rank)

theorem reveal_layout :
    setup.informationGraph.outputLayout point.event = .publication payload := by
  change outputLayout setup.program point.event = _
  simpa [event, outputLayout, eventCount] using
    point.embedding.layout_eq ⟨0, by simp [eventCount]⟩

theorem reveal_code :
    cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) point.reveal_layout)
      (setup.informationGraph.nodes point.event) = .resolve owner payload (point.refs.get selected)
        (compileChecks (published := published) point.refs point.registry point.revelations
          selected) := by
  change cast (congrArg (EventGraph.EventCode (graphLayout setup.program)) point.reveal_layout)
    ((toInformationGraph setup.program).nodes point.event) = _
  simpa [event, compileRankedNodes] using
    point.aligned.graphSuffix.nodeEq ⟨0, by simp [eventCount]⟩

/-- Opening the commitment or keeping it closed, as an action of the reveal. -/
abbrev revealAction (disclose : Bool) : setup.informationGraph.Action point.event :=
  cast (congrArg EventGraph.EventField.Action point.reveal_layout.symm) disclose

/-- A published result, as an output of the reveal. -/
abbrev revealValue (result : PublicationResult (L.Val payload)) :
    (setup.informationGraph.outputLayout point.event).Value :=
  cast (congrArg EventGraph.EventField.Value point.reveal_layout.symm) result

theorem reveal_decode (disclose : Bool) :
    decodeEventAction setup.program point.event (point.revealAction disclose) =
      some (.reveal owner name disclose) := by
  have lookup := point.aligned.actionEq ⟨0, by simp [eventCount]⟩ (point.revealAction disclose)
  simpa [event, point.reveal_layout, decodeEventAction] using lookup

theorem reveal_actor : setup.informationGraph.actor? point.event = some owner := by
  have law := (decodeEventAction_owner setup.program point.event (point.revealAction true)).symm
  rw [eventOwner?_eq_actor] at law
  simpa [point.reveal_decode, sourceActionOwner] using law

theorem exists_revealAction (action : setup.informationGraph.Action point.event) :
    ∃ disclose, action = point.revealAction disclose :=
  ⟨cast (congrArg EventGraph.EventField.Action point.reveal_layout) action, by simp⟩

/-- Both configurations after the owner opened the commitment or kept it closed. -/
abbrev revealNext (disclose : Bool)
    (hidden : Config Player L Γ × setup.informationGraph.Config) :
    Config Player L ((published, .publication payload) :: Γ) × setup.informationGraph.Config :=
  (revealSuccessor published selected hidden.1 disclose,
    point.record (by simp [eventCount]) (point.revealAction disclose)
      (point.revealValue (disclosureResult published selected hidden.1 disclose)) hidden.2)

/-- The point after a reveal. -/
def afterReveal : ProgramPoint setup profile next (rank + 1) where
  restProfile := SourceProgram.afterReveal point.restProfile
  registry := point.registry.weaken
  revelations := Revelations.reveal (published := published) point.revelations selected
  refs := point.refs.cons ⟨.inr point.event, point.reveal_layout⟩
  embedding := point.embedding.tail next (by simp [eventCount]) (fun _ => rfl)
  refsBefore :=
    ContextRefsBefore.tail_cons point.refsBefore next (by simp [eventCount]) (fun _ => rfl) _ rfl
  aligned :=
    point.aligned.revealTail setup.program profile fresh selected unresolved next
        point.restProfile point.refs point.revelations point.registry point.embedding
        point.refsBefore rank
  covers := point.covers.cons setup.program _ point.event rfl (point.event_val _)
  admitted := fun whole who => point.admitted whole who
  authentic := fun whole who => (point.authentic whole who).2
  supports := fun whole who => (point.supports whole who).2
  disclosing := fun whole who => (point.disclosing whole who).2
  lift := point.lift ∘ Sum.inr
  commutes := fun state => by
    rw [Function.comp_apply, point.commutes, ProtocolState.behavioralStateStep_reveal_tail,
      PMF.map_comp]
  steps := fun state joint => by
    rw [Function.comp_apply, point.steps]
    change PMF.map point.lift ((ProtocolState.step next state joint).map Sum.inr) = _
    rw [PMF.map_comp]
  injective := point.injective.comp Sum.inr_injective
  transport := fun more store history disqualifications => by
    rw [show rank + 1 + more = rank + (more + 1) by omega, point.transport,
      decodeSourcePrefix?_reveal, Option.map_map]
    rfl

variable {point} {source : Config Player L Γ} {config : setup.informationGraph.Config}

theorem Reads.reveal (reads : point.Reads source config) (disclose : Bool) :
    point.afterReveal.Reads (revealSuccessor published selected source disclose)
      (config.complete point.event (reads.ready _) (point.revealAction disclose)
        (point.revealValue (disclosureResult published selected source disclose))) where
  revelations := by simp only [revealSuccessor, afterReveal, reads.revelations]
  registry := by simp only [revealSuccessor, afterReveal, reads.registry]
  checkpoint := reads.checkpoint.reveal (onLedger := config) published selected point.event
    (point.event_val _) (reads.ready _) point.reveal_layout (fun ref => point.refs_before _ ref)
    disclose (point.reveal_decode disclose)

theorem Reads.reveal_step (reads : point.Reads source config) (disclose : Bool) :
    config.step point.event (reads.ready _) (point.revealAction disclose) =
      PMF.pure (config.complete point.event (reads.ready _) (point.revealAction disclose)
        (point.revealValue (disclosureResult published selected source disclose))) := by
  have code := point.reveal_code
  rw [← reads.registry, ← reads.revelations] at code
  simpa only [reads.disqualified_eq, disclosureResult, revealSuccessor, Env.get, Env.cons] using
    Vegas.reveal_step config _ (reads.ready _) point.reveal_layout point.refs source.revelations
      source.registry selected code source.state reads.checkpoint.agrees disclose

/-- A disqualified player opens nothing. -/
theorem Reads.reveal_distribution_of_disqualified (reads : point.Reads source config)
    (inactive : owner ∈ source.disqualified) :
    EventGraph.actionDistribution (compileEventProfile setup.program profile) config point.event =
      PMF.pure (point.revealAction false) := by
  rw [EventGraph.actionDistribution_of_actor _ config point.reveal_actor,
    dite_eq_left (reads.disqualified_eq.symm ▸ inactive)]
  exact congrArg PMF.pure (EventGraph.EventCode.failureAction_eq_cast point.reveal_layout
    _ _ point.reveal_code owner point.reveal_actor rfl)

/-- The compiled profile opens the commitment as the program's profile does. -/
theorem Reads.reveal_distribution (reads : point.Reads source config)
    (active : owner ∉ source.disqualified) :
    EventGraph.actionDistribution (compileEventProfile setup.program profile) config point.event =
      (revealKernel point.restProfile (source.view owner) active).map point.revealAction := by
  rw [EventGraph.actionDistribution_of_actor _ config point.reveal_actor,
    dite_eq_right (reads.disqualified_eq.symm ▸ active)]
  exact eq_map_cast_of_cast_eq (congrArg EventGraph.EventField.Action point.reveal_layout) _ _
    (reveal_head_policy_eq setup.program profile selected unresolved next point.restProfile
      point.refs point.revelations point.registry point.embedding point.refsBefore rank
      point.aligned config source.state reads.checkpoint.agrees source.history
      reads.checkpoint.history source.disqualifications reads.checkpoint.disqualifications active
      point.reveal_actor)

end Reveal

end ProgramPoint

end Vegas
