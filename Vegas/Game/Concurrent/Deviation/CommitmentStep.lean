module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Math.Probability.ObservedChoice
public import Vegas.EventGraph.Canonical.PolicyPatch
public import Vegas.Game.Ledger.BindingObservation
public import Vegas.Game.Program.IntendedPreservation
public import Vegas.Game.Ledger.BindingRecord
public import Vegas.Game.Concurrent.Deviation.Commitments

@[expose] public section

/-! # The comparison at one commitment

A commitment of another player takes its value from the table, and the ledger does not move. At
a commitment of the deviating client the ledger runs until it has it. The program's player at
that position then draws the same value, which is possible because the client has seen nothing
more than this player sees.
-/

noncomputable section

namespace Vegas

open SourceProgram SourceProgram.Setup EventGraph Ledger Interaction
  GameTheory.Math.Probability GameTheory.Protocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- If a move of one player leaves it owing no failure, then intended moves reach the state after
it. -/
private theorem SourceResidual.intendedHistory_of_not_owes
    {setup : Setup (Player := Player) (L := L)} {profile : BehavioralProfile setup.program}
    (wellFormed : setup.WellFormed) {rank : Nat} (event : setup.informationGraph.EventId)
    (atRank : event.val = rank) {ghost : setup.informationGraph.Config}
    (residual : SourceResidual setup profile rank ghost)
    (history : setup.intendedProtocol.History)
    (historyAt : history.state = orderedPrefix? setup rank ghost)
    (mover : Player) (owned : setup.informationGraph.actor? event = some mover)
    (active : mover ∉ ghost.disqualified) (action : setup.informationGraph.Action event)
    (choice : OwnAction Player L)
    (decodedAction : decodeEventAction setup.program event action = some choice)
    (after : ProtocolState residual.program)
    (selected : after ∈ (ProtocolState.step residual.program
      (ProtocolState.entry residual.program residual.source)
      (fun who => if who = mover then some choice else none)).support)
    (safe : ¬ setup.OwesFailureState mover (some (residual.point.lift after))) :
    ∃ next : setup.intendedProtocol.History, next.state = some (residual.point.lift after) := by
  classical
  subst atRank
  let state := residual.point.lift (ProtocolState.entry residual.program residual.source)
  let joint := fun who => if who = mover then some choice else none
  have decoded : orderedPrefix? setup event.val ghost = some state := residual.decode
  have atHistory : history.state = some state := historyAt.trans decoded
  have actors (who : Player) :
      ProtocolView.actor who setup.program (ProtocolState.observe who setup.program state) =
        some mover := by
    have actor := decodeSourcePrefix?_actor who event.val setup.program _ _ _ _ ghost.store
      (decodeHistory setup.program ghost.history) ghost.disqualifications state decoded event.isLt
    exact actor.trans (Option.filter_eq_some_iff.mpr
      ⟨(eventOwner?_eq_actor ..).trans owned, decide_eq_true
        (show mover ∉ ghost.disqualifications.disqualified from active)⟩)
  have running : ¬ setup.intendedProtocol.terminal history.state := by
    rw [atHistory]
    exact ProtocolState.not_terminal_of_actor mover mover setup.program state (actors mover)
  let admission := CommitmentInterface.forfeiture setup.program
  have available (who : Player) : choice ∈ ProtocolView.available who setup.program admission
      (ProtocolState.observe who setup.program state) :=
    decodeSourcePrefix?_available who event.val setup.program _ _ _ _ ghost.store
      (decodeHistory setup.program ghost.history) ghost.disqualifications state decoded event.isLt
      action choice decodedAction
  have idle (who : Player) (other : who ≠ mover) :
      ProtocolView.actor who setup.program (ProtocolState.observe who setup.program state) ≠
        some who := by
    rw [actors who]
    exact fun equal => other (Option.some.inj equal).symm
  have legal : (setup.executionProtocol admission).Legal history.state joint := by
    apply ExecutionProtocol.legal_of_legalOption (E := setup.executionProtocol admission) running
    intro who
    by_cases same : who = mover
    · subst who
      rw [show joint mover = some choice by simp only [joint, ↓reduceIte]]
      change _ ∧ _
      rw [atHistory]
      exact ⟨actors mover, available mover⟩
    · rw [show joint who = none by simp only [joint, same, ↓reduceIte]]
      change ¬ (setup.executionProtocol admission).active history.state who
      rw [atHistory]
      exact idle who same
  have reached : some (residual.point.lift after) ∈
      (setup.protocolStep history.state joint).support := by
    rw [atHistory]
    change some (residual.point.lift after) ∈
      ((ProtocolState.step setup.program state joint).map some).support
    rw [residual.point.steps, PMF.map_comp]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨after, selected, rfl⟩
  have intended := setup.intended_option_of_not_owesFailure admission wellFormed history joint
    legal mover (some (residual.point.lift after)) reached safe
  refine residual.intendedHistory_of_legal_step history historyAt joint
    (ExecutionProtocol.legal_of_legalOption running fun who => ?_) after selected
  by_cases same : who = mover
  · subst who
    apply (setup.intendedModel.menu_adequate mover history.trace (joint mover)).mp
    rw [setup.offered_info]
    exact intended
  · rw [show joint who = none by simp only [joint, same, ↓reduceIte]]
    change ¬ setup.intendedProtocol.active history.state who
    rw [atHistory]
    exact idle who same

/-- A player that has completed a commitment saw then what it sees in the program before that
commitment, if its earlier actions agree. -/
private theorem exists_view_at_completion {graph : EventGraph Player L}
    (relaxed : graph.RevealRelaxedOrdered) {inputs : graph.Inputs}
    (origin ghost final : graph.Config) {start : Nat} (originReach : origin.Reachable inputs)
    (originOrdered : origin.cut.IsPrefix start)
    (ghostPath : Relation.ReflTransGen Config.Step origin ghost)
    (path : Relation.ReflTransGen Config.Step origin final) (owner : Player)
    (event : graph.EventId) (lower : start ≤ event.val) (owned : graph.actor? event = some owner)
    (notPublication : ¬ (graph.outputLayout event).IsPublication)
    (ghostReady : ghost.cut.Ready event) (completed : event ∈ final.cut.completed)
    (bindings : ∀ prior : graph.EventId, start ≤ prior.val → prior.val < event.val →
      ∃ owner payload, graph.outputLayout prior = .binding owner payload)
    (own : ∀ prior : graph.EventId, prior.val < event.val →
      graph.actor? prior = some owner → completionOf final prior = completionOf ghost prior) :
    ∃ before : graph.Config, before.cut.Ready event ∧
      Relation.ReflTransGen Config.Step before final ∧
      graph.prefixObservation owner event (graph.playerObserve owner before) =
        graph.prefixObservation owner event (graph.playerObserve owner ghost) := by
  have pending : event ∉ origin.cut.completed := fun done =>
    absurd ((originOrdered.2 event).mp done) (by omega)
  obtain ⟨before, next, ready, action, value, beforePath, moved, afterPath, _, _⟩ :=
    Config.Step.path_at_completion path event pending completed
  have suffix : Relation.ReflTransGen Config.Step before final :=
    (Relation.ReflTransGen.single ⟨event, ready, action, moved⟩).trans afterPath
  refine ⟨before, ready, suffix, prefixObservation_playerObserve_of_binding_paths relaxed origin
    before ghost start originReach originOrdered beforePath ghostPath owner event owned
    notPublication ready ghostReady bindings fun prior earlier actor => ?_⟩
  obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp ((completionOf_isSome_iff before prior).mpr
    (ready.2 (relaxed.same_owner_predecessor prior event owner earlier actor owned)))
  exact found.trans ((Config.Step.path_completionOf_of_some suffix prior record found).symm.trans
    (own prior earlier actor))

namespace ClientDeviation

variable {setup : Setup (Player := Player) (L := L)} {Parameter : Type}
  {D : ClientDeviation setup Parameter} {Γ : SourceCtx Player L} {names : Finset VarId}
  {rank start finish : Nat} {name : VarId} {owner : Player} {payload : L.Ty}
  {fresh : name ∉ Γ.map Prod.fst} {guard : SourceGuard L Γ owner name payload}
  {next : SourceProgram Player L ((name, .commitment owner payload) :: Γ) (insert name names)}
  {point : ProgramPoint setup D.profile (.commit name owner fresh guard next) rank}
  {hidden : Config Player L Γ × setup.informationGraph.Config}

/-- The players of the program always commit to something. -/
private theorem Position.submitted (position : D.Position point hidden)
    {choice : Option (PublicationResult (L.Val payload))}
    (chosen : choice ∈
      (commitKernel point.restProfile (hidden.1.view owner) (position.active_view owner)).support) :
    ∃ result, choice = some result := by
  have active : owner ∉ hidden.2.disqualified := position.reads.disqualified_eq ▸ position.active
      owner
  have possible : point.commitAction choice ∈
      (actionDistribution (setup.informationGraph.prefixProfile D.reference) hidden.2
        point.event).support := by
    rw [position.commit_distribution _ rfl]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨choice, chosen, rfl⟩
  rw [actionDistribution_of_actor _ _ point.commit_actor, dite_eq_right active] at possible
  have submitted := EventField.submitted_cast point.commit_layout _
    ((setup.informationGraph.submitsBindings_submitProfile
      (compileEventProfile setup.program D.profile)).prefix owner _ _ _ _ _ possible)
  simp only [cast_cast, cast_eq] at submitted
  exact Option.isSome_iff_exists.mp submitted

section Other

/-- What the table says that another player commits at the point. -/
private def tabled (point : ProgramPoint setup D.profile (.commit name owner fresh guard next) rank)
    (other : owner ≠ D.deviator) (seen : setup.informationGraph.PublicObservation ×
      ((who : {who : Player // who ≠ D.deviator}) → setup.informationGraph.PlayerObservation who.1))
        :
    PublicationResult (L.Val payload) :=
  (cast (congrArg (fun field => Option field.Value) point.commit_layout)
    ((seen.2 ⟨owner, other⟩).store (.inr point.event))).getD .failure

private theorem tabled_of_output (other : owner ≠ D.deviator)
    (table : setup.informationGraph.Config) (result : PublicationResult (L.Val payload))
    (stored : table.outputs point.event = some (point.commitValue result)) :
    tabled point other (D.others table) = result := by
  have visible : setup.informationGraph.fieldVisibleTo owner (.inr point.event) :=
    EventCode.output_visible_of_actor (setup.informationGraph.nodes point.event) owner
      point.commit_actor
  have seen : (setup.informationGraph.playerObserve owner table).store (.inr point.event) =
      some (point.commitValue result) := by
    change setup.informationGraph.playerStore owner table.store (.inr point.event) = _
    rw [setup.informationGraph.playerStore_of_visible owner table.store _ visible]
    exact stored
  have castSome {left right : EventField Player L} (same : left = right) (value : right.Value) :
      cast (congrArg (fun field => Option field.Value) same)
        (some (cast (congrArg EventField.Value same.symm) value)) = some value := by
    cases same
    rfl
  change (cast (congrArg (fun field => Option field.Value) point.commit_layout)
    ((setup.informationGraph.playerObserve owner table).store (.inr point.event))).getD .failure =
      result
  rw [seen, castSome point.commit_layout result]
  rfl

/-- Drawing the table and then reading this commitment from it is the same as making the
commitment and then drawing the rest of the table. -/
private theorem Position.table_commit (position : D.Position point hidden)
    (other : owner ≠ D.deviator) (count : Nat) :
    (D.drawTable (count + 1) hidden.2).map (fun table =>
        (point.commitNext (some (tabled point other (D.others table))) hidden, D.others table)) =
      (commitKernel point.restProfile (hidden.1.view owner) (position.active_view owner)).bind
        fun choice => (D.drawTable count (point.commitNext choice hidden).2).map fun table =>
          (point.commitNext choice hidden, D.others table) := by
  have same : D.passive owner = setup.informationGraph.prefixProfile D.reference owner := by
    change setup.informationGraph.prefixPolicy owner _ = _
    rw [Function.update_of_ne other]
    rfl
  rw [show D.drawTable (count + 1) hidden.2 = _ from
    position.reads.run_commit D.passive count (position.commit_distribution D.passive same),
    PMF.map_bind]
  apply bind_congr_on_support _
  intro choice chosen
  obtain ⟨result, rfl⟩ := position.submitted chosen
  apply map_congr_on_support _
  intro table drawn
  have stored : table.outputs point.event = some (point.commitValue result) := by
    refine Config.Step.path_store_of_some (runPlan_graph_steps _ count _ table drawn)
      (.inr point.event) _ ?_
    rw [position.reads.commitNext_some (position.active owner)]
    exact hidden.2.complete_output_same ..
  rw [tabled_of_output other table result stored]

/-- **A commitment of another player.** The comparison from the point after it gives the
comparison from the point before it. -/
theorem BoundedWithin.other [Finite Player] (other : owner ≠ D.deviator) (upper : rank < finish)
    (continuation : D.BoundedWithin point.afterCommit start finish) :
    D.BoundedWithin point start finish := by
  classical
  let _ := Fintype.ofFinite Player
  intro prior at_ ⟨noise, factor⟩
  let kernel := fun hidden : Config Player L Γ × setup.informationGraph.Config =>
    if active : owner ∉ (hidden.1.view owner).disqualified then
      commitKernel point.restProfile (hidden.1.view owner) active
    else PMF.pure none
  have kernel_eq {hidden} (position : D.Position point hidden) : kernel hidden =
      commitKernel point.restProfile (hidden.1.view owner) (position.active_view owner) :=
    dite_eq_left (position.active_view owner)
  let result := fun run : D.CommittingRun Γ => tabled point other (D.others run.table)
  let advance := fun run : D.CommittingRun Γ =>
    let hidden := point.commitNext (some (result run)) run.hidden
    (⟨⟨hidden.1, hidden.2, run.members, run.execution⟩, run.table, run.anchor⟩ :
      D.CommittingRun ((name, .commitment owner payload) :: Γ))
  have position {hidden} (member : hidden ∈ (prior.map fun run => run.hidden).support) :
      D.Position point hidden := by
    obtain ⟨run, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    exact (at_ run supported).position
  have joint : prior.map (fun run =>
        ((advance run).hidden, D.others run.table, D.traffic run.execution)) =
      (prior.map fun run => run.hidden).bind fun hidden => (kernel hidden).bind fun choice =>
        (D.drawTable (finish - (rank + 1)) (point.commitNext choice hidden).2).bind fun table =>
          (noise (hidden.1.view D.deviator)).map fun observed =>
            (point.commitNext choice hidden, D.others table, observed) := by
    have mapped := congrArg (PMF.map fun seen =>
      (point.commitNext (some (tabled point other seen.2.1)) seen.1, seen.2)) factor
    rw [PMF.map_comp, PMF.map_bind] at mapped
    refine mapped.trans (bind_congr_on_support _ fun hidden member => ?_)
    have drawn := congrArg (fun law => law.bind fun pair =>
      (noise (hidden.1.view D.deviator)).map fun observed => (pair.1, pair.2, observed))
        ((position member).table_commit other (finish - (rank + 1)))
    rw [show finish - (rank + 1) + 1 = finish - rank by omega] at drawn
    simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, PMF.bind_bind, Function.comp_def]
      at drawn ⊢
    rw [kernel_eq (position member)]
    exact drawn
  have hiddenLaw : (prior.map fun run => (advance run).hidden) =
      (prior.map fun run => run.hidden).bind fun hidden =>
        (kernel hidden).map fun choice => point.commitNext choice hidden := by
    have projected := congrArg (PMF.map Prod.fst) joint
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at projected
    refine projected.trans (bind_congr_on_support _ fun hidden _ => ?_)
    simp only [pmf_map_fun_const, PMF.bind_const]
    exact PMF.bind_pure_comp _ _
  have nextPosition (run) (supported : run ∈ prior.support) :
      D.Position point.afterCommit (advance run).hidden := by
    have member : (advance run).hidden ∈ (prior.map fun run => (advance run).hidden).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨run, supported, rfl⟩
    rw [hiddenLaw] at member
    obtain ⟨hidden, present, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
    obtain ⟨choice, chosen, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    rw [← same]
    have before := position present
    rw [kernel_eq before] at chosen
    refine before.commit choice (before.history_of_step (.inr (ProtocolState.entry next
      (commitSuccessor name guard hidden.1 choice))) ?_)
    change _ ∈ (ProtocolState.behavioralStateStep (.commit name owner fresh guard next)
      point.restProfile (.inl hidden.1)).support
    rw [ProtocolState.behavioralStateStep_commit_entry, dite_eq_right (before.active_view owner)]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨choice, chosen, rfl⟩
  obtain ⟨policy, compare⟩ := continuation (prior.map advance) (by
    intro after member
    obtain ⟨run, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    have here := at_ run supported
    exact {
      position := nextPosition run supported
      submits := here.submits
      future := here.future
      fixed := here.fixed
      began := here.began
      advanced := here.advanced
      clear := here.clear
      inside := here.inside
      untouched := here.untouched
      replay := here.position.replay_commit (result run) here.replay
      own := by
        intro node before owned
        have different : node ≠ point.event := by
          rintro rfl
          exact other (Option.some.inj (point.commit_actor.symm.trans owned))
        refine (here.own node ?_ owned).trans
          (here.position.completion_commit_of_ne (result run) different).symm
        refine lt_of_le_of_ne (Nat.le_of_lt_succ before) fun same => different (Fin.ext ?_)
        rw [point.event_val]
        exact same
      pending := fun node later => here.pending node (Nat.le_of_succ_le later) }) (by
    refine ⟨fun view => noise (view.back false), ?_⟩
    have seen (choice) (hidden : Config Player L Γ × setup.informationGraph.Config) :
        ((commitSuccessor name guard hidden.1 choice).view D.deviator).back false =
          hidden.1.view D.deviator := by
      simpa only [other, decide_false] using
        back_commit_view D.deviator name guard hidden.1 choice
    rw [PMF.map_comp, PMF.map_comp]
    refine joint.trans ?_
    change _ = (prior.map fun run => (advance run).hidden).bind _
    rw [hiddenLaw, PMF.bind_bind]
    refine bind_congr_on_support _ fun hidden _ => ?_
    rw [PMF.bind_map]
    exact congrArg (PMF.bind (kernel hidden)) (funext fun choice => congrArg
      (fun law => (D.drawTable _ (point.commitNext choice hidden).2).bind fun table =>
        law.map fun observed => (point.commitNext choice hidden, D.others table, observed))
      (congrArg noise (seen choice hidden)).symm))
  refine ⟨policy, ?_⟩
  rw [PMF.bind_map, PMF.bind_map] at compare
  refine compare.trans (le_of_eq (congrArg (fun law => expect law D.programPayoff) ?_))
  change (prior.bind ((fun hidden => D.play policy (eventCount next) hidden.2) ∘
      fun run => (advance run).hidden)) =
    prior.bind ((fun hidden => D.play policy (eventCount next + 1) hidden.2) ∘
      fun run => run.hidden)
  rw [← PMF.bind_map, ← PMF.bind_map, hiddenLaw, PMF.bind_bind]
  refine bind_congr_on_support _ fun hidden member => ?_
  rw [PMF.bind_map, kernel_eq (position member)]
  exact ((position member).reads.run_commit _ (eventCount next)
    ((position member).commit_distribution _ (Function.update_of_ne other _ _))).symm

end Other

section Own

variable {fresh : name ∉ Γ.map Prod.fst} {guard : SourceGuard L Γ D.deviator name payload}
  {next : SourceProgram Player L ((name, .commitment D.deviator payload) :: Γ) (insert name names)}
  {point : ProgramPoint setup D.profile (.commit name D.deviator fresh guard next) rank}
  {run : D.CommittingRun Γ} {final : D.app.Execution}

/-- What the deviating client has committed at the point, if anything. -/
private def committed
    (point : ProgramPoint setup D.profile (.commit name D.deviator fresh guard next) rank)
    (final : D.app.Execution) : Option (PublicationResult (L.Val payload)) :=
  OwnAction.binding D.deviator name payload
    (decodeActionAt setup.program point.event final.application.config.history)

/-- The choice leaves the deviating client with something that it can open. -/
private def Sound
    (point : ProgramPoint setup D.profile (.commit name D.deviator fresh guard next) rank)
    (source : Config Player L Γ) (choice : Option (PublicationResult (L.Val payload))) : Prop :=
  choice.isSome ∧ ¬ setup.OwesFailureState D.deviator
    (some (point.lift (.inr (ProtocolState.entry next (commitSuccessor name guard source choice)))))

private theorem Position.commit_sound (position : D.Position point hidden)
    {result : PublicationResult (L.Val payload)} (sound : Sound point hidden.1 (some result)) :
    D.Position point.afterCommit (point.commitNext (some result) hidden) := by
  refine position.commit (some result) ?_
  obtain ⟨history, historyAt⟩ := position.history
  refine position.residual.intendedHistory_of_not_owes D.wellFormed point.event
    (point.event_val _) history (historyAt.trans position.reads.decode.symm) D.deviator
    point.commit_actor (position.reads.disqualified_eq ▸ position.active D.deviator)
    (point.commitAction (some result)) _ (point.commit_decode (some result)) _ ?_ sound.2
  change _ ∈ (ProtocolState.step (.commit name D.deviator fresh guard next)
    (ProtocolState.entry (.commit name D.deviator fresh guard next) hidden.1) _).support
  simp only [ProtocolState.entry, ProtocolState.step, Sum.elim_inl, ↓reduceIte,
    OwnAction.binding_commit, PMF.mem_support_pure_iff]

/-- The rest of the table does not depend on what the deviating client commits. -/
private theorem Position.table_own (position : D.Position point hidden)
    (commits : CommitRun D.graph start finish) (lower : start ≤ rank)
    (upper : rank < finish) (result : PublicationResult (L.Val payload)) :
    (D.drawTable (finish - rank) hidden.2).map D.others =
      (D.drawTable (finish - (rank + 1)) (point.commitNext (some result) hidden).2).map
        D.others := by
  have active : D.deviator ∉ hidden.2.disqualified :=
    position.reads.disqualified_eq ▸ position.active D.deviator
  have chosen : actionDistribution D.passive hidden.2 point.event =
      (PMF.pure (some .failure)).map point.commitAction := by
    rw [actionDistribution_of_actor _ _ point.commit_actor, dite_eq_right active, PMF.pure_map]
    change Function.update D.reference D.deviator _ D.deviator _ _ _ _ = _
    simp only [Function.update_self]
    exact submittedFailurePolicy_binding D.deviator point.event point.commit_actor payload
      point.commit_layout _ _
  rw [show finish - rank = finish - (rank + 1) + 1 by omega,
    show D.drawTable (finish - (rank + 1) + 1) hidden.2 = _ from
      position.reads.run_commit D.passive _ chosen, PMF.pure_bind]
  refine runPlan_bindingObservers_congr D.deviator D.passive D.passive D.passive_submits
    D.passive_submits (fun _ _ => rfl) _ (rank + 1) _ _ (position.reads_commit _).checkpoint.ordered
    (position.reads_commit _).checkpoint.ordered ?_ ?_ ?_
  · have := commits.bounded
    change rank + 1 + (finish - (rank + 1)) ≤ D.graph.order.eventCount
    omega
  · exact fun node after before => commits.bindings node (by omega) (by omega)
  · rw [position.reads.commitNext_some (position.active D.deviator),
      position.reads.commitNext_some (position.active D.deviator)]
    exact bindingObservers_complete_submitted_deviator hidden.2 point.event _ D.deviator payload
      point.commit_layout .failure result

namespace CommittingRun.At

/-- The commitment is on the ledger when the phase stops. -/
private theorem done (at_ : run.At point start finish)
    (reached : final ∈ (run.runUntil (D.Done point.event)).support) : D.Done point.event final :=
  at_.reached.stops (fun current terminal => by
    change _ ∈ current.application.config.cut.completed
    rw [terminal]
    exact Finset.mem_univ _) reached

private theorem phasePath (reached : final ∈ (run.runUntil (D.Done point.event)).support) :
    Relation.ReflTransGen Config.Step run.execution.application.config
      final.application.config :=
  reactive_runUntil_graph_steps D.timeouts D.leaks D.builder (D.players run.members) _ _
    run.execution final reached

/-- The deviating client's results from before the point persist on the ledger. -/
private theorem own_persists (at_ : run.At point start finish)
    (path : Relation.ReflTransGen Config.Step run.execution.application.config
      final.application.config)
    (node : D.graph.EventId) (before : node.val < rank)
    (owned : D.graph.actor? node = some D.deviator) :
    completionOf final.application.config node =
      completionOf (D.graph.fromSequentialConfig run.ghost) node := by
  have completed : node ∈ (D.graph.fromSequentialConfig run.ghost).cut.completed :=
    (at_.position.reads.checkpoint.ordered.2 node).mpr before
  obtain ⟨record, found⟩ := Option.isSome_iff_exists.mp ((completionOf_isSome_iff _ node).mpr
    completed)
  exact (Config.Step.path_completionOf_of_some path node record
    ((at_.own node before owned).trans found)).trans found.symm

/-- Unless it is disqualified, the ledger has recorded what the deviating client committed. -/
private theorem recorded (at_ : run.At point start finish) (upper : rank < finish)
    (reached : final ∈ (run.runUntil (D.Done point.event)).support)
    (active : D.deviator ∉ final.application.config.disqualified) :
    ∃ result, committed point final = some result ∧
      ∀ node : D.graph.EventId, node.val < rank + 1 → D.graph.actor? node = some D.deviator →
        completionOf final.application.config node = completionOf
          (D.graph.fromSequentialConfig (point.commitNext (some result) run.hidden).2) node := by
  have path := phasePath reached
  obtain ⟨result, played, record, _⟩ := completed_binding_source_record setup.program path
    point.event (at_.pending point.event (point.event_val _).ge
      ((point.event_val _).trans_lt upper) point.commit_actor) (at_.done reached) D.deviator name
    payload point.commit_layout active point.commit_decode
  refine ⟨result, played, fun node before owned => ?_⟩
  by_cases same : node = point.event
  · subst node
    exact record.trans (at_.position.completion_commit result).symm
  · refine (at_.own_persists path node ?_ owned).trans
      (at_.position.completion_commit_of_ne result same).symm
    refine lt_of_le_of_ne (Nat.le_of_lt_succ before) fun rankEq => same (Fin.ext ?_)
    rw [point.event_val]
    exact rankEq

/-- What the deviating client has seen determines what the program's player at its position sees
after the commitment. -/
private theorem view_committed {left right : D.CommittingRun Γ} {leftFinal rightFinal}
    (atLeft : left.At point start finish) (atRight : right.At point start finish)
    (commits : CommitRun D.graph start finish) (lower : start ≤ rank) (upper : rank < finish)
    (leftReached : leftFinal ∈ (left.runUntil (D.Done point.event)).support)
    (rightReached : rightFinal ∈ (right.runUntil (D.Done point.event)).support)
    (same : D.traffic leftFinal = D.traffic rightFinal) :
    (commitSuccessor name guard left.source (committed point leftFinal)).view D.deviator =
      (commitSuccessor name guard right.source (committed point rightFinal)).view D.deviator := by
  have eventRank := point.event_val (by simp [eventCount])
  have notPublication : ¬ (D.graph.outputLayout point.event).IsPublication := by
    rw [show D.graph.outputLayout point.event = _ from point.commit_layout]
    exact fun impossible => impossible
  have before {run : D.CommittingRun Γ} {final} (at_ : run.At point start finish)
      (reached : final ∈ (run.runUntil (D.Done point.event)).support) :
      ∃ before : D.graph.Config, before.cut.Ready point.event ∧
        Relation.ReflTransGen Config.Step before final.application.config ∧
        D.graph.prefixObservation D.deviator point.event (D.graph.playerObserve D.deviator before) =
          setup.informationGraph.prefixObservation D.deviator point.event
            (setup.informationGraph.playerObserve D.deviator run.ghost) := by
    obtain ⟨onLedger, path, key⟩ := at_.replay
    obtain ⟨_, originReach⟩ := at_.anchored.reachable
    have ordered : onLedger.cut.IsPrefix rank := by
      rw [show onLedger.cut = _ from congrArg Prod.fst key]
      exact at_.position.reads.checkpoint.ordered
    obtain ⟨before, ready, suffix, matching⟩ := exists_view_at_completion D.relaxed
      run.anchor.application.config onLedger final.application.config originReach at_.began.ordered
      path (at_.path.trans (phasePath reached)) D.deviator point.event (by omega)
      point.commit_actor notPublication ((eventRank ▸ ordered).ready point.event.isLt)
      (at_.done reached) (fun node first last => commits.bindings node first (by omega))
      (fun node earlier owned =>
        (at_.own_persists (phasePath reached) node (by omega) owned).trans
          (congrFun (congrArg (fun key => key.2.2) key) node).symm)
    refine ⟨before, ready, suffix, matching.trans ?_⟩
    exact (D.graph.prefixObservation_playerObserve_congr D.deviator point.event
      (congrArg Prod.snd key)).trans
      (fromSequentialConfig_prefixObservation (graph := D.graph) D.deviator point.event run.ghost)
  obtain ⟨leftBefore, leftReady, leftPath, leftMatch⟩ := before atLeft leftReached
  obtain ⟨rightBefore, rightReady, rightPath, rightMatch⟩ := before atRight rightReached
  obtain ⟨_, leftReach⟩ := atLeft.position.reachable
  obtain ⟨_, rightReach⟩ := atRight.position.reachable
  have views := congrArg (fun traffic => traffic.2.2.2.2.1) same
  have observations : D.graph.playerObserve D.deviator leftFinal.application.config =
      D.graph.playerObserve D.deviator rightFinal.application.config := by
    apply EventPlayerObservation.ext
    · exact congrArg (fun view => view.observation.completionOrder) views
    · exact congrArg (fun view => view.observation.store) views
    · exact congrArg (fun view => view.observation.ownActions) views
    · exact congrArg (fun view => view.observation.disqualifications) views
  exact source_commit_view_eq_of_playerObserve D.relaxed guard point.refs point.event
    point.commit_actor notPublication left.source right.source (atLeft.position.active _)
    (atRight.position.active _) left.ghost right.ghost
    (by rw [eventRank]; exact atLeft.position.reads.checkpoint)
    (by rw [eventRank]; exact atRight.position.reads.checkpoint) leftReach rightReach
    (Config.NoBindingDisqualifications.of_clear atLeft.position.ghost_clear)
    (Config.NoBindingDisqualifications.of_clear atRight.position.ghost_clear) leftBefore rightBefore
    leftReady rightReady leftFinal.application.config rightFinal.application.config leftPath
    rightPath leftMatch rightMatch observations

/-- If the deviating client commits to nothing that it can open, it gets no more than the least
that the program pays. -/
private theorem unsound_charged (at_ : run.At point start finish)
    (commits : CommitRun D.graph start finish) (upper : rank < finish)
    (reached : final ∈ (run.runUntil (D.Done point.event)).support)
    (unsound : ¬ Sound point run.source (committed point final)) :
    expect (D.app.runToHorizon D.builder (D.players run.members) D.horizon final)
      D.ledgerPayoff ≤ D.disqualifiedPayoff D.deviator := by
  have later := at_.reached.runUntil reached
  by_cases disqualified : D.deviator ∈ final.application.config.disqualified
  · exact later.charged disqualified
  obtain ⟨result, played, records⟩ := at_.recorded upper reached disqualified
  have owes : setup.OwesFailureState D.deviator (some (point.lift (.inr (ProtocolState.entry next
      (commitSuccessor name guard run.source (some result)))))) := by
    by_contra safe
    exact unsound (played ▸ ⟨rfl, safe⟩)
  obtain ⟨onLedger, path, key⟩ := at_.position.replay_commit result at_.replay
  obtain ⟨initial, originReach⟩ := at_.anchored.reachable
  let residual : SourceResidual setup D.profile (rank + 1)
      (point.commitNext (some result) run.hidden).2 :=
    ⟨next, point.afterCommit, _, at_.position.reads_commit (some result)⟩
  exact residual.expect_runToHorizon_charged_le_of_matching_binding_records D.relaxed.actorSerial
    initial D.deviator run.anchor.application.config onLedger start originReach at_.began.ordered
      path
    key (fun node first last => commits.bindings node first (by omega)) owes D.builder D.timely
    (D.players run.members) D.parameter D.charge final later.supported later.within
    (at_.path.trans (phasePath reached)) fun node _ last owned =>
      (congrFun (congrArg (fun key => key.2.2) key) node).trans (records node last owned).symm

end CommittingRun.At

/-- The run after the deviating client's commitment. -/
private abbrev CommittingRun.commit (run : D.CommittingRun Γ)
    (point : ProgramPoint setup D.profile (.commit name D.deviator fresh guard next) rank)
    (final : D.app.Execution) :
    D.CommittingRun ((name, .commitment D.deviator payload) :: Γ) :=
  let hidden := point.commitNext (committed point final) run.hidden
  ⟨⟨hidden.1, hidden.2, run.members, final⟩, run.table, run.anchor⟩

/-- After a sound commitment, the run is at the next point. -/
private theorem CommittingRun.At.commit (at_ : run.At point start finish)
    (commits : CommitRun D.graph start finish) (upper : rank < finish)
    (reached : final ∈ (run.runUntil (D.Done point.event)).support)
    (sound : Sound point run.source (committed point final)) :
    (run.commit point final).At point.afterCommit start finish := by
  obtain ⟨result, played⟩ := Option.isSome_iff_exists.mp sound.1
  have shaped := commits.shaped D.relaxed
  have eventRank := point.event_val (by simp [eventCount])
  have late : (point.event (by simp [eventCount])).val < finish := by omega
  have stops (current : D.app.Execution) (done : BlockDone finish current.application.config) :
      D.Done point.event current := done point.event late
  have pending := at_.pending point.event eventRank.ge late point.commit_actor
  have active := runUntil_submitted_binding_active D.timeouts D.leaks D.builder
    (D.players run.members) point.event D.deviator name payload point.commit_layout
    point.commit_decode _ run.execution final (by rw [at_.clear]; exact Finset.notMem_empty _)
    reached result played
  obtain ⟨used, enough, counted⟩ := at_.advanced
  have remaining : D.horizon - run.execution.environmentRecall.length =
      D.horizon - run.anchor.environmentRecall.length - used := by
    have := D.app.runRounds_environmentRecall_length D.builder (D.players run.members) used
      run.anchor run.execution counted
    omega
  obtain ⟨trace⟩ := at_.anchored.history.trace
  obtain ⟨clear, within, _, extra, extraEnough, extraCounted⟩ :=
    fixedBinding_runUntil_clear_of_active D.builder D.bound D.relaxed.actorSerial D.timely
      D.meets (effectiveOpening (D.graph.prefixProfile run.members)) D.deviator
      (D.players run.members) (fun _ other => D.players_of_ne run.members other) run.anchor trace
      (fun _ other => (at_.anchored.history.honest _ other).1)
      (roundsFrom_activationsAnswered _ run.anchor at_.anchored.supported)
      (fun _ other => (at_.anchored.calls other).1) (fun _ other => (at_.anchored.calls other).2)
      start finish shaped commits.bindings
      (fun node first last owner actor other =>
        let ⟨payload, binding, result, constant, _⟩ :=
          at_.constant commits node first last owner actor other
        ⟨payload, binding, result, constant⟩)
      (fun _ _ node first _ _ => at_.began.untouched node first) run.execution (by omega) counted
      at_.clear at_.inside (D.Done point.event) stops final
      (by rw [← remaining]; exact reached) active
  have budget : run.anchor.environmentRecall.length + (used + extra) ≤ D.horizon := by omega
  obtain ⟨_, recordedPlayed, records⟩ := at_.recorded upper reached active
  obtain rfl := Option.some.inj (recordedPlayed.symm.trans played)
  rw [played] at sound
  rw [CommittingRun.commit, played]
  exact {
    position := at_.position.commit_sound sound
    submits := at_.submits
    future := at_.future
    fixed := at_.fixed
    began := at_.began
    advanced := ⟨used + extra, budget, extraCounted⟩
    clear := clear
    inside := ⟨within.1, fun node after done => Nat.not_lt.mpr after (within.2 node done)⟩
    untouched := blockRun_untouched shaped D.builder (D.players run.members) _ stops _
      run.execution final at_.inside at_.untouched reached
    replay := at_.position.replay_commit _ at_.replay
    own := records
    pending := fun node after _ owned =>
      reactive_runUntil_dependent_pending_of_clear D.timeouts D.leaks D.builder
        (D.players run.members) point.event node (D.relaxed.same_owner_predecessor point.event node
          D.deviator (lt_of_eq_of_lt eventRank after) point.commit_actor owned) _ run.execution
            final
            pending reached clear }

/-- **A commitment of the deviating client.** The comparison from the point after it gives the
comparison from the point before it. -/
theorem BoundedWithin.own (commits : CommitRun D.graph start finish) (lower : start ≤ rank)
    (upper : rank < finish) (continuation : D.BoundedWithin point.afterCommit start finish) :
    D.BoundedWithin point start finish := by
  classical
  intro prior at_ ⟨noise, factor⟩
  have late : (point.event (by simp [eventCount])).val < finish :=
    (point.event_val _).trans_lt upper
  let state := fun run : D.CommittingRun Γ => (run.hidden, D.others run.table)
  have stateLaw : prior.map state = (prior.map fun run => run.hidden).bind fun hidden =>
      ((D.drawTable (finish - rank) hidden.2).map D.others).map fun table => (hidden, table) := by
    have projected := congrArg (PMF.map fun seen => (seen.1, seen.2.1)) factor
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_fun_const] at projected
    refine projected.trans (bind_congr_on_support _ fun hidden _ => ?_)
    rw [PMF.map_comp]
    exact PMF.bind_pure_comp _ _
  have stateFactor : prior.map (fun run => (state run, D.traffic run.execution)) =
      (prior.map state).bind fun state =>
        (noise (state.1.1.view D.deviator)).map fun observed => (state, observed) := by
    have regrouped := congrArg (PMF.map fun seen => ((seen.1, seen.2.1), seen.2.2)) factor
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at regrouped
    rw [stateLaw]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    exact regrouped.trans (by rw [PMF.bind_map]; rfl)
  have back (source : Config Player L Γ) (choice : Option (PublicationResult (L.Val payload))) :
      ((commitSuccessor name guard source choice).view D.deviator).back true =
        source.view D.deviator := by
    simpa only [decide_true] using back_commit_view D.deviator name guard source choice
  have remembered (source : Config Player L Γ) (active : D.deviator ∉ source.disqualified)
      (choice : Option (PublicationResult (L.Val payload))) :
      OwnAction.binding D.deviator name payload
        ((commitSuccessor name guard source choice).view D.deviator).history.getLast? = choice := by
    simp only [Config.view, commitSuccessor, active, ite_false, Function.update_self,
      List.getLast?_append, List.getLast?_singleton, Option.some_or, OwnAction.binding_commit]
  obtain ⟨kernel, _, nextNoise, law⟩ := exists_observed_choice_factorization prior state
    (fun run => D.traffic run.execution) (fun state => state.1.1.view D.deviator) noise stateFactor
    (fun run => run.runUntil (D.Done point.event)) D.traffic
    (fun left leftSupported right rightSupported same =>
      CommittingRun.runUntil_traffic_congr commits (at_ left leftSupported)
        (at_ right rightSupported) same _ (fun _ done => done point.event late)
        (fun first second cuts => by
          change _ ∈ first.application.config.cut.completed ↔
            _ ∈ second.application.config.cut.completed
          rw [cuts]))
    (fun state choice => (state, choice))
    (fun next => (commitSuccessor name guard next.1.1.1 next.2).view D.deviator)
    (fun run final => (state run, committed point final)) id (fun _ _ final _ => ⟨_, rfl⟩)
    (fun left leftSupported leftFinal leftReached right rightSupported rightFinal rightReached
        leftChoice rightChoice leftEq rightEq same => by
      obtain rfl : committed point leftFinal = leftChoice := congrArg Prod.snd leftEq
      obtain rfl : committed point rightFinal = rightChoice := congrArg Prod.snd rightEq
      exact (at_ left leftSupported).view_committed (at_ right rightSupported) commits lower upper
        leftReached rightReached same)
    (fun left leftSupported leftChoice right rightSupported rightChoice same => by
      refine ⟨?_, ?_⟩
      · have backed := congrArg (DecisionView.back true) same
        rwa [back, back] at backed
      · have chosen := congrArg (fun view => OwnAction.binding D.deviator name payload
          (DecisionView.history view).getLast?) same
        rwa [remembered _ ((at_ left leftSupported).position.active _),
          remembered _ ((at_ right rightSupported).position.active _)] at chosen)
    (fun _ => PMF.pure none)
  let staged : PMF (D.CommittingRun Γ × D.app.Execution) := prior.bind fun run =>
    (run.runUntil (D.Done point.event)).map fun final => (run, final)
  have stagedFrom {seed} (member : seed ∈ staged.support) :
      seed.1.At point start finish ∧
        seed.2 ∈ (seed.1.runUntil (D.Done point.event)).support := by
    obtain ⟨run, supported, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
    obtain ⟨final, reached, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    exact ⟨at_ run supported, reached⟩
  let choice := fun seed : D.CommittingRun Γ × D.app.Execution =>
    (seed.1.hidden, committed point seed.2)
  let channel := fun next : (Config Player L Γ × setup.informationGraph.Config) ×
      Option (PublicationResult (L.Val payload)) =>
    ((D.drawTable (finish - rank) next.1.2).map D.others).bind fun table =>
      (nextNoise ((commitSuccessor name guard next.1.1 next.2).view D.deviator)).map
        fun observed => (table, observed)
  have joint : staged.map (fun seed =>
        (choice seed, (D.others seed.1.table, D.traffic seed.2))) =
      ((prior.map fun run => run.hidden).bind fun hidden =>
        (kernel (hidden.1.view D.deviator)).map fun chosen => (hidden, chosen)).bind fun next =>
          (channel next).map fun extra => (next, extra) := by
    have regrouped := congrArg (PMF.map fun seen =>
      ((seen.1.1.1, seen.1.2), (seen.1.1.2, seen.2))) law
    rw [stateLaw] at regrouped
    simp only [staged, channel, PMF.map_bind, PMF.map_comp, PMF.bind_bind, PMF.bind_map,
      Function.comp_def, id_eq] at regrouped ⊢
    refine regrouped.trans (bind_congr_on_support _ fun hidden _ => ?_)
    exact PMF.bind_comm _ _ _
  have choiceLaw : staged.map choice = (prior.map fun run => run.hidden).bind fun hidden =>
      (kernel (hidden.1.view D.deviator)).map fun chosen => (hidden, chosen) := by
    have projected := congrArg (PMF.map Prod.fst) joint
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pmf_map_fun_const,
      PMF.bind_pure] at projected
    exact projected
  let good := fun next : (Config Player L Γ × setup.informationGraph.Config) ×
      Option (PublicationResult (L.Val payload)) => decide (Sound point next.1.1 next.2)
  obtain ⟨policy, compare⟩ := exists_policy_of_good staged
    (fun seed => (seed.1.commit point seed.2).toRun) (good ∘ choice) (eventCount next)
    (fun seed member failed => by
      obtain ⟨here, reached⟩ := stagedFrom member
      exact here.unsound_charged commits upper reached (of_decide_eq_false failed))
    (fun present => by
      have soundFrom {seed} (member : seed ∈ (fiberPosterior staged (good ∘ choice) true).support) :
          Sound point seed.1.source (committed point seed.2) ∧ seed ∈ staged.support := by
        obtain ⟨sound, member⟩ := mem_support_fiberPosterior present member
        exact ⟨of_decide_eq_true sound, member⟩
      obtain ⟨policy, compare⟩ := continuation
        ((fiberPosterior staged (good ∘ choice) true).map fun seed => seed.1.commit point seed.2)
        (fun after member => by
          obtain ⟨seed, selected, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
          obtain ⟨sound, supported⟩ := soundFrom selected
          obtain ⟨here, reached⟩ := stagedFrom supported
          exact here.commit commits upper reached sound) (by
        have accepted := fiberPosterior_channel staged choice
          (fun seed => (D.others seed.1.table, D.traffic seed.2)) channel good true
          (choiceLaw ▸ joint) present
        have mapped := congrArg (PMF.map fun seen =>
          (point.commitNext seen.1.2 seen.1.1, seen.2)) accepted
        rw [PMF.map_comp, PMF.map_bind] at mapped
        refine ⟨nextNoise, ?_⟩
        rw [PMF.map_comp, PMF.map_comp]
        refine mapped.trans ?_
        change _ = ((fiberPosterior staged (good ∘ choice) true).map
          ((fun next => point.commitNext next.2 next.1) ∘ choice)).bind _
        rw [← PMF.map_comp]
        refine (bind_congr_on_support _ fun chosen member => ?_).trans (PMF.bind_map _ _ _).symm
        obtain ⟨seed, selected, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
        obtain ⟨sound, supported⟩ := soundFrom selected
        obtain ⟨result, played⟩ := Option.isSome_iff_exists.mp sound.1
        simp only [channel, choice, played, Function.comp_apply]
        rw [(stagedFrom supported).1.position.table_own commits lower upper result]
        simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, Function.comp_def])
      refine ⟨policy, ?_⟩
      rwa [PMF.bind_map, PMF.bind_map] at compare)
  obtain ⟨head, headLaw⟩ :=
    point.exists_commit_policy kernel (setup.informationGraph.prefixProfile D.reference)
  obtain ⟨spliced, splice⟩ := exists_canonical_policy_splice
    (setup.informationGraph.prefixProfile D.reference) D.deviator head policy rank 1
    (eventCount next) (show rank + 1 ≤ D.graph.order.eventCount from
      upper.trans_le commits.bounded)
  refine ⟨spliced, ?_⟩
  have ledger : (staged.bind fun seed => (seed.1.commit point seed.2).finish) =
      prior.bind fun run => run.finish := by
    refine Eq.trans ?_ (Run.bind_finish_after prior CommittingRun.toRun (D.Done point.event)
      fun run final => point.commitNext (committed point final) run.hidden)
    simp only [staged, PMF.bind_bind, PMF.bind_map, Function.comp_def]
  have program : (staged.bind fun seed =>
        D.play policy (eventCount next) (seed.1.commit point seed.2).ghost) =
      prior.bind fun run => D.play spliced (eventCount next + 1) run.ghost := by
    change staged.bind ((fun chosen => D.play policy (eventCount next)
        (point.commitNext chosen.2 chosen.1).2) ∘ choice) =
      prior.bind ((fun hidden => D.play spliced (eventCount next + 1) hidden.2) ∘
        fun run => run.hidden)
    rw [← PMF.bind_map, ← PMF.bind_map, choiceLaw, PMF.bind_bind]
    refine bind_congr_on_support _ fun hidden member => ?_
    obtain ⟨run, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
    have here := (at_ run supported).position
    rw [Nat.add_comm, show D.play spliced (1 + eventCount next) run.hidden.2 = _ from
      splice run.ghost here.reads.checkpoint.ordered,
      here.reads.run_commit _ 0 (headLaw run.source run.ghost here.reads (here.active _)),
      PMF.bind_bind, PMF.bind_map]
    refine bind_congr_on_support _ fun chosen _ => ?_
    simp only [runPlan, PMF.pure_bind, Function.comp_apply]
  rw [ledger, program] at compare
  exact compare

end Own

end ClientDeviation

end Vegas
