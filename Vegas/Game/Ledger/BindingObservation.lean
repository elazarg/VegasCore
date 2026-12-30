module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Prefix.BindingObservation
public import Vegas.Ledger.Client.Turn
public import Vegas.Game.Ledger.Basic
public import Vegas.Compile.Point.Residual
public import Vegas.Ledger.Contract.AutomaticCompletion
public import Vegas.Ledger.Concurrent.BindingPrefixSampling

@[expose] public section

/-! # Source binding views at ledger activations

A ledger ready binding and its canonical source-prefix replay have the same
prescribed action kernel when their earlier own records agree. The existing
source residual and prefix decoder recover the genuine source observation.
Neither activation configuration must have a literal source-prefix cut.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction Ledger EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent (compiledGraph setup deps))}

/-- Visible source variables remain readable after the activation, even after later visible events.
-/
private theorem checkpoint_observation_at_path_end
    {Γ : SourceCtx Player L} (source : Config Player L Γ)
    (refs : ContextRefs (graphLayout setup.program) Γ)
    (ghost : setup.programOrderGraph.Config) (rank : Nat)
    (checkpoint : SourceCheckpoint setup source refs rank ghost)
    (who : Player) (event : (compiledGraph setup deps).EventId)
    (before after : (compiledGraph setup deps).Config)
    (same : (compiledGraph setup deps).prefixObservation who event
      ((compiledGraph setup deps).playerObserve who before) =
      setup.programOrderGraph.playerObserve who ghost)
    (path : Relation.ReflTransGen Config.Step before after) :
    decodeObservation? who refs ((compiledGraph setup deps).playerStore who after.store) =
      some (sourceObserve who source.state) := by
  rw [decodeObservation?_playerStore (graph := compiledGraph setup deps) who refs after.store]
  apply decodeObservation?_eq_some_of_visible
  intro name kind ref visible
  have fieldVisible : (varField kind).VisibleTo who := by cases kind <;> exact visible
  have stores := congrArg EventPlayerObservation.store same
  change (compiledGraph setup deps).playerStore who before.store =
    setup.programOrderGraph.playerStore who ghost.store at stores
  have beforeRead : (refs.get ref).get? before.store = some (varValue (source.state.get ref)) := by
    rw [← (refs.get ref).get?_playerStore (graph := compiledGraph setup deps)
      who before.store fieldVisible, stores,
      (refs.get ref).get?_playerStore (graph := setup.programOrderGraph)
        who ghost.store fieldVisible]
    exact checkpoint.agrees ref
  exact (refs.get ref).get?_preserved before.store after.store
    (fun field value stored => Config.Step.path_store_of_some path field value stored)
    _ beforeRead

omit [IExpr.ResultTypes L] in
/-- Active own binding successors depend only on the prior source view and chosen action. -/
private theorem commit_view_eq_of_view_eq
    {Γ : SourceCtx Player L} {who : Player} {name : VarId} {payload : L.Ty}
    (guard : SourceGuard L Γ who name payload) (left right : Config Player L Γ)
    (leftActive : who ∉ left.disqualified) (rightActive : who ∉ right.disqualified)
    (same : left.view who = right.view who)
    (choice : Option (PublicationResult (L.Val payload))) :
    (commitSuccessor name guard left choice).view who =
      (commitSuccessor name guard right choice).view who := by
  have observations := congrArg DecisionView.observation same
  have disqualifications := congrArg DecisionView.disqualifications same
  have histories := congrArg DecisionView.history same
  change sourceObserve who left.state = sourceObserve who right.state at observations
  change left.disqualifications = right.disqualifications at disqualifications
  change left.history who = right.history who at histories
  have extended : sourceObserve who (Env.cons (x := name) (τ := .commitment who payload)
    (choice.getD .failure) left.state) =
      sourceObserve who (Env.cons (x := name) (τ := .commitment who payload) (choice.getD .failure)
        right.state) := by
    apply congrArg SourceObservation.mk
    funext readName readVar ref
    cases ref with
    | here => rfl
    | there ref =>
        cases readVar <;> exact congrArg (fun observation => observation.vars.get ref)
          observations
  change DecisionView.mk _ _ _ = DecisionView.mk _ _ _
  simp only [commitSuccessor, leftActive, rightActive, ite_false,
    Function.update_self]
  rw [extended, disqualifications, histories]

/-- Equal final graph observations determine the complete reconstructed own binding view.
Historical pre-target witnesses suffice even after later own events or chance samples:
visible source variables persist, and own choices and empty slots are cropped at source rank. -/
theorem source_commit_view_eq_of_playerObserve
    (relaxed : (compiledGraph setup deps).RevealRelaxedOrdered)
    {Γ : SourceCtx Player L} {who : Player} {name : VarId} {payload : L.Ty}
    (guard : SourceGuard L Γ who name payload)
    (refs : ContextRefs (graphLayout setup.program) Γ)
    (event : (compiledGraph setup deps).EventId)
    (owned : (compiledGraph setup deps).actor? event = some who)
    (notPublication : ¬ ((compiledGraph setup deps).outputLayout event).IsPublication)
    (leftSource rightSource : Config Player L Γ)
    (leftActive : who ∉ leftSource.disqualified) (rightActive : who ∉ rightSource.disqualified)
    (leftGhost rightGhost : setup.programOrderGraph.Config)
    (leftCheckpoint : SourceCheckpoint setup leftSource refs event.val leftGhost)
    (rightCheckpoint : SourceCheckpoint setup rightSource refs event.val rightGhost)
    {leftInputs rightInputs : setup.programOrderGraph.Inputs}
    (leftReach : leftGhost.Reachable leftInputs) (rightReach : rightGhost.Reachable rightInputs)
    (leftClean : leftGhost.NoBindingDisqualifications)
      (rightClean : rightGhost.NoBindingDisqualifications)
    (leftBefore rightBefore : (compiledGraph setup deps).Config)
    (leftReady : leftBefore.cut.Ready event) (rightReady : rightBefore.cut.Ready event)
    (leftFinal rightFinal : (compiledGraph setup deps).Config)
    (leftPath : Relation.ReflTransGen Config.Step leftBefore leftFinal)
    (rightPath : Relation.ReflTransGen Config.Step rightBefore rightFinal)
    (leftMatch : (compiledGraph setup deps).prefixObservation who event
      ((compiledGraph setup deps).playerObserve who leftBefore) =
      setup.programOrderGraph.prefixObservation who event
        (setup.programOrderGraph.playerObserve who leftGhost))
    (rightMatch : (compiledGraph setup deps).prefixObservation who event
      ((compiledGraph setup deps).playerObserve who rightBefore) =
      setup.programOrderGraph.prefixObservation who event
        (setup.programOrderGraph.playerObserve who rightGhost))
    (sameObservation : (compiledGraph setup deps).playerObserve who leftFinal =
      (compiledGraph setup deps).playerObserve who rightFinal) :
    let readChoice := fun final : (compiledGraph setup deps).Config =>
      OwnAction.binding who name payload (decodeActionAt setup.program event final.history)
    (commitSuccessor name guard leftSource (readChoice leftFinal)).view who =
      (commitSuccessor name guard rightSource (readChoice rightFinal)).view who := by
  intro readChoice
  have ghostObservation (ghost : setup.programOrderGraph.Config)
      (checkpoint : ghost.cut.IsPrefix event.val) {inputs : setup.programOrderGraph.Inputs}
      (reachable : ghost.Reachable inputs) (clean : ghost.NoBindingDisqualifications) :
      setup.programOrderGraph.prefixObservation who event
        (setup.programOrderGraph.playerObserve who ghost) =
      setup.programOrderGraph.playerObserve who ghost :=
    (prefixObservation_playerObserve_of_prefix (graph := setup.programOrderGraph)
      who event ghost checkpoint clean).trans
      (normalizeObservation_playerObserve_of_rankOrdered (graph := setup.programOrderGraph) who
        ghost (rankSort_history_of_reachable setup.programOrderGraph_total reachable))
  have leftMatched := leftMatch.trans
    (ghostObservation leftGhost leftCheckpoint.ordered leftReach leftClean)
  have rightMatched := rightMatch.trans
    (ghostObservation rightGhost rightCheckpoint.ordered rightReach rightClean)
  have leftDecoded := checkpoint_observation_at_path_end leftSource refs leftGhost event.val
    leftCheckpoint who event leftBefore leftFinal leftMatched leftPath
  have rightDecoded := checkpoint_observation_at_path_end rightSource refs rightGhost event.val
    rightCheckpoint who event rightBefore rightFinal rightMatched rightPath
  have stores := congrArg EventPlayerObservation.store sameObservation
  have observations : sourceObserve who leftSource.state = sourceObserve who rightSource.state :=
    Option.some.inj (leftDecoded.symm.trans
      ((congrArg (decodeObservation? who refs) stores).trans rightDecoded))
  have finalOwn := congrArg
    (fun observation => ((compiledGraph setup deps).prefixObservation who event
      observation).ownActions)
    sameObservation
  have leftOwn := RevealRelaxedOrdered.prefixOwnActions_eq_of_ready_path relaxed who event
    leftBefore
    leftFinal leftReady owned notPublication leftPath
  have rightOwn := RevealRelaxedOrdered.prefixOwnActions_eq_of_ready_path relaxed who event
    rightBefore
    rightFinal rightReady owned notPublication rightPath
  have histories : leftSource.history who = rightSource.history who := by
    calc
      _ = decodeCompletions setup.program
          ((compiledGraph setup deps).prefixObservation who event
            ((compiledGraph setup deps).playerObserve who leftBefore)).ownActions := by
        rw [congrArg EventPlayerObservation.ownActions leftMatched]
        exact (congrFun leftCheckpoint.history who).symm
      _ = decodeCompletions setup.program
          ((compiledGraph setup deps).prefixObservation who event
            ((compiledGraph setup deps).playerObserve who leftFinal)).ownActions
              :=
        congrArg (decodeCompletions setup.program) leftOwn
      _ = decodeCompletions setup.program
          ((compiledGraph setup deps).prefixObservation who event
            ((compiledGraph setup deps).playerObserve who rightFinal)).ownActions
              :=
        congrArg (decodeCompletions setup.program) finalOwn
      _ = decodeCompletions setup.program
          ((compiledGraph setup deps).prefixObservation who event
            ((compiledGraph setup deps).playerObserve who rightBefore)).ownActions :=
        congrArg (decodeCompletions setup.program) rightOwn.symm
      _ = _ := by
        rw [congrArg EventPlayerObservation.ownActions rightMatched]
        exact congrFun rightCheckpoint.history who
  have finalDisqualifications := congrArg
    (fun observation => ((compiledGraph setup deps).prefixObservation who event
      observation).disqualifications)
    sameObservation
  have leftDisqualifications := RevealRelaxedOrdered.prefixDisqualifications_eq_of_ready_path
      relaxed who event
    leftBefore
    leftFinal leftReady owned notPublication leftPath
  have rightDisqualifications := RevealRelaxedOrdered.prefixDisqualifications_eq_of_ready_path
      relaxed who event
    rightBefore
    rightFinal rightReady owned notPublication rightPath
  have disqualifications : leftSource.disqualifications = rightSource.disqualifications := by
    calc
      _ = ((compiledGraph setup deps).prefixObservation who event
          ((compiledGraph setup deps).playerObserve who leftBefore)).disqualifications :=
        leftCheckpoint.disqualifications.symm.trans
          (congrArg EventPlayerObservation.disqualifications leftMatched).symm
      _ = ((compiledGraph setup deps).prefixObservation who event
          ((compiledGraph setup deps).playerObserve who leftFinal)).disqualifications :=
        leftDisqualifications
      _ = ((compiledGraph setup deps).prefixObservation who event
          ((compiledGraph setup deps).playerObserve who rightFinal)).disqualifications :=
        finalDisqualifications
      _ = ((compiledGraph setup deps).prefixObservation who event
          ((compiledGraph setup deps).playerObserve who rightBefore)).disqualifications :=
            rightDisqualifications.symm
      _ = _ := (congrArg EventPlayerObservation.disqualifications rightMatched).trans
        rightCheckpoint.disqualifications
  have previous : leftSource.view who = rightSource.view who := by
    change DecisionView.mk _ _ _ = DecisionView.mk _ _ _
    rw [observations, disqualifications, histories]
  have chosen : readChoice leftFinal = readChoice rightFinal := by
    dsimp only [readChoice]
    rw [← decodeActionAt_ownCompletions setup.program who event owned
      leftFinal.history leftFinal.history_nodup,
      ← decodeActionAt_ownCompletions setup.program who event owned
        rightFinal.history rightFinal.history_nodup]
    exact congrArg (fun observation => OwnAction.binding who name payload
      (decodeActionAt setup.program event observation.ownActions)) sameObservation
  rw [chosen]
  exact commit_view_eq_of_view_eq guard leftSource rightSource leftActive rightActive previous _

end Vegas
