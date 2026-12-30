module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Decoding.Basic
public import Vegas.Compile.Policy.Basic
public import Vegas.Source.Abstract.Forfeit
public import Vegas.EventGraph.Failure.PublicationDecision

@[expose] public section

/-! # Failed publications in the terminal configuration

A reveal event's output is read back as the publication variable its reveal writes.
A failed output at a player's reveal event therefore counts as a failed reveal
of that player in the decoded public outcome.
-/

noncomputable section

namespace Vegas

open Vegas.EventGraph SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [R : IExpr.ResultTypes L]

omit [DecidableEq Player] R in
private theorem fieldRef_heq_of_field_eq {Field : Type}
    {layout : Field → EventField Player L} {first second : EventField Player L}
    (left : FieldRef layout first) (right : FieldRef layout second)
    (same : left.field = right.field) : first = second ∧ HEq left right := by
  obtain ⟨leftField, leftEq⟩ := left
  obtain ⟨rightField, rightEq⟩ := right
  change leftField = rightField at same
  subst same
  have kinds : first = second := leftEq.symm.trans rightEq
  subst kinds
  exact ⟨rfl, HEq.rfl⟩

/-- Terminal references of an earlier variable are the references it started with. -/
theorem terminalRefsWith_get_terminalRef {Field : Type} [DecidableEq Field]
    {layout : Field → EventField Player L} {name : VarId} {kind : VarTy Player L} :
    {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → (refs : ContextRefs layout Γ) →
    (outputs : ∀ event, FieldRef layout (outputLayout program event)) →
    (source : HasVar Γ name kind) →
      (terminalRefsWith program refs outputs).get (terminalRef program source) =
        refs.get source
  | _, _, .ret _, _, _, _ => rfl
  | _, _, .sample _ _ _ next, _, _, source =>
      terminalRefsWith_get_terminalRef next _ _ (.there source)
  | _, _, .commit _ _ _ _ next, _, _, source =>
      terminalRefsWith_get_terminalRef next _ _ (.there source)
  | _, _, .reveal _ _ _ _ _ _ next, _, _, source =>
      terminalRefsWith_get_terminalRef next _ _ (.there source)

/-- Every reveal event has a reveal variable of the same owner whose terminal
reference is the event's output field. -/
theorem exists_revealVar_of_event {Field : Type} [DecidableEq Field]
    {layout : Field → EventField Player L} :
    {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → (refs : ContextRefs layout Γ) →
    (outputs : ∀ event, FieldRef layout (outputLayout program event)) →
    (event : Fin (eventCount program)) → (who : Player) →
    (outputLayout program event).IsPublication → eventOwner? program event = some who →
      ∃ var ∈ revealVars program, var.owner = who ∧
        ((terminalRefsWith program refs outputs).get var.var).field = (outputs event).field
  | _, _, .ret _, _, _, event, _, _, _ => nomatch event
  | _, _, .sample _ _ _ next, refs, outputs, event, who, publication, owned => by
      cases event using Fin.cases with
      | zero => exact publication.elim
      | succ tail =>
          exact exists_revealVar_of_event next _ _ tail who publication owned
  | _, _, .commit _ _ _ _ next, refs, outputs, event, who, publication, owned => by
      cases event using Fin.cases with
      | zero => exact publication.elim
      | succ tail =>
          exact exists_revealVar_of_event next _ _ tail who publication owned
  | _, _, .reveal _ owner _ _ _ _ next, refs, outputs, event, who, publication, owned => by
      cases event using Fin.cases with
      | zero =>
          refine ⟨_, List.mem_cons_self, Option.some.inj owned, ?_⟩
          change ((terminalRefsWith next _ _).get (terminalRef next .here)).field = _
          rw [terminalRefsWith_get_terminalRef (Field := Field) next _ _ HasVar.here]
          rfl
      | succ tail =>
          obtain ⟨var, member, varOwner, field⟩ :=
            exists_revealVar_of_event (layout := layout) next _ _ tail who publication owned
          exact ⟨var, List.mem_cons_of_mem _ member, varOwner, field⟩

/-- Every reveal variable is written by a reveal event of the same owner, whose output field is
the variable's terminal reference. -/
theorem exists_event_of_revealVar {Field : Type} [DecidableEq Field]
    {layout : Field → EventField Player L} :
    {Γ : SourceCtx Player L} → {openNames : Finset VarId} →
    (program : SourceProgram Player L Γ openNames) → (refs : ContextRefs layout Γ) →
    (outputs : ∀ event, FieldRef layout (outputLayout program event)) →
    (var : RevealVar program.terminalCtx) → var ∈ revealVars program →
      ∃ event : Fin (eventCount program), (outputLayout program event).IsPublication ∧
        eventOwner? program event = some var.owner ∧
        ((terminalRefsWith program refs outputs).get var.var).field = (outputs event).field
  | _, _, .ret _, _, _, _, member => nomatch member
  | _, _, .sample _ _ _ next, _, _, var, member =>
      let ⟨event, found⟩ := exists_event_of_revealVar (layout := layout) next _ _ var member
      ⟨event.succ, found⟩
  | _, _, .commit _ _ _ _ next, _, _, var, member =>
      let ⟨event, found⟩ := exists_event_of_revealVar (layout := layout) next _ _ var member
      ⟨event.succ, found⟩
  | _, _, .reveal _ _ _ _ _ _ next, refs, outputs, var, member => by
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨⟨0, Nat.succ_pos _⟩, trivial, rfl, ?_⟩
        change ((terminalRefsWith next _ _).get (terminalRef next .here)).field = _
        rw [terminalRefsWith_get_terminalRef (Field := Field) next _ _ HasVar.here]
        rfl
      · obtain ⟨event, found⟩ := exists_event_of_revealVar (layout := layout) next _ _ var later
        exact ⟨event.succ, found⟩

omit [DecidableEq Player] R in
private theorem get?_heq {Field : Type} {layout : Field → EventField Player L}
    {first second : EventField Player L} (left : FieldRef layout first)
    (right : FieldRef layout second) (kinds : first = second) (same : HEq left right)
    (store : Store layout) : HEq (left.get? store) (right.get? store) := by
  subst kinds
  rw [eq_of_heq same]

omit [DecidableEq Player] R in
private theorem failed_of_heq {first second : EventField Player L} (kinds : first = second)
    (left : Option first.Value) (right : Option second.Value) (same : HEq left right)
    (failed : ∃ value, right = some value ∧ EventGraph.EventField.FailedValue second value) :
    ∃ value, left = some value ∧ EventGraph.EventField.FailedValue first value := by
  subst kinds
  rw [eq_of_heq same]
  exact failed

/-- **Failed publications are failed reveals.** In a terminal configuration of
the compiled graph, a failed output at a reveal event of a player counts as a
failed reveal of that player in the decoded public outcome. -/
theorem failedReveals_pos_of_failed_output {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (result : {config : (toProgramOrderGraph program).Config // config.cut.Terminal})
    (event : (toProgramOrderGraph program).EventId) (who : Player)
    (publication : ((toProgramOrderGraph program).outputLayout event).IsPublication)
    (owned : eventOwner? program event = some who)
    (failed : ∃ value, result.1.outputs event = some value ∧
      EventGraph.EventField.FailedValue _ value) :
    1 ≤ failedReveals program who (publicOutcome program (terminalConfig program result)) := by
  obtain ⟨var, member, varOwner, field⟩ := exists_revealVar_of_event program
    (ContextRefs.initial Γ (outputLayout program)) (outputRef program) event who publication owned
  obtain ⟨state, decoded, agrees⟩ := exists_decodeState_agrees (terminalRefs program)
    result.1.store (fun field => result.1.store_available_of_terminal result.2 field)
  have stateEq : terminalState program result = state := by
    unfold terminalState
    simp only [decoded, Option.get_some]
  have read := agrees var.var
  obtain ⟨kinds, sameRef⟩ := fieldRef_heq_of_field_eq ((terminalRefs program).get var.var)
    (outputRef program event) field
  have reads := get?_heq _ _ kinds sameRef result.1.store
  rw [read] at reads
  obtain ⟨value, valueEq, valueFailed⟩ := failed_of_heq kinds _ _ reads failed
  have varFailed : (state.get var.var).isFailure = true := by
    have same : varValue (state.get var.var) = value := Option.some.inj valueEq
    rw [← same] at valueFailed
    exact valueFailed
  unfold failedReveals
  apply List.length_pos_of_mem (a := var)
  rw [List.mem_filter]
  refine ⟨member, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, varOwner, true_and]
  unfold RevealVar.failed
  change (!(R.valueEquiv var.payload ((sourcePublicEnv (terminalState program result)).get
    (publicRef var.var))).isSuccess) = true
  rw [stateEq, sourcePublicEnv_get_publicRef, Equiv.apply_symm_apply]
  cases stored : state.get var.var with
  | failure => rfl
  | success inner =>
      rw [stored] at varFailed
      simp [PublicationResult.isFailure] at varFailed

/-- **Failed reveals are failed publications.** A failed reveal in the decoded public outcome of a
terminal configuration is a failed output at a reveal event of the same player. -/
theorem exists_failed_output_of_failedReveals {Γ : SourceCtx Player L}
    {openNames : Finset VarId} (program : SourceProgram Player L Γ openNames)
    (result : {config : (toProgramOrderGraph program).Config // config.cut.Terminal})
    (who : Player)
    (failed : 1 ≤ failedReveals program who (publicOutcome program
      (terminalConfig program result))) :
    ∃ event : (toProgramOrderGraph program).EventId,
      ((toProgramOrderGraph program).outputLayout event).IsPublication ∧
      eventOwner? program event = some who ∧
      ∃ value, result.1.outputs event = some value ∧
        EventGraph.EventField.FailedValue _ value := by
  obtain ⟨var, member⟩ := List.exists_mem_of_length_pos failed
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at member
  obtain ⟨member, varOwner, varFailed⟩ := member
  obtain ⟨event, publication, owned, field⟩ := exists_event_of_revealVar program
    (ContextRefs.initial Γ (outputLayout program)) (outputRef program) var member
  obtain ⟨state, decoded, agrees⟩ := exists_decodeState_agrees (terminalRefs program)
    result.1.store (fun field => result.1.store_available_of_terminal result.2 field)
  have stateEq : terminalState program result = state := by
    unfold terminalState
    simp only [decoded, Option.get_some]
  have read := agrees var.var
  obtain ⟨kinds, sameRef⟩ := fieldRef_heq_of_field_eq ((terminalRefs program).get var.var)
    (outputRef program event) field
  have reads := get?_heq _ _ kinds sameRef result.1.store
  rw [read] at reads
  refine ⟨event, publication, owned.trans (congrArg some varOwner),
    failed_of_heq kinds.symm _ _ reads.symm ⟨_, rfl, ?_⟩⟩
  unfold RevealVar.failed at varFailed
  change (!(R.valueEquiv var.payload ((sourcePublicEnv (terminalState program result)).get
    (publicRef var.var))).isSuccess) = true at varFailed
  rw [stateEq, sourcePublicEnv_get_publicRef, Equiv.apply_symm_apply] at varFailed
  change (state.get var.var).isFailure = true
  cases stored : state.get var.var with
  | failure => rfl
  | success inner =>
      rw [stored] at varFailed
      simp [PublicationResult.isSuccess] at varFailed

end Vegas
