module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Policy.Basic
public import Vegas.EventGraph.Failure.PublicationDecision
public import Vegas.Source.Choice.Attempt

@[expose] public section

/-! # Source policies that attempt every reveal compile to opening kernels

At every active own publication, a source policy that attempts every reveal compiles to the
point mass that opens. This holds for arbitrary observations, including those
whose partial source-view decoder fails, and is independent of graph dependencies.
-/

noncomputable section

namespace Vegas

open EventGraph SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A law on booleans that never yields `false` is the point mass at `true`. -/
private theorem pmf_bool_eq_pure_true (law : PMF Bool) (never : false ∉ law.support) :
    law = PMF.pure true := by
  have falseZero : law false = 0 := (PMF.apply_eq_zero_iff law false).mpr never
  have total := law.tsum_coe
  rw [tsum_bool, falseZero, zero_add] at total
  ext choice
  cases choice
  · simp [falseZero]
  · simp [total]

/-- The compiled table of a policy that attempts every reveal opens at every active own publication.
-/
theorem compilePolicyTable_publication {Field : Type}
    {layout : Field → Vegas.EventGraph.EventField Player L} :
    ∀ {Γ : SourceCtx Player L} {openNames : Finset VarId}
      (program : SourceProgram Player L Γ openNames) (refs : ContextRefs layout Γ)
      (outputs : ∀ event, Vegas.EventGraph.FieldRef layout (outputLayout program event))
      (who : Player) (policy : BehavioralPolicy who program)
      (_attempting : Attempting program policy)
      (event : Fin (eventCount program))
      (publication : (outputLayout program event).IsPublication)
      (_owned : eventOwner? program event = some who) (store : Vegas.EventGraph.Store layout)
      (disqualifications : Disqualifications Player) (history : List (OwnAction Player L))
      (_active : who ∉ disqualifications.disqualified),
      compilePolicyTable program refs outputs who policy event store disqualifications history =
        PMF.pure (EventField.openAction _ publication)
  | _, _, .ret _, _, _, _, _, _, event, _, _, _, _, _, _ => nomatch event
  | _, _, .sample _ _ _ next, refs, outputs, who, policy, attempting, event, publication, owned,
      store, disqualifications, history, active => by
      cases event using Fin.cases with
      | zero => exact publication.elim
      | succ tail =>
          exact compilePolicyTable_publication next _ _ who policy attempting tail publication
            owned store disqualifications history active
  | _, _, .commit _ _ _ _ next, refs, outputs, who, policy, attempting, event, publication, owned,
      store, disqualifications, history, active => by
      cases event using Fin.cases with
      | zero => exact publication.elim
      | succ tail =>
          exact compilePolicyTable_publication next _ _ who policy.2 attempting tail publication
            owned store disqualifications history active
  | _, _, .reveal _ owner _ _ _ _ next, refs, outputs, who, policy, attempting, event,
      publication, owned, store, disqualifications, history, active => by
      cases event using Fin.cases with
      | zero =>
          have same : owner = who := Option.some.inj owned
          cases decoded : decodeObservation? who refs store with
          | some observation =>
              exact (compilePolicyTable_reveal_of_decode refs outputs policy same store
                disqualifications
                active history observation decoded).trans
                  (pmf_bool_eq_pure_true _
                    (attempting.1 same ⟨observation, disqualifications, history⟩ active))
          | none =>
              exact compilePolicyTable_reveal_of_decode_none refs outputs policy same store
                disqualifications
                active history decoded
      | succ tail =>
          exact compilePolicyTable_publication next _ _ who policy.2 attempting.2 tail
            publication owned store disqualifications history active

/-- A source policy that attempts every reveal compiles to a kernel that opens, as a point mass,
at every active publication of its owner. -/
theorem compileEventPolicy_publication {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (who : Player)
    (policy : BehavioralPolicy who program) (attempting : Attempting program policy)
    (event : (toProgramOrderGraph program).EventId)
    (actor : (toProgramOrderGraph program).actor? event = some who)
    (publication : ((toProgramOrderGraph program).outputLayout event).IsPublication)
    (observation : (toProgramOrderGraph program).PlayerObservation who)
    (active : who ∉ observation.disqualified) :
    compileEventPolicy program who policy event actor observation active =
      PMF.pure (EventField.openAction _ publication) :=
  compilePolicyTable_publication program _ _ who policy attempting event publication
    ((eventOwner?_eq_actor program event).trans actor) _ _ _ active

/-- Forcing the source attempts leaves every compiled nonpublication kernel unchanged. -/
theorem compilePolicyTable_forceAttempt_of_not_publication {Field : Type}
    {layout : Field → EventField Player L} :
    ∀ {Γ : SourceCtx Player L} {names : Finset VarId}
      (program : SourceProgram Player L Γ names) (refs : ContextRefs layout Γ)
      (outputs : ∀ event, FieldRef layout (outputLayout program event)) (who : Player)
      (policy : BehavioralPolicy who program) (event : Fin (eventCount program))
      (_plain : ¬ (outputLayout program event).IsPublication) (store : Store layout)
      (disqualifications : Disqualifications Player) (history : List (OwnAction Player L)),
      compilePolicyTable program refs outputs who (policy.forceAttempt program) event store
        disqualifications history = compilePolicyTable program refs outputs who policy event store
          disqualifications
          history
  | _, _, .ret _, _, _, _, _, event, _, _, _, _ => nomatch event
  | _, _, .sample _ _ _ next, refs, outputs, who, policy, event, plain, store, disqualifications,
      history => by
      cases event using Fin.cases with
      | zero => rfl
      | succ tail =>
          exact compilePolicyTable_forceAttempt_of_not_publication next _ _ who policy tail plain
            store disqualifications history
  | _, _, .commit _ _ _ _ next, refs, outputs, who, policy, event, plain, store, disqualifications,
      history => by
      cases event using Fin.cases with
      | zero => rfl
      | succ tail =>
          exact compilePolicyTable_forceAttempt_of_not_publication next _ _ who policy.2 tail plain
            store disqualifications history
  | _, _, .reveal _ _ _ _ _ _ next, refs, outputs, who, policy, event, plain, store,
    disqualifications,
      history => by
      cases event using Fin.cases with
      | zero => exact (plain trivial).elim
      | succ tail =>
          exact compilePolicyTable_forceAttempt_of_not_publication next _ _ who policy.2 tail plain
            store disqualifications history

/-- Forcing the source attempts does not change an owned nonpublication activation. -/
theorem compileEventPolicy_forceAttempt_of_not_publication
    {Γ : SourceCtx Player L} {names : Finset VarId}
    (program : SourceProgram Player L Γ names) (who : Player)
    (policy : BehavioralPolicy who program) (event : (toProgramOrderGraph program).EventId)
    (actor : (toProgramOrderGraph program).actor? event = some who)
    (plain : ¬ ((toProgramOrderGraph program).outputLayout event).IsPublication)
    (observation : (toProgramOrderGraph program).PlayerObservation who)
    (active : who ∉ observation.disqualified) :
    compileEventPolicy program who (policy.forceAttempt program) event actor observation active =
      compileEventPolicy program who policy event actor observation active :=
  compilePolicyTable_forceAttempt_of_not_publication program _ _ who policy event plain _ _ _

end Vegas
