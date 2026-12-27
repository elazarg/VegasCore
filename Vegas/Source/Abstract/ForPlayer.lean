module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.FailedBindingDeviation
public import GameTheory.Math.Probability.Convergence

@[expose] public section

/-! # Play regular for one player

A configuration is regular for a player (`Vegas.SourceProgram.Config.RegularFor`)
when names are unique, revelations are accounted, every commitment cell of the
player holds a value, the player's revealed commitments publish their bindings,
and every retained guard of the player is predicted to accept its subject's
binding. A regular configuration is regular for every player
(`Vegas.SourceProgram.Config.Regular.regularFor`).

At a configuration regular for a player, the player's attempt opens a value
(`Vegas.SourceProgram.Config.RegularFor.reveal_own`): a reveal completes only
guards of the revealer, and their predictions are exact.

Every source step from a point regular for a player keeps it regular for the
player, or leaves the player owing a failed reveal
(`Vegas.SourceProgram.ProtocolState.regularFor_step`): the player binds a
failure or a value its guard is predicted to reject, or withholds a reveal. So
being regular for a player or owing a failure is closed under every step
(`Vegas.SourceProgram.ProtocolState.regularForOrOwes_step`), whatever the
other players do.
-/

noncomputable section

namespace Vegas.SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace Config

variable {Γ : SourceCtx Player L}

omit [IExpr.ResultTypes L] in
/-- **A configuration regular for one player.** Unique names, accounted
revelations, a value in every commitment cell of the player, the player's
revealed commitments publishing their bindings, and every retained guard of the
player predicted to accept its subject's binding. -/
structure RegularFor (who : Player) (unresolved : Finset VarId) (config : Config Player L Γ) :
    Prop where
  active : who ∉ config.disqualified
  unique : (Γ.map Prod.fst).Nodup
  accounted : Accounted config.revelations unresolved
  bound : ∀ {x : VarId} {payload : L.Ty} (cell : HasVar Γ x (.commitment who payload)),
    ∃ value, config.state.get cell = .success value
  publishes : PublishesBindings who config.revelations config.state
  predicted : ∀ obligation ∈ config.registry, obligation.owner = who → ∀ value,
    config.state.get obligation.source = .success value →
      obligation.clause.predicts (sourceObserve obligation.owner config.state) value = true

variable {config : Config Player L Γ} {unresolved : Finset VarId} {who : Player}

omit [IExpr.ResultTypes L] in
/-- A regular configuration is regular for every player. -/
theorem Regular.regularFor (regular : config.Regular unresolved) (who : Player) :
    config.RegularFor who unresolved where
  active := regular.not_disqualified who
  unique := regular.unique
  accounted := regular.accounted
  bound cell := regular.bound cell
  publishes := regular.publishes who
  predicted obligation member _ value bound := regular.predicted obligation member value bound

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem unique_cons' {name : VarId} {cell : CellTy Player L}
    (fresh : name ∉ Γ.map Prod.fst) (unique : (Γ.map Prod.fst).Nodup) :
    (((name, cell) :: Γ).map Prod.fst).Nodup := by
  simp [fresh, unique]

omit [IExpr.ResultTypes L] in
private theorem RegularFor.predicted_weaken {name : VarId} {cell : CellTy Player L}
    (regular : config.RegularFor who unresolved) (head : CellVal L cell) :
    ∀ obligation ∈ (config.registry.weaken (x := name) (c := cell)), obligation.owner = who →
      ∀ value, (Env.cons head config.state).get obligation.source = .success value →
        obligation.clause.predicts
          (sourceObserve obligation.owner (Env.cons head config.state)) value = true := by
  intro obligation member own value bound
  obtain ⟨original, kept, rfl⟩ := List.mem_map.mp member
  exact (SourceClause.predicts_weaken _ _ _ _).trans
    (regular.predicted original kept own value bound)

omit [IExpr.ResultTypes L] in
theorem RegularFor.sample {name : VarId} {payload : L.Ty}
    (regular : config.RegularFor who unresolved) (fresh : name ∉ Γ.map Prod.fst)
    (value : L.Val payload) :
    (sampleSuccessor name config value).RegularFor who unresolved where
  active := regular.active
  unique := unique_cons' fresh regular.unique
  accounted :=
    Accounted.weaken_noncommitment (by intro _ _ equal; cases equal) regular.accounted
  bound cell := by
    cases cell with
    | there cell => exact regular.bound cell
  publishes := PublishesBindings.weaken _ regular.publishes
  predicted := regular.predicted_weaken _

omit [IExpr.ResultTypes L] in
/-- Another player's binding keeps a configuration regular for the player. -/
theorem RegularFor.commit_other {name : VarId} {owner : Player} {payload : L.Ty}
    (regular : config.RegularFor who unresolved) (fresh : name ∉ Γ.map Prod.fst)
    (guard : SourceGuard L Γ owner name payload) (different : owner ≠ who)
    (choice : Option (PublicationResult (L.Val payload))) :
    (commitSuccessor name guard config choice).RegularFor who (insert name unresolved) where
  active := by
    cases choice with
    | none =>
        rw [commitSuccessor_disqualified_of_omission]
        exact fun member => (Finset.mem_insert.mp member).elim
          (Ne.symm different) regular.active
    | some value =>
        rw [commitSuccessor_disqualified_of_accepted]
        exact regular.active
  unique := unique_cons' fresh regular.unique
  accounted := Accounted.commit fresh regular.accounted
  bound cell := by
    cases cell with
    | here => exact (different rfl).elim
    | there cell => exact regular.bound cell
  publishes := PublishesBindings.weaken _ regular.publishes
  predicted := by
    intro obligation member own bound bindsBound
    rcases List.mem_append.mp member with new | member
    · obtain ⟨clause, listed, rfl⟩ := List.mem_map.mp new
      exact (different own).elim
    · exact regular.predicted_weaken _ obligation member own bound bindsBound

omit [IExpr.ResultTypes L] in
/-- The player's binding of a value its guard is predicted to accept keeps the
configuration regular for the player. -/
theorem RegularFor.commit_own {name : VarId} {payload : L.Ty}
    (regular : config.RegularFor who unresolved) (fresh : name ∉ Γ.map Prod.fst)
    (guard : SourceGuard L Γ who name payload) (value : L.Val payload)
    (accepted : guard.predicts (sourceObserve who config.state) value = true) :
    (commitSuccessor name guard config (some (.success value))).RegularFor who
      (insert name unresolved) where
  active := by rw [commitSuccessor_disqualified_of_accepted]; exact regular.active
  unique := unique_cons' fresh regular.unique
  accounted := Accounted.commit fresh regular.accounted
  bound cell := by
    cases cell with
    | here => exact ⟨value, by simp [commitSuccessor, regular.active]⟩
    | there cell => exact regular.bound cell
  publishes := PublishesBindings.weaken _ regular.publishes
  predicted := by
    intro obligation member own bound bindsBound
    rcases List.mem_append.mp member with new | member
    · obtain ⟨clause, listed, rfl⟩ := List.mem_map.mp new
      simp only [commitSuccessor, regular.active, ite_false,
        Option.getD_some, Env.cons_get_here] at bindsBound
      cases bindsBound
      exact (SourceClause.predicts_weaken _ _ _ _).trans (List.all_eq_true.mp accepted _ listed)
    · exact regular.predicted_weaken _ obligation member own bound bindsBound

omit [IExpr.ResultTypes L] in
/-- The player's binding of a value its guard is predicted to reject leaves the
player indebted. -/
theorem RegularFor.indebted_commit {name : VarId} {payload : L.Ty}
    (regular : config.RegularFor who unresolved) (fresh : name ∉ Γ.map Prod.fst)
    (guard : SourceGuard L Γ who name payload) (value : L.Val payload)
    (rejected : guard.predicts (sourceObserve who config.state) value = false) :
    (commitSuccessor name guard config (some (.success value))).Indebted who
      (insert name unresolved) where
  unique := unique_cons' fresh regular.unique
  accounted := Accounted.commit fresh regular.accounted
  publishes := PublishesBindings.weaken _ regular.publishes
  pending := by
    obtain ⟨clause, listed, rejects⟩ := SourceGuard.exists_rejecting rejected
    exact ⟨⟨who, name, payload, .here, clause.weaken⟩,
      List.mem_append_left _ (List.mem_map_of_mem listed), rfl, rfl, value,
      by simp [commitSuccessor, regular.active],
      (SourceClause.predicts_weaken _ _ _ _).trans rejects⟩

omit [IExpr.ResultTypes L] in
/-- Every obligation a reveal of the player completes accepts the opened
binding. -/
theorem RegularFor.completed_accept {payload : L.Ty} {name published : VarId}
    (regular : config.RegularFor who unresolved)
    (source : HasVar Γ name (.commitment who payload)) :
    (Registry.completedBy (published := published) config.registry config.revelations
        source).all
      (·.accepts (Revelations.reveal (published := published) config.revelations source)
        (Env.cons (Val := CellVal (Player := Player) L) (x := published)
          (τ := .publication payload) (bindingOf config source) config.state)) = true := by
  refine List.all_eq_true.mpr fun completed member => ?_
  obtain ⟨original, filtered, rfl⟩ := List.mem_map.mp member
  have own : original.owner = who := Obligation.owner_eq_of_completedBy original
    config.revelations source (List.mem_filter.mp filtered).2
  subst own
  obtain ⟨value, bound⟩ := regular.bound original.source
  rw [Obligation.accepts_eq_predicts original.weaken _ _
    (Registry.revealed_of_mem_completedBy _ _ _ member)
    (PublishesBindings.reveal regular.unique source _ (fun _ => rfl) regular.publishes)
    (value := value) bound]
  exact (SourceClause.predicts_weaken _ _ _ _).trans
    (regular.predicted original (List.mem_filter.mp filtered).1 rfl value bound)

omit [IExpr.ResultTypes L] in
/-- **The player's attempt opens a value.** At a configuration regular for
the player, its attempt publishes its binding, a value, and keeps the
configuration regular for the player. -/
theorem RegularFor.reveal_own {payload : L.Ty} {name published : VarId}
    (regular : config.RegularFor who unresolved) (fresh : published ∉ Γ.map Prod.fst)
    (source : HasVar Γ name (.commitment who payload)) :
    (revealSuccessor published source config true).RegularFor who (unresolved.erase name) ∧
      ∃ value, (revealSuccessor published source config true).state.get .here =
        .success value := by
  obtain ⟨value, bound⟩ := regular.bound source
  have state : (revealSuccessor published source config true).state =
      Env.cons (Val := CellVal (Player := Player) L) (x := published)
        (τ := .publication payload) (bindingOf config source) config.state := by
    simp only [revealSuccessor, regular.active, ite_false, ite_true,
      regular.completed_accept source]
  refine ⟨{ active := ?_
            unique := unique_cons' fresh regular.unique
            accounted := Accounted.reveal source regular.unique regular.accounted
            bound := ?_
            publishes := ?_
            predicted := ?_ }, value, ?_⟩
  · have opened : (revealSuccessor published source config true).state.get .here =
          .success value := by rw [state]; exact bound
    unfold Config.disqualified
    rw [revealSuccessor_disqualifications, opened]
    simpa only [PublicationResult.isFailure, Bool.false_eq_true, ite_false, ite_self,
      Disqualifications.disqualified_record_none, Config.disqualified] using regular.active
  · intro x σ cell
    cases cell with
    | there cell =>
        rw [state]
        exact regular.bound cell
  · rw [state]
    exact PublishesBindings.reveal regular.unique source _ (fun _ => rfl) regular.publishes
  · rw [state]
    exact regular.predicted_weaken _
  · rw [state]
    exact bound

omit [IExpr.ResultTypes L] in
/-- Another player's reveal keeps a configuration regular for the player. -/
theorem RegularFor.reveal_other {owner : Player} {payload : L.Ty} {name published : VarId}
    (regular : config.RegularFor who unresolved) (fresh : published ∉ Γ.map Prod.fst)
    (source : HasVar Γ name (.commitment owner payload)) (different : owner ≠ who)
    (attempt : Bool) :
    (revealSuccessor published source config attempt).RegularFor who
      (unresolved.erase name) where
  active := by
    unfold Config.disqualified
    rw [revealSuccessor_disqualifications]
    have active : who ∉ config.disqualifications.disqualified := regular.active
    split_ifs <;> simp only [Disqualifications.disqualified_record_none,
      Disqualifications.disqualified_record_some, Finset.mem_insert, not_or]
    all_goals first | exact active | exact ⟨Ne.symm different, active⟩
  unique := unique_cons' fresh regular.unique
  accounted := Accounted.reveal source regular.unique regular.accounted
  bound cell := by
    cases cell with
    | there cell => exact regular.bound cell
  publishes := PublishesBindings.reveal regular.unique source _
    (fun same => (different same).elim) regular.publishes
  predicted := regular.predicted_weaken _

end Config

namespace ProtocolState

/-- **A point regular for one player**: its current configuration is regular
for the player. -/
def RegularFor (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → Prop
  | _, _, .ret _ => fun config => Config.RegularFor who ∅ config
  | _, O, .sample _ _ _ next => Sum.elim (Config.RegularFor who O) (RegularFor who next)
  | _, O, .commit _ _ _ _ next => Sum.elim (Config.RegularFor who O) (RegularFor who next)
  | _, O, .reveal _ _ _ _ _ _ next =>
      Sum.elim (Config.RegularFor who O) (RegularFor who next)

theorem regularFor_entry {who : Player} {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ)
    (regular : config.RegularFor who O) : RegularFor who program (entry program config) := by
  cases program <;> exact regular

/-- A point of the abstract game is regular for every player. -/
theorem regularFor_of_regular (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    Regular program state → RegularFor who program state
  | _, _, .ret _, _, regular => regular.regularFor who
  | _, _, .sample _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.regularFor who
      | inr rest => exact regularFor_of_regular who next rest regular
  | _, _, .commit _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.regularFor who
      | inr rest => exact regularFor_of_regular who next rest regular
  | _, _, .reveal _ _ _ _ _ _ next, state, regular => by
      cases state with
      | inl _ => exact regular.1.regularFor who
      | inr rest => exact regularFor_of_regular who next rest regular.2

/-- **Regular for a player or owing.** Every source step, whatever anyone plays,
from a point regular for a player keeps it regular for the player or leaves
the player owing a failed reveal. -/
theorem regularFor_step (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    (joint : Player → Option (OwnAction Player L)) → (target : ProtocolState program) →
    RegularFor who program state → target ∈ (step program state joint).support →
      RegularFor who program target ∨ OwesFailure who program target
  | _, _, .ret _, _, _, _, regular, reached => by
      rw [step, PMF.mem_support_pure_iff] at reached
      rw [reached]
      exact Or.inl regular
  | _, _, .sample _ fresh _ next, state, joint, target, regular, reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image] at reached
          obtain ⟨value, _, rfl⟩ := reached
          exact Or.inl (regularFor_entry next _ (Config.RegularFor.sample regular fresh value))
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          exact regularFor_step who next rest joint after regular supported
  | _, _, .commit (payload := payload) name owner fresh guard next, state, joint, target,
      regular, reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          generalize OwnAction.binding owner name payload (joint owner) = choice
          by_cases same : owner = who
          · subst same
            cases choice with
            | none => exact Or.inr (Or.inr (failedBinding_entry next _
                (Config.failedBinding_omission config regular.unique fresh guard _)))
            | some result =>
                cases result with
                | failure => exact Or.inr (Or.inr (failedBinding_entry next _
                    (Config.failedBinding_commit config regular.unique fresh guard _)))
                | success value =>
                    cases predicted : guard.predicts (sourceObserve owner config.state) value with
                    | true =>
                        exact Or.inl (regularFor_entry next _
                          (Config.RegularFor.commit_own regular fresh guard value predicted))
                    | false =>
                        exact Or.inr (Or.inl (indebted_entry next _
                          (Config.RegularFor.indebted_commit regular fresh guard value
                            predicted)))
          · exact Or.inl (regularFor_entry next _
              (Config.RegularFor.commit_other regular fresh guard same choice))
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          exact regularFor_step who next rest joint after regular supported
  | _, _, .reveal published owner name fresh source _ next, state, joint, target, regular,
      reached => by
      cases state with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
          subst reached
          generalize OwnAction.attempt (joint owner) = attempt
          by_cases same : owner = who
          · subst same
            cases attempt with
            | true =>
                exact Or.inl (regularFor_entry next _
                  (Config.RegularFor.reveal_own regular fresh source).1)
            | false =>
                refine Or.inr (Or.inl (Or.inl ⟨rfl, ?_⟩))
                rw [base_entry]
                exact revealSuccessor_result_of_withholding published source _
          · exact Or.inl (regularFor_entry next _
              (Config.RegularFor.reveal_other regular fresh source same attempt))
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨after, supported, rfl⟩ := reached
          rcases regularFor_step who next rest joint after regular supported with
            kept | indebted | failed
          · exact Or.inl kept
          · exact Or.inr (Or.inl (Or.inr indebted))
          · exact Or.inr (Or.inr (Or.inr failed))

/-- **Regular for a player or owing is closed under every step.** -/
theorem regularForOrOwes_step (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (state : ProtocolState program)
    (joint : Player → Option (OwnAction Player L)) (target : ProtocolState program)
    (holds : RegularFor who program state ∨ OwesFailure who program state)
    (reached : target ∈ (step program state joint).support) :
    RegularFor who program target ∨ OwesFailure who program target := by
  rcases holds with regular | owed
  · exact regularFor_step who program state joint target regular reached
  · exact Or.inr (owesFailure_step who program state joint target owed reached)

end ProtocolState

end Vegas.SourceProgram
