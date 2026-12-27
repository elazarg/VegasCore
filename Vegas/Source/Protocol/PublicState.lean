module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.Disqualification
public import Vegas.Source.Protocol.Evaluation
public import Vegas.Source.Language.PublicObservation
public import Vegas.Source.Protocol.ObservationRecall
public import Vegas.Source.Protocol.SetupRecall

@[expose] public section

/-! # The public part of a source state

Everyone sees the instruction that comes next, the public cells and the record of failures
(`Vegas.SourceProgram.ProtocolState.shown`). Everything else that a player knows follows from
what it did itself. A step changes the public part by a law that depends on the public part
and on what its actor knows.
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-! ## Configurations -/

/-- The public cells and the record of failures. -/
abbrev PublicView (Γ : SourceCtx Player L) :=
  Env L.Val (SourcePublicCtx L Γ) × Disqualifications Player

section Configurations

variable {Γ : SourceCtx Player L} {name : VarId} {payload : L.Ty} {owner : Player}

def Config.shown (config : Config Player L Γ) : PublicView Γ :=
  (sourcePublicEnv config.state, config.disqualifications)

theorem Config.shown_eq {who : Player} {first second : Config Player L Γ}
    (same : first.view who = second.view who) : first.shown = second.shown := by
  have observed := congrArg DecisionView.observation same
  refine Prod.ext (sourcePublicEnv_congr _ _ (fun cell => ?_) fun cell =>
    sourceObserve_publication_eq observed cell) (congrArg DecisionView.disqualifications same)
  exact congrArg (fun observation => observation.cells _ _ cell) observed

/-- A player cannot tell the configurations apart. The checks that are still due and the
published cells depend on the instruction only. -/
def Config.Alike (who : Player) (first second : Config Player L Γ) : Prop :=
  first.view who = second.view who ∧
    (first.registry, @first.revelations) = (second.registry, @second.revelations)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem cons_eq {Ty : Type} {Val : Ty → Type} {Δ : Ctx Ty} {x : VarId} {τ : Ty}
    {value value' : Val τ} {rest rest' : Env Val Δ}
    (same : (Env.cons value rest : Env Val ((x, τ) :: Δ)) = Env.cons value' rest') :
    value = value' ∧ rest = rest' :=
  ⟨congrArg (fun env : Env Val ((x, τ) :: Δ) => env.get .here) same,
    funext fun _ => funext fun _ => funext fun member =>
      congrArg (fun env : Env Val ((x, τ) :: Δ) => env.get (.there member)) same⟩

omit [IExpr.ResultTypes L] in
private theorem observe_cons {who : Player} {cell : CellTy Player L}
    {value value' : CellVal L cell} {first second : State L Γ}
    (rest : sourceObserve who first = sourceObserve who second)
    (here : (sourceObserve who (Env.cons (x := name) value first)).cells name cell .here =
      (sourceObserve who (Env.cons (x := name) value' second)).cells name cell .here) :
    sourceObserve who (Env.cons (x := name) value first) =
      sourceObserve who (Env.cons (x := name) value' second) := by
  refine congrArg SourceObservation.mk (funext fun x => funext fun kind => funext fun member => ?_)
  cases member with
  | here => exact here
  | there member =>
      have seen := congrArg (fun observation => observation.cells x kind member) rest
      cases kind <;> exact seen

omit [DecidableEq Player] in
private theorem shown_sample (config : Config Player L Γ) (value : L.Val payload) :
    (sampleSuccessor name config value).shown =
      (Env.cons value config.shown.1, config.shown.2.record none) := rfl

private theorem shown_commit (guard : SourceGuard L Γ owner name payload)
    (config : Config Player L Γ) (choice : Option (PublicationResult (L.Val payload))) :
    (commitSuccessor name guard config choice).shown = (config.shown.1, config.shown.2.record
      (if owner ∈ config.shown.2.disqualified then none
        else if choice.isNone then some owner else none)) := by
  refine Prod.ext rfl (congrArg config.disqualifications.record ?_)
  split_ifs <;> simp_all [Config.shown, Config.disqualified]

/-- What a reveal publishes. -/
private def outcome {published : VarId} (source : HasVar Γ name (.commitment owner payload))
    (config : Config Player L Γ) (disclose : Bool) : PublicationResult (L.Val payload) :=
  (revealSuccessor published source config disclose).state.get .here

private theorem shown_reveal {published : VarId}
    (source : HasVar Γ name (.commitment owner payload)) (config : Config Player L Γ)
    (disclose : Bool) :
    (revealSuccessor published source config disclose).shown =
      (Env.cons ((IExpr.ResultTypes.valueEquiv payload).symm
          (outcome (published := published) source config disclose)) config.shown.1,
        config.shown.2.record (if owner ∈ config.shown.2.disqualified then none else
          if (outcome (published := published) source config disclose).isFailure then some owner
          else none)) := rfl

private theorem outcome_eq {published : VarId} (source : HasVar Γ name (.commitment owner payload))
    {first second : Config Player L Γ} (shown : first.shown = second.shown)
    (alike : owner ∉ first.disqualified → first.Alike owner second) (disclose : Bool) :
    outcome (published := published) source first disclose =
      outcome (published := published) source second disclose := by
  have disqualified : first.disqualified = second.disqualified :=
    congrArg (fun view => view.2.disqualified) shown
  by_cases inactive : owner ∈ first.disqualified
  · have failure (config : Config Player L Γ) (inactive : owner ∈ config.disqualified) :
        outcome (published := published) source config disclose = .failure := by
      simp [outcome, revealSuccessor, Env.get, Env.cons, inactive]
    rw [failure first inactive, failure second (disqualified ▸ inactive)]
  · obtain ⟨view, standing⟩ := alike inactive
    have observed := congrArg DecisionView.observation view
    obtain ⟨state, registry, revelations, history, disqualifications⟩ := first
    obtain ⟨state', registry', revelations', history', disqualifications'⟩ := second
    cases standing
    change sourceObserve owner state = sourceObserve owner state' at observed
    change owner ∉ disqualifications.disqualified at inactive
    change disqualifications.disqualified = disqualifications'.disqualified at disqualified
    have accepts (proposal : PublicationResult (L.Val payload))
        (obligation : Obligation ((published, .publication payload) :: Γ)) :
        obligation.accepts (Revelations.reveal revelations source) (Env.cons proposal state) =
          obligation.accepts (Revelations.reveal revelations source)
            (Env.cons proposal state') := by
      refine Obligation.accepts_congr _ _ _ _ (fun cell => ?_) fun cell => ?_
      · cases cell with
        | there cell =>
            exact congrArg (fun observation => observation.cells _ (.publicData _) cell) observed
      · cases cell with
        | here => rfl
        | there cell => exact sourceObserve_publication_eq observed cell
    simp only [outcome, revealSuccessor, Config.disqualified, ← disqualified, ite_eq_right inactive,
      sourceObserve_ownCommitment_eq observed source, accepts]
    rfl

omit [IExpr.ResultTypes L] in
private theorem Config.Alike.mk' {who : Player} {first second : Config Player L Γ}
    (observed : sourceObserve who first.state = sourceObserve who second.state)
    (disqualifications : first.disqualifications = second.disqualifications)
    (history : first.history who = second.history who)
    (standing : (first.registry, @first.revelations) = (second.registry, @second.revelations)) :
    first.Alike who second :=
  ⟨by unfold Config.view; rw [observed, disqualifications, history], standing⟩

omit [IExpr.ResultTypes L] in
private theorem Config.Alike.sample {who : Player} {first second : Config Player L Γ}
    (alike : first.Alike who second) (value : L.Val payload) :
    (sampleSuccessor name first value).Alike who (sampleSuccessor name second value) :=
  .mk' (observe_cons (congrArg DecisionView.observation alike.1) rfl)
    (congrArg (fun view => view.disqualifications.record none) alike.1)
    (congrArg DecisionView.history alike.1)
    (congrArg (fun standing : Registry Γ × Revelations Γ =>
      (standing.1.weaken, @Revelations.weaken _ _ _ _ _ standing.2)) alike.2)

omit [IExpr.ResultTypes L] in
private theorem Config.Alike.commit {who : Player} {first second : Config Player L Γ}
    (alike : first.Alike who second) (guard : SourceGuard L Γ owner name payload)
    {choice choice' : Option (PublicationResult (L.Val payload))}
    (own : owner = who → choice = choice')
    (failures : (commitSuccessor name guard first choice).disqualifications =
      (commitSuccessor name guard second choice').disqualifications) :
    (commitSuccessor name guard first choice).Alike who
      (commitSuccessor name guard second choice') := by
  have disqualified : first.disqualified = second.disqualified :=
    congrArg DecisionView.disqualified alike.1
  have history : first.history who = second.history who := congrArg DecisionView.history alike.1
  refine .mk' (observe_cons (congrArg DecisionView.observation alike.1) ?_) failures ?_
    (congrArg (fun standing : Registry Γ × Revelations Γ =>
      (guard.obligations ++ standing.1.weaken, @Revelations.weaken _ _ _ _ _ standing.2)) alike.2)
  · by_cases same : owner = who
    · obtain rfl := own same
      simp only [sourceObserve_commitment, disqualified]
      rfl
    · simp only [sourceObserve_commitment, ite_eq_right same]
  · simp only [commitSuccessor, disqualified]
    by_cases same : who = owner
    · subst same
      obtain rfl := own rfl
      split_ifs <;> simp [history]
    · split_ifs <;> simp [history, Function.update_of_ne same]

omit [IExpr.ResultTypes L] in
private theorem Config.Alike.reveal {who : Player} {published : VarId}
    {first second : Config Player L Γ} (alike : first.Alike who second)
    (source : HasVar Γ name (.commitment owner payload)) {disclose disclose' : Bool}
    (own : owner = who → disclose = disclose')
    (outcomes : outcome (published := published) source first disclose =
      outcome (published := published) source second disclose')
    (failures : (revealSuccessor published source first disclose).disqualifications =
      (revealSuccessor published source second disclose').disqualifications) :
    (revealSuccessor published source first disclose).Alike who
      (revealSuccessor published source second disclose') := by
  have disqualified : first.disqualified = second.disqualified :=
    congrArg DecisionView.disqualified alike.1
  have history : first.history who = second.history who := congrArg DecisionView.history alike.1
  refine .mk' (observe_cons (congrArg DecisionView.observation alike.1) outcomes) failures ?_
    (congrArg (fun standing : Registry Γ × Revelations Γ =>
      (standing.1.weaken, @Revelations.reveal _ _ _ _ _ _ _ standing.2 source)) alike.2)
  simp only [revealSuccessor, disqualified]
  by_cases same : who = owner
  · subst same
    obtain rfl := own rfl
    split_ifs <;> simp [history]
  · split_ifs <;> simp [history, Function.update_of_ne same]

end Configurations

/-! ## Actions -/

namespace OwnAction

/-- What a player does if it does not fail. To omit a commitment or a disclosure is to fail. -/
def sent : OwnAction Player L → Option (OwnAction Player L)
  | .commit _ _ _ none => none
  | .reveal _ _ false => none
  | action => some action

omit [IExpr.ResultTypes L] [DecidableEq Player] in
theorem binding_of_sent {action : OwnAction Player L} (fails : action.sent = none)
    (owner : Player) (name : VarId) (payload : L.Ty) :
    binding owner name payload (some action) = none := by
  unfold binding
  split_ifs with found
  · have nothing := (congrArg sent (Option.some.inj found.choose_spec)).symm.trans fails
    generalize found.choose = choice at nothing
    cases choice
    · rfl
    · cases nothing
  · rfl

omit [IExpr.ResultTypes L] [DecidableEq Player] in
theorem disclosure_of_sent {action : OwnAction Player L} (fails : action.sent = none) :
    disclosure (some action) = false := by
  match action with
  | .commit _ _ _ none | .reveal _ _ false => rfl

end OwnAction

/-! ## States -/

/-- What everyone sees of a state. -/
abbrev PublicState : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    SourceProgram Player L Γ O → Type
  | Γ, _, .ret _ => PublicView Γ
  | Γ, _, .sample _ _ _ next => PublicView Γ ⊕ PublicState next
  | Γ, _, .commit _ _ _ _ next => PublicView Γ ⊕ PublicState next
  | Γ, _, .reveal _ _ _ _ _ _ next => PublicView Γ ⊕ PublicState next

def PublicState.entry : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → PublicView Γ → PublicState program
  | _, _, .ret _, view => view
  | _, _, .sample _ _ _ _, view => .inl view
  | _, _, .commit _ _ _ _ _, view => .inl view
  | _, _, .reveal _ _ _ _ _ _ _, view => .inl view

theorem PublicState.entry_injective {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) : Function.Injective (entry program) := by
  cases program <;> intro first second same <;> cases same <;> rfl

/-- The players that have failed. -/
def PublicState.disqualified : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → PublicState program → Finset Player
  | _, _, .ret _ => fun view => view.2.disqualified
  | _, _, .sample _ _ _ next =>
      Sum.elim (fun view => view.2.disqualified) (PublicState.disqualified next)
  | _, _, .commit _ _ _ _ next =>
      Sum.elim (fun view => view.2.disqualified) (PublicState.disqualified next)
  | _, _, .reveal _ _ _ _ _ _ next =>
      Sum.elim (fun view => view.2.disqualified) (PublicState.disqualified next)

namespace ProtocolState

/-- The public part of a state. -/
def shown : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → PublicState program
  | _, _, .ret _ => Config.shown
  | _, _, .sample _ _ _ next => Sum.map Config.shown (shown next)
  | _, _, .commit _ _ _ _ next => Sum.map Config.shown (shown next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.map Config.shown (shown next)

/-- What a player has done. -/
def ownHistory (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → List (OwnAction Player L)
  | _, _, .ret _ => fun config => config.history who
  | _, _, .sample _ _ _ next => Sum.elim (fun config => config.history who) (ownHistory who next)
  | _, _, .commit _ _ _ _ next => Sum.elim (fun config => config.history who) (ownHistory who next)
  | _, _, .reveal _ _ _ _ _ _ next =>
      Sum.elim (fun config => config.history who) (ownHistory who next)

/-- A player cannot tell the states apart. -/
def Alike (who : Player) : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → ProtocolState program → Prop
  | _, _, .ret _ => Config.Alike who
  | _, _, .sample _ _ _ next => Sum.LiftRel (Config.Alike who) (Alike who next)
  | _, _, .commit _ _ _ _ next => Sum.LiftRel (Config.Alike who) (Alike who next)
  | _, _, .reveal _ _ _ _ _ _ next => Sum.LiftRel (Config.Alike who) (Alike who next)

variable {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)

theorem disqualified_shown (state : ProtocolState program) :
    PublicState.disqualified program (shown program state) = disqualified program state := by
  induction program with
  | ret => rfl
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases state with
      | inl => rfl
      | inr rest => exact ih rest

theorem shown_entry (config : Config Player L Γ) :
    shown program (entry program config) = PublicState.entry program config.shown := by
  cases program <;> rfl

theorem shown_entry_injective {first second : Config Player L Γ}
    (same : shown program (entry program first) = shown program (entry program second)) :
    first.shown = second.shown := by
  rw [shown_entry, shown_entry] at same
  exact PublicState.entry_injective program same

theorem ownHistory_entry (who : Player) (config : Config Player L Γ) :
    ownHistory who program (entry program config) = config.history who := by
  cases program <;> rfl

theorem alike_entry {who : Player} {first second : Config Player L Γ}
    (alike : first.Alike who second) :
    Alike who program (entry program first) (entry program second) := by
  cases program with
  | ret => exact alike
  | _ => exact .inl alike

variable {program}

/-- States with the same public part are at the same instruction. -/
private theorem parts_eq {α α' β β' : Type} {f : α → α'} {g : β → β'} {first second : α ⊕ β}
    (same : Sum.map f g first = Sum.map f g second) :
    Sum.LiftRel (fun left right => f left = f right) (fun left right => g left = g right)
      first second := by
  cases first <;> cases second
  · exact .inl (Sum.inl.inj same)
  · cases same
  · cases same
  · exact .inr (Sum.inr.inj same)

theorem remaining_shown {first second : ProtocolState program}
    (same : shown program first = shown program second) :
    remaining program first = remaining program second := by
  induction program with
  | ret => rfl
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases parts_eq same with
      | inl => rfl
      | inr parts => exact ih parts

theorem disqualifications_shown {first second : ProtocolState program}
    (same : shown program first = shown program second) :
    disqualifications program first = disqualifications program second := by
  induction program with
  | ret => exact congrArg Prod.snd same
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases parts_eq same with
      | inl parts => exact congrArg Prod.snd parts
      | inr parts => exact ih parts

theorem terminal_shown {first second : ProtocolState program}
    (same : shown program first = shown program second) (stopped : terminal program first) :
    terminal program second :=
  (remaining_zero_iff_terminal _ _).mp
    ((remaining_shown same).symm.trans ((remaining_zero_iff_terminal _ _).mpr stopped))

/-- The public part of the final configuration. -/
theorem readout_shown {first second : ProtocolState program}
    (same : shown program first = shown program second) :
    (readout program first).map Config.shown = (readout program second).map Config.shown := by
  induction program with
  | ret => exact congrArg some same
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases parts_eq same with
      | inl => rfl
      | inr parts => exact ih parts

theorem actor_shown (who : Player) {first second : ProtocolState program}
    (same : shown program first = shown program second) :
    ProtocolView.actor who program (observe who program first) =
      ProtocolView.actor who program (observe who program second) := by
  have owners {Γ : SourceCtx Player L} {first second : Config Player L Γ}
      (same : first.shown = second.shown) (owner : Player) :
      (if owner ∈ (first.view who).disqualified then none else some owner) =
        if owner ∈ (second.view who).disqualified then none else some owner :=
    congrArg (fun view : PublicView Γ => if owner ∈ view.2.disqualified then none else some owner)
      same
  induction program with
  | ret => rfl
  | sample _ _ _ _ ih =>
      cases parts_eq same with
      | inl => rfl
      | inr parts => exact ih parts
  | commit _ owner _ _ _ ih | reveal _ owner _ _ _ _ _ ih =>
      cases parts_eq same with
      | inl parts => exact owners parts owner
      | inr parts => exact ih parts

theorem parts_of_observe {who : Player} {first second : ProtocolState program}
    (same : observe who program first = observe who program second) :
    shown program first = shown program second ∧
      ownHistory who program first = ownHistory who program second := by
  have parts {Γ : SourceCtx Player L} {first second : Config Player L Γ}
      (same : first.view who = second.view who) :
      first.shown = second.shown ∧ first.history who = second.history who :=
    ⟨Config.shown_eq same, congrArg DecisionView.history same⟩
  induction program with
  | ret => exact parts same
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases first <;> cases second
      · exact (parts (Sum.inl.inj same)).imp_left (congrArg Sum.inl)
      · cases same
      · cases same
      · exact (ih (Sum.inr.inj same)).imp_left (congrArg Sum.inr)

theorem Alike.observe {who : Player} {first second : ProtocolState program}
    (alike : Alike who program first second) :
    observe who program first = observe who program second := by
  induction program with
  | ret => exact alike.1
  | sample _ _ _ _ ih | commit _ _ _ _ _ ih | reveal _ _ _ _ _ _ _ ih =>
      cases alike with
      | inl alike => exact congrArg Sum.inl alike.1
      | inr alike => exact congrArg Sum.inr (ih alike)

/-! ## Steps -/

/-- The public part contains the previous one. -/
theorem back {before before' after after' : ProtocolState program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (level : remaining program before = remaining program before')
    (running : ¬ terminal program before)
    (reached : after ∈ (step program before joint).support)
    (reached' : after' ∈ (step program before' joint').support)
    (same : shown program after = shown program after') :
    shown program before = shown program before' := by
  induction program with
  | ret => exact absurd trivial running
  | sample _ _ _ next ih =>
      cases before <;> cases before'
      · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        have views := shown_entry_injective next (Sum.inr.inj same)
        rw [shown_sample, shown_sample] at views
        exact congrArg Sum.inl (Prod.ext (cons_eq (congrArg Prod.fst views)).2
          (congrArg (fun view => view.2.back) views))
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne'
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne
      · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        exact congrArg Sum.inr (ih level running possible possible' (Sum.inr.inj same))
  | commit _ _ _ _ next ih =>
      cases before <;> cases before'
      · rw [(PMF.mem_support_pure_iff _ _).mp reached,
          (PMF.mem_support_pure_iff _ _).mp reached'] at same
        have views := shown_entry_injective next (Sum.inr.inj same)
        rw [shown_commit, shown_commit] at views
        have cells := congrArg Prod.fst views
        exact congrArg Sum.inl (Prod.ext cells (congrArg (fun view => view.2.back) views))
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne'
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne
      · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        exact congrArg Sum.inr (ih level running possible possible' (Sum.inr.inj same))
  | reveal _ _ _ _ _ _ next ih =>
      cases before <;> cases before'
      · rw [(PMF.mem_support_pure_iff _ _).mp reached,
          (PMF.mem_support_pure_iff _ _).mp reached'] at same
        have views := shown_entry_injective next (Sum.inr.inj same)
        rw [shown_reveal, shown_reveal] at views
        exact congrArg Sum.inl (Prod.ext (cons_eq (congrArg Prod.fst views)).2
          (congrArg (fun view => view.2.back) views))
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne'
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne
      · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        exact congrArg Sum.inr (ih level running possible possible' (Sum.inr.inj same))

/-- A player's history grows by its own action, and only by that. -/
theorem ownHistory_step (who : Player) {admission : CommitmentInterface program}
    {before after : ProtocolState program} {joint : Player → Option (OwnAction Player L)}
    (legal : ProtocolView.menu who program admission (observe who program before) (joint who))
    (reached : after ∈ (step program before joint).support) :
    ownHistory who program after = ownHistory who program before ++ (joint who).toList := by
  have quiet {Γ : SourceCtx Player L} {O : Finset VarId} {program : SourceProgram Player L Γ O}
      {admission : CommitmentInterface program} {view : ProtocolView who program}
      (legal : ProtocolView.menu who program admission view (joint who))
      (idle : ProtocolView.actor who program view ≠ some who) : (joint who).toList = [] := by
    rw [ProtocolView.eq_none_of_actor_ne who legal idle]
    rfl
  induction program with
  | ret => rw [(PMF.mem_support_pure_iff _ _).mp reached, quiet legal nofun, List.append_nil]
  | sample _ _ _ next ih =>
      cases before <;> obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      · rw [quiet legal nofun, List.append_nil]
        exact ownHistory_entry next who _
      · exact ih legal possible
  | commit name owner _ guard next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih legal possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          refine (ownHistory_entry next who _).trans ?_
          by_cases inactive : owner ∈ config.disqualified
          · rw [quiet legal ((ite_eq_left inactive).trans_ne nofun), List.append_nil]
            exact congrFun (ite_eq_left inactive) who
          · refine (congrFun (ite_eq_right inactive) who).trans ?_
            by_cases own : who = owner
            · subst own
              cases chosen : joint who with
              | none => exact absurd (ite_eq_right inactive) (chosen ▸ legal)
              | some action =>
                  rw [chosen] at legal
                  obtain ⟨-, choice, -, rfl⟩ := legal
                  rw [Function.update_self, OwnAction.binding_commit, ite_eq_right inactive]
                  rfl
            · rw [Function.update_of_ne own, quiet legal ((ite_eq_right inactive).trans_ne
                fun same => own (Option.some.inj same).symm), List.append_nil]
              rfl
  | reveal published owner name _ source _ next ih =>
      cases before with
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ih legal possible
      | inl config =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached]
          refine (ownHistory_entry next who _).trans ?_
          by_cases inactive : owner ∈ config.disqualified
          · rw [quiet legal ((ite_eq_left inactive).trans_ne nofun), List.append_nil]
            exact congrFun (ite_eq_left inactive) who
          · refine (congrFun (ite_eq_right inactive) who).trans ?_
            by_cases own : who = owner
            · subst own
              cases chosen : joint who with
              | none => exact absurd (ite_eq_right inactive) (chosen ▸ legal)
              | some action =>
                  rw [chosen] at legal
                  obtain ⟨-, disclose, rfl⟩ := legal
                  rw [Function.update_self, ite_eq_right inactive]
                  rfl
            · rw [Function.update_of_ne own, quiet legal ((ite_eq_right inactive).trans_ne
                fun same => own (Option.some.inj same).symm), List.append_nil]
              rfl

/-- What a player knows after a step follows from what it knew before, what it did and what
everyone sees. -/
theorem Alike.step {who : Player} {before before' after after' : ProtocolState program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (alike : Alike who program before before') (chosen : joint who = joint' who)
    (reached : after ∈ (step program before joint).support)
    (reached' : after' ∈ (ProtocolState.step program before' joint').support)
    (same : shown program after = shown program after') : Alike who program after after' := by
  induction program with
  | ret =>
      rwa [(PMF.mem_support_pure_iff _ _).mp reached, (PMF.mem_support_pure_iff _ _).mp reached']
  | sample _ _ _ next ih =>
      cases alike with
      | inr alike =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact .inr (ih alike possible possible' (Sum.inr.inj same))
      | inl alike =>
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          have views := shown_entry_injective next (Sum.inr.inj same)
          rw [shown_sample, shown_sample] at views
          rw [(cons_eq (congrArg Prod.fst views)).1]
          exact .inr (alike_entry next (alike.sample _))
  | commit name owner _ guard next ih =>
      cases alike with
      | inr alike =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact .inr (ih alike possible possible' (Sum.inr.inj same))
      | inl alike =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached,
            (PMF.mem_support_pure_iff _ _).mp reached'] at same ⊢
          have views := shown_entry_injective next (Sum.inr.inj same)
          exact .inr (alike_entry next (alike.commit guard (fun own => by rw [own, chosen])
            (congrArg Prod.snd views)))
  | reveal published owner name _ source _ next ih =>
      cases alike with
      | inr alike =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact .inr (ih alike possible possible' (Sum.inr.inj same))
      | inl alike =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached,
            (PMF.mem_support_pure_iff _ _).mp reached'] at same ⊢
          have views := shown_entry_injective next (Sum.inr.inj same)
          have failures := congrArg Prod.snd views
          rw [shown_reveal, shown_reveal] at views
          exact .inr (alike_entry next (alike.reveal source (fun own => by rw [own, chosen])
            ((IExpr.ResultTypes.valueEquiv _).symm.injective
              (cons_eq (congrArg Prod.fst views)).1) failures))

/-- The public part determines the result of a step. -/
theorem step_faithful {before after after' : ProtocolState program}
    {joint : Player → Option (OwnAction Player L)}
    (reached : after ∈ (step program before joint).support)
    (reached' : after' ∈ (step program before joint).support)
    (same : shown program after = shown program after') : after = after' := by
  induction program with
  | ret =>
      rw [(PMF.mem_support_pure_iff _ _).mp reached, (PMF.mem_support_pure_iff _ _).mp reached']
  | sample _ _ _ next ih =>
      cases before <;> obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
        obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
      · have views := shown_entry_injective next (Sum.inr.inj same)
        rw [shown_sample, shown_sample] at views
        rw [(cons_eq (congrArg Prod.fst views)).1]
      · exact congrArg Sum.inr (ih possible possible' (Sum.inr.inj same))
  | commit _ _ _ _ next ih | reveal _ _ _ _ _ _ next ih =>
      cases before with
      | inl =>
          rw [(PMF.mem_support_pure_iff _ _).mp reached, (PMF.mem_support_pure_iff _ _).mp reached']
      | inr =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact congrArg Sum.inr (ih possible possible' (Sum.inr.inj same))

/-- The law of the public part after a step depends on the public part and on what the actor
knows. -/
theorem shown_step {before before' : ProtocolState program}
    {joint : Player → Option (OwnAction Player L)}
    (same : shown program before = shown program before')
    (alike : ∀ who, ProtocolView.actor who program (observe who program before) = some who →
      Alike who program before before') :
    (step program before joint).map (shown program) =
      (step program before' joint).map (shown program) := by
  have later {α α' β β' : Type} {f : α' ⊕ α → β' ⊕ β} {g : α → β} {law law' : PMF α}
      (moves : ∀ value, f (.inr value) = .inr (g value)) (same : law.map g = law'.map g) :
      (law.map Sum.inr).map f = (law'.map Sum.inr).map f := by
    have both := congrArg (PMF.map (Sum.inr : β → β' ⊕ β)) same
    rw [PMF.map_comp, PMF.map_comp] at both ⊢
    rwa [show f ∘ Sum.inr = Sum.inr ∘ g from funext moves]
  have single {α β : Type} {f : α → β} {first second : α} (same : f first = f second) :
      (PMF.pure first).map f = (PMF.pure second).map f := by
    rw [PMF.pure_map, PMF.pure_map, same]
  induction program with
  | ret => exact single same
  | sample name _ law next ih =>
      cases parts_eq same with
      | inr parts =>
          exact later (g := shown next) (fun _ => rfl) (ih parts fun who acts => by
            cases alike who acts with | inr alike => exact alike)
      | @inl config config' parts =>
          let move (view : PublicView _) : PMF (PublicState (.sample name ‹_› law next)) :=
            (L.evalDist law view.1).map fun value =>
              .inr (PublicState.entry next (Env.cons value view.1, view.2.record none))
          have moves (config : Config Player L _) :
              ((L.evalDist law (sourcePublicEnv config.state)).map fun value =>
                Sum.inr (entry next (sampleSuccessor name config value))).map
                  (shown (.sample name ‹_› law next)) = move config.shown := by
            rw [PMF.map_comp]
            exact congrArg (PMF.map · _) (funext fun value =>
              congrArg Sum.inr (shown_entry next _))
          exact (moves config).trans ((congrArg move parts).trans (moves config').symm)
  | commit name owner _ guard next ih =>
      cases parts_eq same with
      | inr parts =>
          exact later (g := shown next) (fun _ => rfl) (ih parts fun who acts => by
            cases alike who acts with | inr alike => exact alike)
      | inl parts =>
          refine single (congrArg Sum.inr (?_ : shown next _ = shown next _))
          rw [shown_entry, shown_entry, shown_commit, shown_commit, parts]
  | reveal published owner name _ source _ next ih =>
      cases parts_eq same with
      | inr parts =>
          exact later (g := shown next) (fun _ => rfl) (ih parts fun who acts => by
            cases alike who acts with | inr alike => exact alike)
      | inl parts =>
          refine single (congrArg Sum.inr (?_ : shown next _ = shown next _))
          rw [shown_entry, shown_entry, shown_reveal, shown_reveal, parts, outcome_eq source parts]
          intro active
          cases alike owner (ite_eq_right active) with | inl alike => exact alike

/-- Nobody learns more from a failure than that it happened. -/
theorem shown_failure {before before' after after' : ProtocolState program}
    {joint joint' : Player → Option (OwnAction Player L)} {who : Player}
    {action action' : OwnAction Player L}
    (same : shown program before = shown program before')
    (acts : ProtocolView.actor who program (observe who program before) = some who)
    (chosen : joint who = some action) (fails : action.sent = none)
    (chosen' : joint' who = some action') (fails' : action'.sent = none)
    (reached : after ∈ (step program before joint).support)
    (reached' : after' ∈ (step program before' joint').support) :
    shown program after = shown program after' := by
  induction program with
  | ret => cases acts
  | sample _ _ _ next ih =>
      cases parts_eq same with
      | inl => cases acts
      | inr parts =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact congrArg Sum.inr (ih parts acts possible possible')
  | commit name owner _ guard next ih =>
      cases parts_eq same with
      | inr parts =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact congrArg Sum.inr (ih parts acts possible possible')
      | inl parts =>
          obtain rfl : owner = who := by
            change (if _ then none else some owner) = some who at acts
            split_ifs at acts
            exact Option.some.inj acts
          rw [(PMF.mem_support_pure_iff _ _).mp reached,
            (PMF.mem_support_pure_iff _ _).mp reached']
          refine congrArg Sum.inr (?_ : shown next _ = shown next _)
          rw [shown_entry, shown_entry, shown_commit, shown_commit, parts, chosen, chosen',
            OwnAction.binding_of_sent fails, OwnAction.binding_of_sent fails']
  | reveal published owner name _ source _ next ih =>
      cases parts_eq same with
      | inr parts =>
          obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨_, possible', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
          exact congrArg Sum.inr (ih parts acts possible possible')
      | inl parts =>
          obtain rfl : owner = who := by
            change (if _ then none else some owner) = some who at acts
            split_ifs at acts
            exact Option.some.inj acts
          rw [(PMF.mem_support_pure_iff _ _).mp reached,
            (PMF.mem_support_pure_iff _ _).mp reached']
          refine congrArg Sum.inr (?_ : shown next _ = shown next _)
          rw [shown_entry, shown_entry, shown_reveal, shown_reveal, parts, chosen, chosen',
            OwnAction.disclosure_of_sent fails, OwnAction.disclosure_of_sent fails']
          simp only [outcome, revealSuccessor_result_of_withholding]

end ProtocolState

/-- At each turn there is one way to fail. -/
theorem ProtocolView.sent_injOn (who : Player) {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} (admission : CommitmentInterface program)
    (view : ProtocolView who program) :
    Set.InjOn OwnAction.sent (available who program admission view) := by
  induction program with
  | ret => exact fun _ impossible => impossible.elim
  | sample _ _ _ _ ih =>
      cases view with
      | inl => exact fun _ impossible => impossible.elim
      | inr later => exact ih admission later
  | commit _ _ _ _ _ ih =>
      cases view with
      | inr later => exact ih (fun site => admission (some site)) later
      | inl =>
          rintro _ ⟨choice, -, rfl⟩ _ ⟨choice', -, rfl⟩ same
          cases choice <;> cases choice'
          · rfl
          · cases same
          · cases same
          · exact Option.some.inj same
  | reveal _ _ _ _ _ _ _ ih =>
      cases view with
      | inr later => exact ih admission later
      | inl =>
          rintro _ ⟨disclose, rfl⟩ _ ⟨disclose', rfl⟩ same
          cases disclose <;> cases disclose'
          · rfl
          · cases same
          · cases same
          · exact Option.some.inj same

end Vegas.SourceProgram
