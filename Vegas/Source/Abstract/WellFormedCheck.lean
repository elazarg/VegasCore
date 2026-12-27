module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.Play

@[expose] public section

/-! # Deciding whether a setup is well formed

Well-formedness (`Vegas.SourceProgram.Setup.WellFormed`) asks for one thing at each commitment: in
every state in which the abstract game reaches it, the guard is predicted to accept some value. It
mentions no strategy and nothing of the ledger. So it can be checked by going through the plays of
the abstract game, if there are finitely many.

`Vegas.SourceProgram.checkWellFormed` does this. It takes a list of the values of each type and a
list of the initial states. `Vegas.SourceProgram.Setup.checkWellFormed_iff` says that it returns
`true` exactly for the well-formed setups, if the lists are complete. So it decides well-formedness
for every program that commits only to finite types, which is what the equilibrium theorems assume
too (`Vegas.SourceProgram.FiniteBindingTypes`). The list of values may be too long for the check to
be run, as for machine words; the theorem does not depend on that.

With an incomplete list of values the check could miss the choice that leaves no value for a later
guard, and succeed wrongly. This cannot happen if every list is either empty or complete, as for
`Vegas.valueList`: then every setup that passes the check is well formed, whatever its types
(`Vegas.SourceProgram.Setup.wellFormed_of_check`).

It is not enough to check that each guard can be satisfied by itself. An earlier choice may leave no
value for a later one, as in `Vegas.Examples.TwoGuests.three_doors_not_wellFormed`.
-/

namespace Vegas

namespace RationalDistribution

variable {α : Type}

/-- The values to which the table gives positive probability. -/
def supportList (law : RationalDistribution α) : List α :=
  (law.entries.filter fun entry => entry.2 ≠ 0).map Prod.fst

theorem mem_supportList_iff (law : RationalDistribution α) (value : α) :
    value ∈ law.supportList ↔ value ∈ law.denote.support := by
  have positive (entry : α × ℚ≥0) : entryMass entry ≠ 0 ↔ entry.2 ≠ 0 := by simp [entryMass]
  simp only [supportList, denote, indexDistribution, PMF.support_map, Set.mem_image,
    PMF.mem_support_iff, PMF.ofFintype_apply, positive, entryValue, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨entry, ⟨listed, massive⟩, rfl⟩
    obtain ⟨index, rfl⟩ := List.mem_iff_get.mp listed
    exact ⟨index, massive, rfl⟩
  · rintro ⟨index, massive, rfl⟩
    exact ⟨_, ⟨List.get_mem _ _, massive⟩, rfl⟩

end RationalDistribution

namespace SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr}

/-- The state without its newest cell. -/
def olderCells {name : VarId} {cell : CellTy Player L} {Γ : SourceCtx Player L}
    (state : State L ((name, cell) :: Γ)) : State L Γ :=
  fun _ _ member => state.get (.there member)

/-- Every commitment in a state holds a value. -/
def commitmentsHoldValues : {Γ : SourceCtx Player L} → State L Γ → Bool
  | [], _ => true
  | (_, .commitment _ _) :: _, state =>
      (state.get .here).isSuccess && commitmentsHoldValues (olderCells state)
  | (_, .publicData _) :: _, state | (_, .privateInput _ _) :: _, state
  | (_, .publication _) :: _, state => commitmentsHoldValues (olderCells state)

omit [DecidableEq Player] in
theorem commitmentsHoldValues_iff : {Γ : SourceCtx Player L} → (state : State L Γ) →
    (commitmentsHoldValues state = true ↔
      ∀ {x : VarId} {owner : Player} {payload : L.Ty}
        (cell : HasVar Γ x (.commitment owner payload)), ∃ value, state.get cell = .success value)
  | [], _ => ⟨fun _ _ _ _ cell => (nomatch cell), fun _ => rfl⟩
  | (_, .commitment _ _) :: _, state => by
      have older := commitmentsHoldValues_iff (olderCells state)
      rw [commitmentsHoldValues, Bool.and_eq_true]
      constructor
      · rintro ⟨first, rest⟩ _ _ _ (_ | cell)
        · cases held : state.get .here with
          | failure => rw [held] at first; cases first
          | success value => exact ⟨value, rfl⟩
        · exact older.1 rest cell
      · intro all
        obtain ⟨value, held⟩ := all .here
        exact ⟨by rw [held]; rfl, older.2 fun cell => all (.there cell)⟩
  | (_, .publicData _) :: _, state | (_, .privateInput _ _) :: _, state
  | (_, .publication _) :: _, state =>
      (commitmentsHoldValues_iff (olderCells state)).trans
        ⟨fun rest _ _ _ cell => match cell with | .there cell => rest cell,
          fun all _ _ _ cell => all (.there cell)⟩

variable [IExpr.ResultTypes L]

/-- The lists contain every value of every type that the program commits to. -/
def ListsBindings (values : (τ : L.Ty) → List (L.Val τ)) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → SourceProgram Player L Γ O → Prop
  | _, _, .ret _ => True
  | _, _, .sample _ _ _ next => ListsBindings values next
  | _, _, .commit (payload := payload) _ _ _ _ next =>
      (∀ value, value ∈ values payload) ∧ ListsBindings values next
  | _, _, .reveal _ _ _ _ _ _ next => ListsBindings values next

/-- If the program commits only to finite types, then it is enough to list the values of the finite
types, as `Vegas.valueList` does. -/
theorem FiniteBindingTypes.listsBindings {values : (τ : L.Ty) → List (L.Val τ)}
    (complete : ∀ τ, Finite (L.Val τ) → ∀ value, value ∈ values τ) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → {program : SourceProgram Player L Γ O} → program.FiniteBindingTypes →
    ListsBindings values program
  | _, _, .ret _, _ => trivial
  | _, _, .sample _ _ _ next, finite => listsBindings complete (program := next) finite
  | _, _, .commit (payload := payload) _ _ _ _ next, finite =>
      ⟨complete payload finite.1, listsBindings complete (program := next) finite.2⟩
  | _, _, .reveal _ _ _ _ _ _ next, finite => listsBindings complete (program := next) finite

/-- Goes through the plays of the abstract game from a state, and looks for a value that passes at
each commitment. A reveal copies the committed value, since no reveal fails in the abstract game. -/
def checkGuardsFrom (values : (τ : L.Ty) → List (L.Val τ)) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → SourceProgram Player L Γ O → State L Γ → Bool
  | _, _, .ret _, _ => true
  | _, _, .sample _ _ law next, state =>
      (L.evalRationalDistribution law (sourcePublicEnv state)).supportList.all fun value =>
        checkGuardsFrom values next (Env.cons value state)
  | _, _, .commit (payload := payload) _ owner _ guard next, state =>
      let accepted := (values payload).filter (guard.predicts (sourceObserve owner state))
      !accepted.isEmpty && accepted.all fun value =>
        checkGuardsFrom values next (Env.cons (.success value) state)
  | _, _, .reveal (payload := payload) _ _ _ _ source _ next, state =>
      let committed : PublicationResult (L.Val payload) := state.get source
      checkGuardsFrom values next (Env.cons committed state)

theorem checkGuardsFrom_iff {values : (τ : L.Ty) → List (L.Val τ)} : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) → ListsBindings values program →
    (config : Config Player L Γ) → config.Regular O →
    (checkGuardsFrom values program config.state = true ↔ GuardsSatisfiableFrom program config)
  | _, _, .ret _, _, _, _ => iff_of_true rfl trivial
  | _, _, .sample name fresh law next, listed, config, regular => by
      have later (value) := checkGuardsFrom_iff next listed (sampleSuccessor name config value)
        (regular.sample fresh value)
      simp only [checkGuardsFrom, GuardsSatisfiableFrom, List.all_eq_true,
        RationalDistribution.mem_supportList_iff]
      exact forall₂_congr fun value _ => later value
  | _, _, .commit name owner fresh guard next, listed, config, regular => by
      have later (value) (accepted) := checkGuardsFrom_iff next listed.2
        (commitSuccessor name guard config (some (.success value)))
        (regular.commit fresh guard value accepted)
      have bound (value) : (commitSuccessor name guard config (some (.success value))).state =
          Env.cons (PublicationResult.success value) config.state := by
        simp [commitSuccessor, regular.not_disqualified owner]
      simp only [bound] at later
      simp only [checkGuardsFrom, GuardsSatisfiableFrom, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true, List.mem_filter, listed.1,
        true_and]
      exact and_congr_right fun _ => forall₂_congr later
  | _, _, .reveal published _ _ fresh source _ next, listed, config, regular => by
      have later := checkGuardsFrom_iff next listed (revealSuccessor published source config true)
        (regular.reveal fresh source).1
      rw [regular.reveal_state source] at later
      exact later

/-- If every list is empty or complete, then a successful check shows that the lists contain every
value that can be committed: the check found a value at each commitment. -/
theorem listsBindings_of_checkGuardsFrom {values : (τ : L.Ty) → List (L.Val τ)}
    (complete : ∀ τ, values τ = [] ∨ ∀ value, value ∈ values τ) : {Γ : SourceCtx Player L} →
    {O : Finset VarId} → (program : SourceProgram Player L Γ O) → (state : State L Γ) →
    checkGuardsFrom values program state = true → ListsBindings values program
  | _, _, .ret _, _, _ => trivial
  | _, _, .sample _ _ law next, state, checked => by
      obtain ⟨value, possible⟩ :=
        (L.evalRationalDistribution law (sourcePublicEnv state)).denote.support_nonempty
      exact listsBindings_of_checkGuardsFrom complete next _ (List.all_eq_true.1 checked value
        ((RationalDistribution.mem_supportList_iff _ _).2 possible))
  | _, _, .commit (payload := payload) _ _ _ _ next, _, checked => by
      simp only [checkGuardsFrom, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff_exists_mem, List.all_eq_true] at checked
      obtain ⟨⟨value, accepted⟩, later⟩ := checked
      exact ⟨(complete payload).resolve_left
          (List.ne_nil_of_mem (List.mem_of_mem_filter accepted)),
        listsBindings_of_checkGuardsFrom complete next _ (later value accepted)⟩
  | _, _, .reveal _ _ _ _ _ _ next, _, checked =>
      listsBindings_of_checkGuardsFrom complete next _ checked

/-- **Decides whether a program is well formed** from the listed initial states, with the listed
values. -/
def checkWellFormed {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (values : (τ : L.Ty) → List (L.Val τ))
    (initials : List (State L Γ)) : Bool :=
  initials.all fun initial =>
    commitmentsHoldValues initial && checkGuardsFrom values program initial

/-- **The check is right.** If the lists contain all values that can be committed and exactly the
possible initial states, then the check succeeds if and only if the setup is well formed. -/
theorem Setup.checkWellFormed_iff (setup : Setup (Player := Player) (L := L))
    {values : (τ : L.Ty) → List (L.Val τ)} (listed : setup.program.ListsBindings values)
    {initials : List (State L setup.context)}
    (possible : ∀ initial, initial ∈ initials ↔ initial ∈ setup.initialDistribution.support) :
    setup.program.checkWellFormed values initials = true ↔ setup.WellFormed := by
  simp only [checkWellFormed, List.all_eq_true, Bool.and_eq_true, possible]
  constructor
  · intro all
    refine ⟨fun initial supported _ _ _ cell =>
      (commitmentsHoldValues_iff initial).1 (all initial supported).1 cell, fun initial supported =>
        (checkGuardsFrom_iff _ listed _ (setup.initialConfig_regular ?_)).1
          (all initial supported).2⟩
    exact fun cell => (commitmentsHoldValues_iff initial).1 (all initial supported).1 cell
  · intro formed initial supported
    exact ⟨(commitmentsHoldValues_iff initial).2 (formed.initialValues initial supported),
      (checkGuardsFrom_iff _ listed _
        (setup.initialConfig_regular (formed.initialValues initial supported))).2
          (formed.guardsSatisfiable initial supported)⟩

/-- **A successful check can be trusted.** If every list of values is empty or complete, as for
`Vegas.valueList`, then a setup that passes the check is well formed. Nothing has to be shown about
the types that the program commits to. -/
theorem Setup.wellFormed_of_check (setup : Setup (Player := Player) (L := L))
    {values : (τ : L.Ty) → List (L.Val τ)}
    (complete : ∀ τ, values τ = [] ∨ ∀ value, value ∈ values τ)
    {initials : List (State L setup.context)}
    (possible : ∀ initial, initial ∈ initials ↔ initial ∈ setup.initialDistribution.support)
    (checked : setup.program.checkWellFormed values initials = true) : setup.WellFormed := by
  obtain ⟨initial, supported⟩ := setup.initialDistribution.support_nonempty
  have first := List.all_eq_true.1 checked initial ((possible initial).2 supported)
  exact (setup.checkWellFormed_iff (listsBindings_of_checkGuardsFrom complete _ initial
    (Bool.and_eq_true_iff.1 first).2) possible).1 checked

end SourceProgram

end Vegas
