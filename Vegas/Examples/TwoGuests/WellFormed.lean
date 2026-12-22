module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.TwoGuests.Step

@[expose] public section

/-! # The host can always open a door with four doors, but not with three -/

noncomputable section

namespace Vegas.Examples.TwoGuests

open SourceProgram Player

/-- A player predicts whether a door will pass by comparing it with the door it must avoid. -/
theorem differs_predicts {Γ : SourceCtx Player simpleExpr} {n : Nat} {who : Player}
    {name other : VarId} {fresh : name ∉ [other]} {read : SourceGuardRead Γ who (door n)}
    (observation : SourceObservation simpleExpr who Γ) {avoided : Door n}
    (known : read.predicted observation = .success avoided) (chosen : Door n) :
    (differs n who name other fresh read).predicts observation chosen = true ↔
      chosen ≠ avoided := by
  let env : Env simpleExpr.Val [(name, door n), (other, door n)] :=
    Env.cons chosen (Env.cons avoided (Env.empty _))
  have evaluated : (differs n who name other fresh read).predicts observation chosen =
      simpleExpr.toBool (simpleExpr.eval (differs n who name other fresh read).code env) :=
    GuardCode.accepts_eval (differs n who name other fresh read).toGuardCode env _
      fun cell _ => match cell with | .here => known
  rw [evaluated]
  change (!decide (chosen = avoided)) = true ↔ _
  simp

/-- The host can tell in advance whether its open door will pass every clause, although the
clause about the car is checked only when the car is revealed. -/
theorem goatGuard_predicts {Γ : SourceCtx Player simpleExpr} {n : Nat}
    {annPick : HasVar Γ 3 (.publication (door n))} {bobPick : HasVar Γ 4 (.publication (door n))}
    {car : HasVar Γ 0 (.commitment host (door n))}
    (observation : SourceObservation simpleExpr host Γ)
    {first second hidden : Door n} (annPublished : observation.cells.get annPick = .success first)
    (bobPublished : observation.cells.get bobPick = .success second)
    (bound : observation.cells.get car = some (.success hidden)) (opened : Door n) :
    (goatGuard n annPick bobPick car).predicts observation opened = true ↔
      opened ≠ first ∧ opened ≠ second ∧ opened ≠ hidden := by
  simp only [SourceGuard.predicts, goatGuard, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true]
  exact and_congr (differs_predicts (read := .publication annPick) observation annPublished opened)
    (and_congr (differs_predicts (read := .publication bobPick) observation bobPublished opened)
      (differs_predicts (read := .commitment car) observation
        (congrArg (fun result => Option.getD result PublicationResult.failure) bound) opened))

theorem finalGuard_predicts {Γ : SourceCtx Player simpleExpr} {n : Nat} {who : Player}
    {name : VarId} {fresh : name ∉ [(6 : VarId)]}
    {goat : HasVar Γ 6 (.publication (door n))} (state : State simpleExpr Γ)
    {opened : Door n} (published : state.get goat = .success opened) (final : Door n) :
    (finalGuard n who name fresh goat).predicts (sourceObserve who state) final = true ↔
      final ≠ opened := by
  rw [finalGuard, SourceGuard.predicts_single]
  exact differs_predicts (read := .publication goat) (sourceObserve who state) published final

theorem fourth_door : ∀ first second hidden : Door 3,
    ∃ other : Door 3, other ≠ first ∧ other ≠ second ∧ other ≠ hidden := by
  have table : ∀ first second hidden : Fin 4,
      ∃ other : Fin 4, other ≠ first ∧ other ≠ second ∧ other ≠ hidden := by decide
  let code (value : Door 3) : Fin 4 := ⟨value.1.toNat, by
    have := value.2
    simp only [Set.mem_Icc] at this
    push_cast at this
    omega⟩
  let decode (value : Fin 4) : Door 3 := ⟨(value.val : Int), by
    constructor
    · simp
    · push_cast
      omega⟩
  intro first second hidden
  obtain ⟨other, h1, h2, h3⟩ := table (code first) (code second) (code hidden)
  have fresh (value : Door 3) (different : other ≠ code value) : decode other ≠ value := by
    rintro rfl
    exact different (Fin.ext (by simp [code, decode]))
  exact ⟨decode other, fresh _ h1, fresh _ h2, fresh _ h3⟩

/-- Whatever led to the open door, each guest can still choose a different final door. -/
theorem guests_can_choose {Γ : SourceCtx Player simpleExpr} {Open : Finset VarId}
    {goat : HasVar Γ 6 (.publication (door 3))} {opened final : Door 3}
    {fresh7 : 7 ∉ Γ.map Prod.fst} {new7 : 7 ∉ [(6 : VarId)]} {new8 : 8 ∉ [(6 : VarId)]}
    {fresh8 : 8 ∉ (((7 : VarId), CellTy.commitment ann (door 3)) :: Γ).map Prod.fst}
    {next : SourceProgram Player simpleExpr ((8, .commitment bob (door 3)) ::
      (7, .commitment ann (door 3)) :: Γ) (insert 8 (insert 7 Open))}
    (config : Config Player simpleExpr Γ) (shown : config.state.get goat = .success opened)
    (different : final ≠ opened) (rest : ∀ config, GuardsSatisfiableFrom next config) :
    GuardsSatisfiableFrom (.commit 7 ann fresh7 (finalGuard 3 ann 7 new7 goat)
      (.commit 8 bob fresh8 (finalGuard 3 bob 8 new8 (.there goat)) next)) config :=
  ⟨⟨final, (finalGuard_predicts config.state shown final).2 different⟩, fun value _ =>
    ⟨⟨final, (finalGuard_predicts (goat := .there goat)
      (commitSuccessor 7 (finalGuard 3 ann 7 new7 goat) config (some (.success value))).state
      shown final).2 different⟩, fun _ _ => rest _⟩⟩

theorem wellFormed : (setup 3).WellFormed where
  initialValues := by intro initial _ name actor payload cell; cases cell
  guardsSatisfiable := by
    intro initial supported
    obtain rfl : initial = Env.empty (CellVal simpleExpr) :=
      (PMF.mem_support_pure_iff _ _).1 supported
    refine ⟨⟨defaultValue (door 3), rfl⟩, fun car _ => ⟨⟨defaultValue (door 3), rfl⟩,
      fun annPick _ => ⟨⟨defaultValue (door 3), rfl⟩, fun bobPick _ => ?_⟩⟩⟩
    obtain ⟨other, legal⟩ := fourth_door annPick bobPick car
    refine ⟨⟨other, (goatGuard_predicts _ rfl rfl rfl other).2 legal⟩, fun goat allowed => ?_⟩
    obtain ⟨final, different, _⟩ := fourth_door goat goat goat
    obtain ⟨notAnn, notBob, _⟩ := (goatGuard_predicts _ rfl rfl rfl goat).1 allowed
    have shown := (openDoor_published car annPick bobPick goat ⟨notAnn, notBob⟩).2
    exact guests_can_choose _ shown different fun _ => trivial

/-- With three doors, two different picks and the car can cover all of them. -/
theorem three_doors_not_wellFormed : ¬ (setup 2).WellFormed := by
  intro formed
  let zero : Door 2 := ⟨0, by simp⟩
  let one : Door 2 := ⟨1, by simp⟩
  let two : Door 2 := ⟨2, by simp⟩
  have start := formed.guardsSatisfiable (Env.empty (CellVal simpleExpr))
    ((PMF.mem_support_pure_iff _ _).2 rfl)
  obtain ⟨⟨other, legal⟩, _⟩ := ((start.2 zero rfl).2 one rfl).2 two rfl
  obtain ⟨h1, h2, h0⟩ := (goatGuard_predicts _ rfl rfl rfl other).1 legal
  have bounds := other.2
  simp only [Set.mem_Icc] at bounds
  have v0 : other.1 ≠ 0 := fun same => h0 (Subtype.ext same)
  have v1 : other.1 ≠ 1 := fun same => h1 (Subtype.ext same)
  have v2 : other.1 ≠ 2 := fun same => h2 (Subtype.ext same)
  push_cast at bounds
  omega

end Vegas.Examples.TwoGuests
