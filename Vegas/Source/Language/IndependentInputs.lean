module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Language.PublicObservation
public import Vegas.Source.Language.Setup

@[expose] public section

/-! # Independent private inputs

The private inputs of the players are independent, given the public ones, if two initial states with
the same public part are as likely as the two in which a player has exchanged its private variables
(`Vegas.SourceProgram.Setup.IndependentInputs`). This holds if the initial state is known.

If a player fails, the others may never learn what it knew. Its inputs are irrelevant from then on
if no payoff depends on them (`Vegas.SourceProgram.Setup.FailedInputsIrrelevant`). This holds if
the payoff of every player depends only on what is public and on its own inputs
(`Vegas.SourceProgram.Setup.failedInputsIrrelevant_of_own`).
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} {Γ : SourceCtx Player L}

/-- The private variables of `who` in one state, and all other variables in another. -/
def State.join (who : Player) (own rest : State L Γ) : State L Γ := fun _ kind member =>
  match kind with
  | .publicData _ => rest.get member
  | .publication _ => rest.get member
  | .commitment owner _ => if owner = who then own.get member else rest.get member
  | .privateInput owner _ => if owner = who then own.get member else rest.get member

theorem State.join_self (who : Player) (state : State L Γ) :
    State.join who state state = state := by
  funext _ kind member
  cases kind <;> first | rfl | exact ite_self _

/-- To exchange the private variables of a player twice changes nothing. -/
theorem State.join_join (who : Player) (own rest : State L Γ) :
    State.join who (State.join who own rest) (State.join who rest own) = own := by
  funext _ kind member
  cases kind with
  | publicData | publication => rfl
  | commitment owner | privateInput owner =>
      by_cases mine : owner = who <;> simp [State.join, Env.get, mine]

theorem State.observe_join_of_ne {who other : Player} (different : other ≠ who)
    (own rest : State L Γ) :
    sourceObserve other (State.join who own rest) = sourceObserve other rest :=
  sourceObserve_congr other _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => ite_eq_right different)
    fun _ => ite_eq_right different

variable [IExpr.ResultTypes L]

theorem State.publicEnv_join (who : Player) (own rest : State L Γ) :
    sourcePublicEnv (State.join who own rest) = sourcePublicEnv rest :=
  sourcePublicEnv_congr _ _ (fun _ => rfl) fun _ => rfl

omit [DecidableEq Player] in
/-- The public part of a state contains its public variables. -/
theorem State.get_eq_of_publicEnv : {Γ : SourceCtx Player L} → {first second : State L Γ} →
    sourcePublicEnv first = sourcePublicEnv second →
      (∀ {x payload} (var : HasVar Γ x (.publicData payload)), first.get var = second.get var) ∧
        ∀ {x payload} (var : HasVar Γ x (.publication payload)), first.get var = second.get var
  | [], _, _, _ => ⟨nofun, nofun⟩
  | (_, kind) :: tail, first, second, same => by
      have rest : sourcePublicEnv (fun _ _ member => first.get (.there member) : State L tail) =
          sourcePublicEnv (fun _ _ member => second.get (.there member) : State L tail) := by
        cases kind with
        | commitment | privateInput => exact same
        | publicData | publication =>
            exact funext fun _ => funext fun _ => funext fun member =>
              congrArg (fun env : Env L.Val (_ :: _) => env.get (.there member)) same
      obtain ⟨data, published⟩ := State.get_eq_of_publicEnv rest
      constructor
      · intro _ _ var
        cases var with
        | here => exact congrArg (fun env : Env L.Val (_ :: _) => env.get .here) same
        | there var => exact data var
      · intro _ _ var
        cases var with
        | here =>
            exact (IExpr.ResultTypes.valueEquiv _).symm.injective
              (congrArg (fun env : Env L.Val (_ :: _) => env.get .here) same)
        | there var => exact published var

theorem State.observe_join {who : Player} {own rest : State L Γ}
    (same : sourcePublicEnv own = sourcePublicEnv rest) :
    sourceObserve who (State.join who own rest) = sourceObserve who own :=
  sourceObserve_congr who _ _ (fun var => ((State.get_eq_of_publicEnv same).1 var).symm)
    (fun var => ((State.get_eq_of_publicEnv same).2 var).symm) (fun _ => ite_eq_left rfl)
      fun _ => ite_eq_left rfl

/-- What everyone sees and what each player sees determine the state. -/
theorem State.eq_of_observe {first second : State L Γ}
    (same : sourcePublicEnv first = sourcePublicEnv second)
    (observed : ∀ who, sourceObserve who first = sourceObserve who second) : first = second := by
  funext name kind member
  have seen (who : Player) :=
    congrArg (fun observation => observation.vars name kind member) (observed who)
  cases kind with
  | publicData => exact (State.get_eq_of_publicEnv same).1 member
  | publication => exact (State.get_eq_of_publicEnv same).2 member
  | commitment owner | privateInput owner =>
      have here := seen owner
      simp only [sourceObserve_commitment, sourceObserve_privateInput, ite_true] at here
      exact Option.some.inj here

namespace Setup

variable (setup : Setup (Player := Player) (L := L))

/-- **The private inputs are independent**, given the public ones: two states are as likely as the
two in which a player has exchanged its private variables. -/
def IndependentInputs : Prop :=
  ∀ (who : Player) (first second : State L setup.context),
    sourcePublicEnv first = sourcePublicEnv second →
      setup.initialDistribution first * setup.initialDistribution second =
        setup.initialDistribution (State.join who first second) *
          setup.initialDistribution (State.join who second first)

/-- **The inputs of a player that has failed are irrelevant**: the payoff of the others does not
depend on them. -/
def FailedInputsIrrelevant {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) : Prop :=
  ∀ first ∈ setup.initialDistribution.support, ∀ second ∈ setup.initialDistribution.support,
    ∀ (outcome : PublicOutcome setup.program), ∀ who ∉ outcome.disqualified,
      (∀ other ∉ outcome.disqualified, sourceObserve other first = sourceObserve other second) →
        utility (parameter first, outcome) who = utility (parameter second, outcome) who

variable {setup}

/-- A known initial state leaves nothing to learn. -/
theorem independentInputs_of_eq_pure {initial : State L setup.context}
    (certain : setup.initialDistribution = PMF.pure initial) : setup.IndependentInputs := by
  classical
  have both {first second : State L setup.context} (who : Player)
      (possible : setup.initialDistribution first * setup.initialDistribution second ≠ 0) :
      State.join who first second = first ∧ State.join who second first = second := by
    rw [certain] at possible
    have here := (PMF.mem_support_pure_iff _ _).mp
      ((PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul possible))
    have there := (PMF.mem_support_pure_iff _ _).mp
      ((PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul possible))
    subst here there
    exact ⟨State.join_self _ _, State.join_self _ _⟩
  intro who first second _
  by_cases before : setup.initialDistribution first * setup.initialDistribution second = 0
  · by_contra different
    have after := both who fun zero => different (before.trans zero.symm)
    rw [State.join_join, State.join_join] at after
    rw [← after.1, ← after.2] at different
    exact different rfl
  · rw [(both who before).1, (both who before).2]

/-- If the payoff of a player depends only on what is public and on its own inputs, then the inputs
of a player that has failed are irrelevant. -/
theorem failedInputsIrrelevant_of_own {Parameter : Type}
    {parameter : State L setup.context → Parameter}
    {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
    (own : ∀ who, ∀ first ∈ setup.initialDistribution.support,
      ∀ second ∈ setup.initialDistribution.support,
        sourceObserve who first = sourceObserve who second → ∀ outcome,
          utility (parameter first, outcome) who = utility (parameter second, outcome) who) :
    setup.FailedInputsIrrelevant parameter utility :=
  fun first here second there outcome who inside alike =>
    own who first here second there (alike who inside) outcome

theorem failedInputsIrrelevant_of_eq_pure {initial : State L setup.context}
    (certain : setup.initialDistribution = PMF.pure initial) {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) :
    setup.FailedInputsIrrelevant parameter utility := by
  intro first here second there _ _ _ _
  rw [certain, PMF.mem_support_pure_iff] at here there
  rw [here, there]

end Setup

end Vegas.SourceProgram
