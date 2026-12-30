module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT License (see LICENSE). -/

public import Vegas.Source.Protocol.StateKernel
public import GameTheoryExtensions.Math.Probability.ObservedPath
public import Vegas.Source.Language.InitialState

@[expose] public section

/-! # Typed variables and disqualifications at source prefixes -/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The typed environment at the current instruction and the full record of disqualifications. -/
abbrev PrefixState (Player : Type) (L : IExpr) :=
  Σ Γ : SourceCtx Player L, State L Γ × Disqualifications Player

/-- Read the source variables and disqualifications at an arbitrary source program point. -/
def ProtocolState.prefixState : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → PrefixState Player L
  | _, _, .ret _, config => ⟨_, config.state, config.disqualifications⟩
  | _, _, .sample _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixState next)
  | _, _, .commit _ _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixState next)
  | _, _, .reveal _ _ _ _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixState next)

/-- The initial record of disqualifications is recoverable by removing the entries for the suffix.
-/
private theorem initialDisqualifications_runFrom
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (config : Config Player L Γ) (final : Config Player L program.terminalCtx)
    (reached : final ∈ (runFrom program profile config).support) :
    Disqualifications.back^[instructionCount program] final.disqualifications =
      config.disqualifications := by
  induction program with
  | ret payoffs =>
      have same := (PMF.mem_support_pure_iff _ _).mp reached
      subst final
      rfl
  | sample name fresh law next ih =>
      rw [runFrom_sample, PMF.support_bind] at reached
      obtain ⟨value, _, present⟩ := Set.mem_iUnion₂.mp reached
      rw [instructionCount, Function.iterate_succ_apply', ih _ _ _ present]
      exact Disqualifications.back_record _ _
  | commit name owner fresh guard next ih =>
      rw [runFrom_commit, PMF.support_bind] at reached
      obtain ⟨choice, _, present⟩ := Set.mem_iUnion₂.mp reached
      rw [instructionCount, Function.iterate_succ_apply', ih _ _ _ present]
      exact Disqualifications.back_record _ _
  | reveal published owner name fresh selected unresolved next ih =>
      rw [runFrom_reveal, PMF.support_bind] at reached
      obtain ⟨attempt, _, present⟩ := Set.mem_iUnion₂.mp reached
      rw [instructionCount, Function.iterate_succ_apply', ih _ _ _ present]
      exact Disqualifications.back_record _ _

/-- Later instructions only add typed variables and disqualification entries, so the final state
determines the state after any given number of instructions. -/
def terminalPrefixState : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Nat →
      State L program.terminalCtx × Disqualifications Player → PrefixState Player L
  | Γ, _, program, 0, final =>
      ⟨Γ, initialState program final.1, Disqualifications.back^[instructionCount program] final.2⟩
  | Γ, _, .ret _, _ + 1, final => ⟨Γ, final⟩
  | _, _, .sample _ _ _ next, count + 1, final => terminalPrefixState next count final
  | _, _, .commit _ _ _ _ next, count + 1, final => terminalPrefixState next count final
  | _, _, .reveal _ _ _ _ _ _ next, count + 1, final => terminalPrefixState next count final

private theorem ProtocolState.prefixState_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    prefixState program (entry program config) = ⟨Γ, config.state, config.disqualifications⟩ := by
  cases program <;> rfl

private theorem terminalPrefixState_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (config : Config Player L Γ) (final : Config Player L program.terminalCtx)
    (reached : final ∈ (runFrom program profile config).support) :
    terminalPrefixState program 0 (final.state, final.disqualifications) =
      ⟨Γ, config.state, config.disqualifications⟩ := by
  simp only [terminalPrefixState, initialState_runFrom _ _ _ _ reached,
    initialDisqualifications_runFrom _ _ _ _ reached]

private theorem terminalPrefixState_zero
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (config : Config Player L Γ) :
    (runFrom program profile config).map (fun final =>
      terminalPrefixState program 0 (final.state, final.disqualifications)) =
      PMF.pure ⟨Γ, config.state, config.disqualifications⟩ := by
  rw [map_congr_on_support _ (g := fun _ => ⟨Γ, config.state, config.disqualifications⟩) ?_,
    pmf_map_fun_const]
  exact terminalPrefixState_entry program profile config

private theorem ProtocolState.remaining_le_length {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (point : ProtocolState program) :
    remaining program point ≤ instructionCount program := by
  induction program with
  | ret => exact le_rfl
  | sample _ _ _ next ih | commit _ _ _ _ next ih | reveal _ _ _ _ _ _ next ih =>
      cases point with
      | inl => exact le_rfl
      | inr p => exact Nat.le_succ_of_le (ih p)

/-- Every supported continuation retains the typed variables and disqualifications observed at
its starting instruction, including at a return. -/
theorem ProtocolState.terminalPrefixState_of_continuation
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (point : ProtocolState program) (rank : Nat)
    (position : rank + remaining program point = instructionCount program)
    (final : Config Player L program.terminalCtx)
    (reached : final ∈ (continuationDistribution program profile point).support) :
    terminalPrefixState program rank (final.state, final.disqualifications) =
      prefixState program point := by
  induction program generalizing rank with
  | ret payoffs =>
      have same := (PMF.mem_support_pure_iff _ _).mp reached
      subst final
      cases rank <;> rfl
  | sample _ _ _ next ih | commit _ _ _ _ next ih | reveal _ _ _ _ _ _ next ih =>
      cases point with
      | inl config =>
          have zero : rank = 0 := by simpa [remaining, instructionCount] using position
          subst rank
          exact terminalPrefixState_entry _ _ _ _ reached
      | inr p =>
          change rank + remaining next p = instructionCount next + 1 at position
          have smaller := remaining_le_length next p
          cases rank with
          | zero => omega
          | succ rank => exact ih _ p rank (by omega) final reached

/-- The list actually sampled by successive source steps is determined by the
terminal typed variables and disqualifications. The observer may read each rank differently. -/
theorem behavioralStatePath_prefixState_eq [Fintype Player] {Obs : Type*}
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (config : Config Player L Γ) (count : Nat)
    (bounded : count ≤ instructionCount program) (read : Nat → PrefixState Player L → Obs) :
    observedPath (fun _ => ProtocolState.behavioralStateStep program profile)
        (fun i p => read i (ProtocolState.prefixState program p)) 0 count
        (ProtocolState.entry program config) =
      (runFrom program profile config).map fun final =>
        (List.range' 0 (count + 1)).map fun i =>
          read i (terminalPrefixState program i (final.state, final.disqualifications)) := by
  classical
  rw [← ProtocolState.continuationDistribution_entry program profile config]
  apply observedPath_eq_map _ _ (fun _ => ProtocolState.continuationDistribution program profile)
    (fun i final => read i (terminalPrefixState program i (final.state, final.disqualifications)))
    (fun i p => i + ProtocolState.remaining program p = instructionCount program)
    (instructionCount program) _ _ _ 0 count (by omega) _ (by simp)
  · intro i hi p position next reached
    have running : ¬ ProtocolState.terminal program p := by
      rw [← ProtocolState.remaining_zero_iff_terminal]
      omega
    rw [ProtocolState.behavioralStateStep, ite_eq_right_iff.mpr (fun h => (running h).elim)]
      at reached
    obtain ⟨joint, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp reached
    have decreases := ProtocolState.remaining_step program p next joint running moved
    omega
  · intro _ _ p _
    exact (ProtocolState.behavioralStateStep_continuation program profile p).symm
  · intro i _ p position final reached
    exact congrArg (read i) (ProtocolState.terminalPrefixState_of_continuation program profile
      p i position final reached)

/-- Reading the ordinary behavioral kernel at any finite prefix agrees with
reading the corresponding retained fields of the terminal run. -/
theorem behavioralStatePrefix_prefixState_eq [Fintype Player]
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (config : Config Player L Γ) (count : Nat) :
    ((fun law => law.bind (ProtocolState.behavioralStateStep program profile))^[count]
      (PMF.pure (ProtocolState.entry program config))).map (ProtocolState.prefixState program) =
      (runFrom program profile config).map (fun final =>
        terminalPrefixState program count (final.state, final.disqualifications)) := by
  induction program generalizing count with
  | ret payoffs =>
      have fixed :
          (fun law => law.bind (ProtocolState.behavioralStateStep (.ret payoffs) profile))^[count]
            (PMF.pure (ProtocolState.entry (.ret payoffs) config)) = PMF.pure config := by
        induction count with
        | zero => rfl
        | succ count ih =>
            rw [Function.iterate_succ_apply', ih, PMF.pure_bind]
            simp [ProtocolState.behavioralStateStep, ProtocolState.terminal]
      rw [fixed]
      cases count <;> rfl
  | sample name fresh law next ih =>
      cases count with
      | zero =>
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixState_entry,
            terminalPrefixState_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_sample, runFrom_sample]
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, terminalPrefixState,
            ProtocolState.prefixState, Sum.elim_inr]
          exact bind_congr_on_support _ fun value _ => ih _ _ _
  | commit name owner fresh guard next ih =>
      cases count with
      | zero =>
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixState_entry,
            terminalPrefixState_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_commit, runFrom_commit]
          simp only [Config.view_disqualified, PMF.map_bind, PMF.map_comp, Function.comp_def,
            terminalPrefixState, ProtocolState.prefixState, Sum.elim_inr]
          exact bind_congr_on_support _ fun choice _ => ih _ _ _
  | reveal published owner name fresh selected unresolved next ih =>
      cases count with
      | zero =>
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixState_entry,
            terminalPrefixState_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_reveal, runFrom_reveal]
          simp only [Config.view_disqualified, PMF.map_bind, PMF.map_comp, Function.comp_def,
            terminalPrefixState, ProtocolState.prefixState, Sum.elim_inr]
          exact bind_congr_on_support _ fun attempt _ => ih _ _ _

/-- Joint source observations retain their dependence under a distributed initialization. -/
theorem Setup.behavioralStatePath_prefixState_eq [Fintype Player] {Obs : Type*}
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (count : Nat) (bounded : count ≤ instructionCount setup.program)
    (read : Nat → PrefixState Player L → Obs) :
    (setup.initialDistribution.bind fun initial =>
      observedPath (fun _ => ProtocolState.behavioralStateStep setup.program profile)
        (fun i p => read i (ProtocolState.prefixState setup.program p)) 0 count
        (ProtocolState.entry setup.program (Config.initial initial))) =
      (setup.run profile).map fun final => (List.range' 0 (count + 1)).map fun i =>
        read i (terminalPrefixState setup.program i (final.state, final.disqualifications)) := by
  simp only [Setup.run, SourceProgram.run, PMF.map_bind]
  exact bind_congr_on_support _ fun initial _ =>
    SourceProgram.behavioralStatePath_prefixState_eq setup.program profile (Config.initial initial)
      count bounded read

/-- The state at a prefix is a projection of the terminal law for a distributed
initialization. -/
theorem Setup.behavioralStatePrefix_prefixState_eq [Fintype Player]
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (count : Nat) :
    (setup.initialDistribution.bind fun initial =>
      (fun law => law.bind (ProtocolState.behavioralStateStep setup.program profile))^[count]
        (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map
          (ProtocolState.prefixState setup.program) =
      (setup.run profile).map (fun final =>
        terminalPrefixState setup.program count (final.state, final.disqualifications)) := by
  simp only [Setup.run, SourceProgram.run, PMF.map_bind]
  exact bind_congr_on_support _ fun initial _ =>
    SourceProgram.behavioralStatePrefix_prefixState_eq setup.program profile
        (Config.initial initial)
      count

end Vegas.SourceProgram
