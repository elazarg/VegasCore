module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT License (see LICENSE). -/

public import Vegas.Source.Protocol.StateKernel
public import GameTheoryExtensions.Math.Probability.ObservedPath
public import Vegas.Source.Language.InitialState

@[expose] public section

/-! # Typed cells and disqualifications at source prefixes -/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The typed environment at the current instruction and the full record of disqualifications. -/
abbrev PrefixReadout (Player : Type) (L : IExpr) :=
  Σ Γ : SourceCtx Player L, State L Γ × Disqualifications Player

/-- Read the source cells and disqualifications at an arbitrary source program point. -/
def ProtocolState.prefixReadout : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → ProtocolState program → PrefixReadout Player L
  | _, _, .ret _, config => ⟨_, config.state, config.disqualifications⟩
  | _, _, .sample _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixReadout next)
  | _, _, .commit _ _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixReadout next)
  | _, _, .reveal _ _ _ _ _ _ next, state =>
      state.elim (fun config => ⟨_, config.state, config.disqualifications⟩) (prefixReadout next)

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
      obtain ⟨disclose, _, present⟩ := Set.mem_iUnion₂.mp reached
      rw [instructionCount, Function.iterate_succ_apply', ih _ _ _ present]
      exact Disqualifications.back_record _ _

/-- Later instructions only add typed cells and disqualification entries, so the terminal
readout determines the readout after any given number of instructions. -/
def terminalPrefixReadout : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Nat →
      State L program.terminalCtx × Disqualifications Player → PrefixReadout Player L
  | Γ, _, program, 0, final =>
      ⟨Γ, initialState program final.1, Disqualifications.back^[instructionCount program] final.2⟩
  | Γ, _, .ret _, _ + 1, final => ⟨Γ, final⟩
  | _, _, .sample _ _ _ next, count + 1, final => terminalPrefixReadout next count final
  | _, _, .commit _ _ _ _ next, count + 1, final => terminalPrefixReadout next count final
  | _, _, .reveal _ _ _ _ _ _ next, count + 1, final => terminalPrefixReadout next count final

private theorem ProtocolState.prefixReadout_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    prefixReadout program (entry program config) = ⟨Γ, config.state, config.disqualifications⟩ := by
  cases program <;> rfl

private theorem terminalPrefixReadout_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (config : Config Player L Γ) (final : Config Player L program.terminalCtx)
    (reached : final ∈ (runFrom program profile config).support) :
    terminalPrefixReadout program 0 (final.state, final.disqualifications) =
      ⟨Γ, config.state, config.disqualifications⟩ := by
  simp only [terminalPrefixReadout, initialState_runFrom _ _ _ _ reached,
    initialDisqualifications_runFrom _ _ _ _ reached]

private theorem terminalPrefixReadout_zero
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (config : Config Player L Γ) :
    (runFrom program profile config).map (fun final =>
      terminalPrefixReadout program 0 (final.state, final.disqualifications)) =
      PMF.pure ⟨Γ, config.state, config.disqualifications⟩ := by
  rw [map_congr_on_support _ (g := fun _ => ⟨Γ, config.state, config.disqualifications⟩) ?_,
    pmf_map_fun_const]
  exact terminalPrefixReadout_entry program profile config

private theorem ProtocolState.remaining_le_length {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (point : ProtocolState program) :
    remaining program point ≤ instructionCount program := by
  induction program with
  | ret => exact le_rfl
  | sample _ _ _ next ih | commit _ _ _ _ next ih | reveal _ _ _ _ _ _ next ih =>
      cases point with
      | inl => exact le_rfl
      | inr p => exact Nat.le_succ_of_le (ih p)

/-- Every supported continuation retains the typed cells and disqualifications observed at
its starting instruction, including at a return. -/
theorem ProtocolState.terminalPrefixReadout_of_continuation
    {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (profile : BehavioralProfile program)
    (point : ProtocolState program) (rank : Nat)
    (position : rank + remaining program point = instructionCount program)
    (final : Config Player L program.terminalCtx)
    (reached : final ∈ (continuationDistribution program profile point).support) :
    terminalPrefixReadout program rank (final.state, final.disqualifications) =
      prefixReadout program point := by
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
          exact terminalPrefixReadout_entry _ _ _ _ reached
      | inr p =>
          change rank + remaining next p = instructionCount next + 1 at position
          have smaller := remaining_le_length next p
          cases rank with
          | zero => omega
          | succ rank => exact ih _ p rank (by omega) final reached

/-- The list actually sampled by successive source steps is determined by the
terminal typed cells and disqualifications. The observer may read each rank differently. -/
theorem behavioralStatePath_readout_eq [Fintype Player] {Obs : Type*}
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (config : Config Player L Γ) (count : Nat)
    (bounded : count ≤ instructionCount program) (read : Nat → PrefixReadout Player L → Obs) :
    observedPath (fun _ => ProtocolState.behavioralStateStep program profile)
        (fun i p => read i (ProtocolState.prefixReadout program p)) 0 count
        (ProtocolState.entry program config) =
      (runFrom program profile config).map fun final =>
        (List.range' 0 (count + 1)).map fun i =>
          read i (terminalPrefixReadout program i (final.state, final.disqualifications)) := by
  classical
  rw [← ProtocolState.continuationDistribution_entry program profile config]
  apply observedPath_eq_map _ _ (fun _ => ProtocolState.continuationDistribution program profile)
    (fun i final => read i (terminalPrefixReadout program i (final.state, final.disqualifications)))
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
    exact congrArg (read i) (ProtocolState.terminalPrefixReadout_of_continuation program profile
      p i position final reached)

/-- Reading the ordinary behavioral kernel at any finite prefix agrees with
reading the corresponding retained fields of the terminal run. -/
theorem behavioralStatePrefix_readout_eq [Fintype Player]
    {Γ : SourceCtx Player L} {O : Finset VarId} (program : SourceProgram Player L Γ O)
    (profile : BehavioralProfile program) (config : Config Player L Γ) (count : Nat) :
    ((fun law => law.bind (ProtocolState.behavioralStateStep program profile))^[count]
      (PMF.pure (ProtocolState.entry program config))).map (ProtocolState.prefixReadout program) =
      (runFrom program profile config).map (fun final =>
        terminalPrefixReadout program count (final.state, final.disqualifications)) := by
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
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixReadout_entry,
            terminalPrefixReadout_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_sample, runFrom_sample]
          simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, terminalPrefixReadout,
            ProtocolState.prefixReadout, Sum.elim_inr]
          exact bind_congr_on_support _ fun value _ => ih _ _ _
  | commit name owner fresh guard next ih =>
      cases count with
      | zero =>
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixReadout_entry,
            terminalPrefixReadout_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_commit, runFrom_commit]
          simp only [Config.view_disqualified, PMF.map_bind, PMF.map_comp, Function.comp_def,
            terminalPrefixReadout, ProtocolState.prefixReadout, Sum.elim_inr]
          exact bind_congr_on_support _ fun choice _ => ih _ _ _
  | reveal published owner name fresh selected unresolved next ih =>
      cases count with
      | zero =>
          rw [Function.iterate_zero_apply, PMF.pure_map, ProtocolState.prefixReadout_entry,
            terminalPrefixReadout_zero]
      | succ count =>
          rw [ProtocolState.behavioralStatePrefix_reveal, runFrom_reveal]
          simp only [Config.view_disqualified, PMF.map_bind, PMF.map_comp, Function.comp_def,
            terminalPrefixReadout, ProtocolState.prefixReadout, Sum.elim_inr]
          exact bind_congr_on_support _ fun disclose _ => ih _ _ _

/-- Joint source observations retain their dependence under a distributed initialization. -/
theorem Setup.behavioralStatePath_readout_eq [Fintype Player] {Obs : Type*}
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (count : Nat) (bounded : count ≤ instructionCount setup.program)
    (read : Nat → PrefixReadout Player L → Obs) :
    (setup.initialDistribution.bind fun initial =>
      observedPath (fun _ => ProtocolState.behavioralStateStep setup.program profile)
        (fun i p => read i (ProtocolState.prefixReadout setup.program p)) 0 count
        (ProtocolState.entry setup.program (Config.initial initial))) =
      (setup.run profile).map fun final => (List.range' 0 (count + 1)).map fun i =>
        read i (terminalPrefixReadout setup.program i (final.state, final.disqualifications)) := by
  simp only [Setup.run, SourceProgram.run, PMF.map_bind]
  exact bind_congr_on_support _ fun initial _ =>
    SourceProgram.behavioralStatePath_readout_eq setup.program profile (Config.initial initial)
      count bounded read

/-- Prefix readout is a projection of the terminal law for a distributed initialization. -/
theorem Setup.behavioralStatePrefix_readout_eq [Fintype Player]
    (setup : Setup (Player := Player) (L := L)) (profile : BehavioralProfile setup.program)
    (count : Nat) :
    (setup.initialDistribution.bind fun initial =>
      (fun law => law.bind (ProtocolState.behavioralStateStep setup.program profile))^[count]
        (PMF.pure (ProtocolState.entry setup.program (Config.initial initial)))).map
          (ProtocolState.prefixReadout setup.program) =
      (setup.run profile).map (fun final =>
        terminalPrefixReadout setup.program count (final.state, final.disqualifications)) := by
  simp only [Setup.run, SourceProgram.run, PMF.map_bind]
  exact bind_congr_on_support _ fun initial _ =>
    SourceProgram.behavioralStatePrefix_readout_eq setup.program profile (Config.initial initial)
      count

end Vegas.SourceProgram
