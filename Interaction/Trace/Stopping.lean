module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Trace.RoundTrace
public import GameTheoryExtensions.Math.Probability.Support

@[expose] public section

/-! # Builder rounds stopped at a predicate

`Interaction.ReactiveApplication.runUntil` executes builder rounds until a
stopping predicate holds or its round budget is spent. Every round records
exactly one builder command, so the rounds left before a horizon are read
from the environment recall by `Interaction.ReactiveApplication.runToHorizon`.
Running to the horizon is the same as running to the stopping point and then on to the horizon
(`runToHorizon_eq_runUntilHorizon_bind`): the round evaluator has the Markov
property at every stopping time, for arbitrary builders and player policies.
-/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

/-- Builder rounds until `stop` holds, for at most `count` rounds. -/
def runUntil (builder : app.Builder) (players : Principal → app.Policy)
    (stop : app.Execution → Prop) [DecidablePred stop] : Nat → app.Execution → PMF app.Execution
  | 0, execution => PMF.pure execution
  | count + 1, execution =>
      if stop execution then PMF.pure execution
      else (app.round builder players execution).bind (runUntil builder players stop count)

/-- With an unreachable stop, the stopped evaluator executes its full round budget. -/
theorem runUntil_false_eq_runRounds (builder : app.Builder) (players : Principal → app.Policy)
    (count : Nat) (execution : app.Execution) :
    app.runUntil builder players (fun _ => False) count execution =
      app.runRounds builder players count execution := by
  induction count generalizing execution with
  | zero => rfl
  | succ count ih =>
      simp only [runUntil, ite_false, runRounds]
      exact congrArg (PMF.bind _) (funext ih)

/-- The builder rounds left before `horizon`, counted from the environment
recall. -/
def runToHorizon (builder : app.Builder) (players : Principal → app.Policy)
    (horizon : Nat) (execution : app.Execution) : PMF app.Execution :=
  app.runRounds builder players (horizon - execution.environmentRecall.length) execution

/-- Builder rounds until `stop` holds or the horizon is reached. -/
def runUntilHorizon (builder : app.Builder) (players : Principal → app.Policy)
    (stop : app.Execution → Prop) [DecidablePred stop] (horizon : Nat)
    (execution : app.Execution) : PMF app.Execution :=
  app.runUntil builder players stop (horizon - execution.environmentRecall.length) execution

variable (builder : app.Builder) (players : Principal → app.Policy)

/-- A round records exactly one builder command. -/
theorem round_environmentRecall_length (execution next : app.Execution)
    (reached : next ∈ (app.round builder players execution).support) :
    next.environmentRecall.length = execution.environmentRecall.length + 1 := by
  obtain ⟨command, _, dispatched⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
  rw [app.dispatch_environmentRecall players command execution next dispatched]
  simp only [List.length_append, List.length_singleton]

theorem runRounds_environmentRecall_length (count : Nat) (execution next : app.Execution)
    (reached : next ∈ (app.runRounds builder players count execution).support) :
    next.environmentRecall.length = execution.environmentRecall.length + count := by
  induction count generalizing execution with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      rfl
  | succ count ih =>
      obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
      rw [ih middle rest, app.round_environmentRecall_length builder players execution middle
        moved]
      omega

theorem runUntil_of_stop (stop : app.Execution → Prop) [DecidablePred stop] (count : Nat)
    (execution : app.Execution) (stopped : stop execution) :
    app.runUntil builder players stop count execution = PMF.pure execution := by
  cases count with
  | zero => rfl
  | succ count => simp only [runUntil, stopped, ↓reduceIte]

/-- A stopped point is reached by some number of complete rounds within the
budget. -/
theorem runUntil_runRounds (stop : app.Execution → Prop) [DecidablePred stop] (count : Nat)
    (execution stopped : app.Execution)
    (reached : stopped ∈ (app.runUntil builder players stop count execution).support) :
    ∃ used ≤ count, stopped ∈ (app.runRounds builder players used execution).support ∧
      stopped.environmentRecall.length = execution.environmentRecall.length + used := by
  induction count generalizing execution with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact ⟨0, le_rfl, by simp [runRounds], rfl⟩
  | succ count ih =>
      by_cases halt : stop execution
      · rw [app.runUntil_of_stop builder players stop _ execution halt] at reached
        cases (PMF.mem_support_pure_iff _ _).mp reached
        exact ⟨0, Nat.zero_le _, by simp [runRounds], rfl⟩
      · simp only [runUntil, halt, ↓reduceIte] at reached
        obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
        obtain ⟨used, within, supported, length⟩ := ih middle rest
        refine ⟨used + 1, by omega, ?_, ?_⟩
        · rw [Nat.add_comm, runRounds_add, PMF.support_bind]
          exact Set.mem_iUnion₂.mpr ⟨middle,
            by simpa only [runRounds, PMF.bind_pure] using moved, supported⟩
        · rw [length, app.round_environmentRecall_length builder players execution middle moved]
          omega

/-- A stopped point satisfies the predicate or has spent the whole budget. -/
theorem runUntil_stopped (stop : app.Execution → Prop) [DecidablePred stop] (count : Nat)
    (execution stopped : app.Execution)
    (reached : stopped ∈ (app.runUntil builder players stop count execution).support) :
    stop stopped ∨
      stopped.environmentRecall.length = execution.environmentRecall.length + count := by
  induction count generalizing execution with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact Or.inr rfl
  | succ count ih =>
      by_cases halt : stop execution
      · rw [app.runUntil_of_stop builder players stop _ execution halt] at reached
        cases (PMF.mem_support_pure_iff _ _).mp reached
        exact Or.inl halt
      · simp only [runUntil, halt, ↓reduceIte] at reached
        obtain ⟨middle, moved, rest⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
        rcases ih middle rest with done | spent
        · exact Or.inl done
        · right
          rw [spent, app.round_environmentRecall_length builder players execution middle moved]
          omega

/-- **Markov property at a stopping time.** Running to the horizon is running
until `stop`, then on to the horizon from the stopped point. -/
theorem runToHorizon_eq_runUntilHorizon_bind (stop : app.Execution → Prop) [DecidablePred stop]
    (horizon : Nat) (execution : app.Execution) :
    app.runToHorizon builder players horizon execution =
      (app.runUntilHorizon builder players stop horizon execution).bind
        (app.runToHorizon builder players horizon) := by
  unfold runUntilHorizon
  generalize left : horizon - execution.environmentRecall.length = count
  induction count generalizing execution with
  | zero =>
      simp only [runUntil, PMF.pure_bind]
  | succ count ih =>
      by_cases halt : stop execution
      · rw [app.runUntil_of_stop builder players stop _ execution halt, PMF.pure_bind]
      · simp only [runUntil, halt, ↓reduceIte, PMF.bind_bind]
        rw [runToHorizon, left, runRounds]
        apply bind_congr_on_support _
        intro middle moved
        have length := app.round_environmentRecall_length builder players execution middle moved
        have remaining : horizon - middle.environmentRecall.length = count := by omega
        have step := ih middle remaining
        rw [runToHorizon, remaining] at step
        exact step

/-- Complete rounds from a supported initialized execution stay supported. -/
theorem roundsFrom_runRounds (initial : PMF app.State) (count used : Nat)
    (execution next : app.Execution)
    (supported : execution ∈ (app.roundsFrom initial builder players count).support)
    (reached : next ∈ (app.runRounds builder players used execution).support) :
    next ∈ (app.roundsFrom initial builder players (count + used)).support := by
  obtain ⟨state, stateMem, prior⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ supported)
  unfold roundsFrom
  rw [PMF.support_bind]
  refine Set.mem_iUnion₂.mpr ⟨state, stateMem, ?_⟩
  rw [runRounds_add, PMF.support_bind]
  exact Set.mem_iUnion₂.mpr ⟨execution, prior, reached⟩

/-- Stopped points of a supported initialized execution are supported, at their
own recall length. -/
theorem roundsFrom_runUntil (initial : PMF app.State) (stop : app.Execution → Prop)
    [DecidablePred stop] (count : Nat) (execution stopped : app.Execution)
    (supported : execution ∈ (app.roundsFrom initial builder players
      execution.environmentRecall.length).support)
    (reached : stopped ∈ (app.runUntil builder players stop count execution).support) :
    stopped ∈ (app.roundsFrom initial builder players
      stopped.environmentRecall.length).support := by
  obtain ⟨used, _, rounds, length⟩ :=
    app.runUntil_runRounds builder players stop count execution stopped reached
  rw [length]
  exact app.roundsFrom_runRounds builder players initial _ used execution stopped supported rounds

/-- An execution at which a run stops within the horizon is reached by complete rounds within the
horizon. -/
theorem roundsFrom_runUntilHorizon {initial : PMF app.State} {stop : app.Execution → Prop}
    [DecidablePred stop] {horizon : Nat} {execution stopped : app.Execution}
    (supported : execution ∈ (app.roundsFrom initial builder players
      execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon)
    (reached : stopped ∈ (app.runUntilHorizon builder players stop horizon execution).support) :
    stopped ∈ (app.roundsFrom initial builder players
        stopped.environmentRecall.length).support ∧
      stopped.environmentRecall.length ≤ horizon := by
  obtain ⟨used, enough, _, lengths⟩ := app.runUntil_runRounds builder players stop _ execution
    stopped reached
  exact ⟨app.roundsFrom_runUntil builder players initial stop _ execution stopped supported
    reached, by omega⟩

/-- A stopped point before the horizon satisfies the predicate, or the horizon is
spent. -/
theorem runUntilHorizon_stopped
    (stop : app.Execution → Prop) [DecidablePred stop] (horizon remaining : Nat)
    (execution stopped : app.Execution)
    (accounted : execution.environmentRecall.length + remaining = horizon)
    (reached : stopped ∈ (app.runUntilHorizon builder players stop horizon execution).support) :
    stop stopped ∨ stopped.environmentRecall.length = horizon := by
  rcases app.runUntil_stopped builder players stop _ execution stopped reached with done | spent
  · exact Or.inl done
  · right
    omega

/-- Two stopping rules that agree along runs keeping an invariant stop those
runs alike. -/
theorem runUntil_stop_congr (first second : app.Execution → Prop) [DecidablePred first]
    [DecidablePred second] (invariant : app.Execution → Prop)
    (agree : ∀ execution, invariant execution → (first execution ↔ second execution))
    (preserved : ∀ execution, invariant execution → ¬ first execution →
      ∀ next ∈ (app.round builder players execution).support, invariant next) :
    ∀ (count : Nat) (execution : app.Execution), invariant execution →
      app.runUntil builder players first count execution =
        app.runUntil builder players second count execution := by
  intro count
  induction count with
  | zero => intro _ _; rfl
  | succ count ih =>
      intro execution holds
      by_cases halt : first execution
      · rw [app.runUntil_of_stop builder players first _ execution halt,
          app.runUntil_of_stop builder players second _ execution
            ((agree execution holds).mp halt)]
      · have running : ¬ second execution := fun stopped =>
          halt ((agree execution holds).mpr stopped)
        simp only [runUntil, halt, running, ↓reduceIte]
        apply bind_congr_on_support _
        intro next reached
        exact ih next (preserved execution holds halt next reached)

section RoundCongruence

variable {β : Type*}

/-- **Stopped runs from a round congruence.** Two profiles whose single rounds
have equal laws of a readout `ψ` from executions with equal readouts, under
per-side invariants that rounds keep and that determine when to stop, have
equal laws of `ψ` after any number of stopped rounds. The invariants are indexed
by the rounds still to run. -/
theorem runUntil_map_congr_of_rounds (builder : app.Builder)
    (first second : Principal → app.Policy) (stop : app.Execution → Prop) [DecidablePred stop]
    (ψ : app.Execution → β) (leftHolds rightHolds : Nat → app.Execution → Prop)
    (stops : ∀ n left right, leftHolds n left → rightHolds n right → ψ left = ψ right →
      (stop left ↔ stop right))
    (rounds : ∀ n left right, leftHolds (n + 1) left → rightHolds (n + 1) right →
      ψ left = ψ right → ¬ stop left →
      (app.round builder first left).map ψ = (app.round builder second right).map ψ)
    (leftStep : ∀ n left, leftHolds (n + 1) left → ¬ stop left →
      ∀ next ∈ (app.round builder first left).support, leftHolds n next)
    (rightStep : ∀ n right, rightHolds (n + 1) right → ¬ stop right →
      ∀ next ∈ (app.round builder second right).support, rightHolds n next) :
    ∀ count left right, leftHolds count left → rightHolds count right → ψ left = ψ right →
      (app.runUntil builder first stop count left).map ψ =
        (app.runUntil builder second stop count right).map ψ := by
  intro count
  induction count with
  | zero =>
      intro left right _ _ same
      simp only [ReactiveApplication.runUntil, PMF.pure_map]
      exact congrArg PMF.pure same
  | succ count ih =>
      intro left right leftValid rightValid same
      by_cases halted : stop left
      · have rightHalted := (stops _ left right leftValid rightValid same).mp halted
        rw [app.runUntil_of_stop builder first stop _ left halted,
          app.runUntil_of_stop builder second stop _ right rightHalted, PMF.pure_map,
          PMF.pure_map]
        exact congrArg PMF.pure same
      · have rightRunning : ¬ stop right := fun rightHalted =>
          halted ((stops _ left right leftValid rightValid same).mpr rightHalted)
        simp only [ReactiveApplication.runUntil, halted, rightRunning, ↓reduceIte, PMF.map_bind]
        apply bind_eq_of_map_eq _ _ _ _ (rounds count left right leftValid rightValid same halted)
        intro next nextReached other otherReached equal
        exact ih next other (leftStep count left leftValid halted next nextReached)
          (rightStep count right rightValid rightRunning other otherReached) equal

end RoundCongruence

variable {app}

/-- A count-indexed invariant preserved by every round that is taken holds at
every execution a stopped run reaches. -/
theorem runUntil_support_holds (builder : app.Builder)
    (players : Principal → app.Policy) (stop : app.Execution → Prop) [DecidablePred stop]
    (holds : Nat → app.Execution → Prop)
    (preserved : ∀ n execution, holds (n + 1) execution → ¬ stop execution →
      ∀ next ∈ (app.round builder players execution).support, holds n next) :
    ∀ (count : Nat) (execution : app.Execution), holds count execution →
      ∀ final ∈ (app.runUntil builder players stop count execution).support,
        ∃ n, holds n final := by
  intro count
  induction count with
  | zero =>
      intro execution valid final reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact ⟨0, valid⟩
  | succ count ih =>
      intro execution valid final reached
      by_cases stopped : stop execution
      · rw [app.runUntil_of_stop builder players stop _ execution stopped,
          PMF.mem_support_pure_iff] at reached
        subst reached
        exact ⟨count + 1, valid⟩
      · simp only [ReactiveApplication.runUntil, stopped, ↓reduceIte] at reached
        obtain ⟨next, nextReached, finalReached⟩ :=
          Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
        exact ih next (preserved count execution valid stopped next nextReached) final
          finalReached

/-- A property that every round before the horizon keeps, as long as the run has not stopped, holds
where the run stops. -/
theorem runUntilHorizon_induction {builder : app.Builder} {players : Principal → app.Policy}
    {stop : app.Execution → Prop} [DecidablePred stop] {horizon : Nat}
    (holds : app.Execution → Prop)
    (round : ∀ current, holds current → current.environmentRecall.length < horizon →
      ¬ stop current → ∀ next ∈ (app.round builder players current).support, holds next)
    {execution final : app.Execution} (start : holds execution)
    (reached : final ∈ (app.runUntilHorizon builder players stop horizon execution).support) :
    holds final := by
  obtain ⟨_, held, _⟩ := app.runUntil_support_holds builder players stop
    (fun count current => holds current ∧
      (count = 0 ∨ current.environmentRecall.length + count = horizon))
    (fun count current valid running next moved => by
      have length := app.round_environmentRecall_length builder players current next moved
      exact ⟨round current valid.1 (by omega) running next moved, by omega⟩)
    _ execution ⟨start, by omega⟩ final reached
  exact held

/-- Some number of rounds leads from `execution` to `next`, which is within the horizon. -/
def Leads (app : ReactiveApplication Principal) (builder : app.Builder)
    (players : Principal → app.Policy) (horizon : Nat) (execution next : app.Execution) : Prop :=
  next.environmentRecall.length ≤ horizon ∧
    ∃ count, next ∈ (app.runRounds builder players count execution).support

namespace Leads

variable {builder : app.Builder} {players : Principal → app.Policy} {horizon : Nat}
  {execution next final : app.Execution}

theorem refl (bounded : execution.environmentRecall.length ≤ horizon) :
    app.Leads builder players horizon execution execution :=
  ⟨bounded, 0, (PMF.mem_support_pure_iff _ _).mpr rfl⟩

theorem round (leads : app.Leads builder players horizon execution next)
    (within : next.environmentRecall.length < horizon)
    (moved : final ∈ (app.round builder players next).support) :
    app.Leads builder players horizon execution final := by
  obtain ⟨_, count, reached⟩ := leads
  refine ⟨by rw [app.round_environmentRecall_length builder players next final moved]; exact within,
    count + 1, ?_⟩
  rw [app.runRounds_add builder players count 1, PMF.mem_support_bind_iff]
  exact ⟨next, reached, by simpa only [runRounds, PMF.bind_pure] using moved⟩

end Leads

private theorem runUntil_map_eq_none_of_absorbing {Traffic : Type}
    (builder : app.Builder) (players : Principal → app.Policy)
    (stop bad : app.Execution → Prop) [DecidablePred stop]
    (read : app.Execution → Option Traffic)
    (absorbs : ∀ current, bad current → ∀ next ∈ (app.round builder players current).support,
      bad next)
    (erase : ∀ current, bad current → read current = none)
    (count : Nat) (current : app.Execution) (failed : bad current) :
    (app.runUntil builder players stop count current).map read = PMF.pure none := by
  have finalBad (final : app.Execution)
      (member : final ∈ (app.runUntil builder players stop count current).support) : bad final :=
    (app.runUntil_support_holds builder players stop (fun _ execution => bad execution)
      (fun _ execution holds _ next moved => absorbs execution holds next moved)
      count current failed final member).choose_spec
  calc
    _ = (app.runUntil builder players stop count current).map (fun _ => none) :=
      map_congr_on_support _ fun final member => erase final (finalBad final member)
    _ = _ := pmf_map_fun_const _ _

/-- Adding an absorbing failure stop does not change a readout that discards
all failed continuations. The evaluator and round budget remain the same. -/
theorem runUntil_map_stop_or_absorbing {Traffic : Type}
    (builder : app.Builder) (players : Principal → app.Policy)
    (stop bad : app.Execution → Prop) [DecidablePred stop] [DecidablePred bad]
    (read : app.Execution → Option Traffic)
    (absorbs : ∀ current, bad current → ∀ next ∈ (app.round builder players current).support,
      bad next)
    (erase : ∀ current, bad current → read current = none) :
    ∀ count current,
      (app.runUntil builder players stop count current).map read =
        (app.runUntil builder players (fun final => stop final ∨ bad final) count current).map
          read := by
  intro count
  induction count with
  | zero => intro current; rfl
  | succ count ih =>
    intro current
    by_cases failed : bad current
    · rw [runUntil_map_eq_none_of_absorbing builder players stop bad read absorbs erase
        (count + 1) current failed,
        app.runUntil_of_stop builder players (fun final => stop final ∨ bad final)
          (count + 1) current (Or.inr failed), PMF.pure_map, erase current failed]
    by_cases halted : stop current
    · rw [app.runUntil_of_stop builder players stop (count + 1) current halted,
        app.runUntil_of_stop builder players (fun final => stop final ∨ bad final)
          (count + 1) current (Or.inl halted)]
    · have running : ¬ (stop current ∨ bad current) := not_or.mpr ⟨halted, failed⟩
      simp only [runUntil, ite_eq_right halted, ite_eq_right running, PMF.map_bind]
      exact bind_congr_on_support _ fun next _ => ih next

end Interaction.ReactiveApplication
