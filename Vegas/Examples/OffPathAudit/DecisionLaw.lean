module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.Announcement

@[expose] public section

/-! # Control laws at the four activations after the public announcement -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Interaction Ledger GameTheory.Math.Probability Player

def rowStep (p : Player → app.Policy) (i : Player) (ex : app.Execution) : PMF app.Execution :=
  (p i (activationInput ex i).1 (activationInput ex i).2).map (respondAt ex i)

def beforeActivation (p : Player → app.Policy) (i : Player) : PMF app.Execution :=
  let x := PMF.pure markedRoot
  let y := x.bind (rowStep p first)
  let c := y.bind (rowStep p second)
  match i with
  | .first => x
  | .second => y
  | .productCheck => c
  | .equalityCheck => c.bind (rowStep p productCheck)

inductive Before : Player → app.Execution → Prop
  | start : Before first markedRoot
  | nextX (x : app.Action) : Before second (respondAt markedRoot first x)
  | nextY (x y : app.Action) :
      Before productCheck (respondAt (respondAt markedRoot first x) second y)
  | nextC (x y c : app.Action) : Before equalityCheck
      (respondAt (respondAt (respondAt markedRoot first x) second y) productCheck c)

private theorem before_next {i j : Player} (p : Player → app.Policy)
    (prior : ∀ ex ∈ (beforeActivation p i).support, Before i ex)
    (step : ∀ ex, Before i ex → ∀ a, Before j (respondAt ex i a))
    (law : beforeActivation p j = (beforeActivation p i).bind (rowStep p i)) :
    ∀ ex ∈ (beforeActivation p j).support, Before j ex := by
  intro ex mem
  rw [law] at mem
  obtain ⟨old, hit, act⟩ := (PMF.mem_support_bind_iff ..).mp mem
  obtain ⟨a, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp act
  exact step old (prior old hit) a

theorem before_supported (p : Player → app.Policy) (i) :
    ∀ ex ∈ (beforeActivation p i).support, Before i ex := by
  have hx : ∀ ex ∈ (beforeActivation p first).support, Before first ex := by
    intro ex mem; cases (PMF.mem_support_pure_iff ..).mp mem; exact .start
  have hy := before_next (j := second) p hx (by rintro _ h x; cases h; exact .nextX x) rfl
  have hc := before_next (j := productCheck) p hy (by
    rintro _ h y; cases h with | nextX x => exact .nextY x y) rfl
  have hd := before_next (j := equalityCheck) p hc (by
    rintro _ h c; cases h with | nextY x y => exact .nextC x y c) rfl
  cases i <;> assumption

private theorem Before.called {i ex} (h : Before i ex) : Called ex i := by cases h <;> rfl

theorem Before.input {i ex} (h : Before i ex) :
    activationInput ex i = activationInput markedRoot i := by
  cases h with
  | start => rfl
  | nextX x => exact (hidden_activation_inputs x ⟨none⟩ ⟨none⟩).1
  | nextY x y => exact (hidden_activation_inputs x y ⟨none⟩).2.1
  | nextC x y c => exact (hidden_activation_inputs x y c).2.2

def fuel : Player → Nat
  | .first => 1 | .second => 3 | .productCheck => 5 | .equalityCheck => 7

def remaining : Player → Nat
  | .first => 6 | .second => 5 | .productCheck => 4 | .equalityCheck => 3

def cutLaw (p : Player → app.Policy) (i : Player) : PMF app.ProtocolState :=
  (beforeActivation p i).map fun ex => active (remaining i) i (activate i ex)

def steps (p : Player → app.Policy) (n : Nat) :=
  (fun law => law.bind (app.controlStep (initialDistribution setup) horizon builder p))^[n]
    (PMF.pure markedControl)

private theorem steps_succ (p : Player → app.Policy) (n : Nat) :
    steps p (n + 1) = (steps p n).bind
      (app.controlStep (initialDistribution setup) horizon builder p) :=
  Function.iterate_succ_apply' ..

private theorem respond_step (p : Player → app.Policy) (n : Nat) (i : Player) (ex : app.Execution) :
    app.controlStep (initialDistribution setup) horizon builder p (active n i (activate i ex)) =
      (rowStep p i ex).map (idle n) := by
  simp only [ReactiveApplication.controlStep, active, ReactiveApplication.actor, Option.bind_some,
    ReactiveApplication.transition, ↓reduceIte, Option.getD_some, rowStep, PMF.map_comp]
  exact PMF.bind_pure_comp _ _

private theorem advance (p : Player → app.Policy) (i j : Player)
    (law : beforeActivation p j = (beforeActivation p i).bind (rowStep p i))
    (time : fuel j = fuel i + 2) (left : remaining i = remaining j + 1)
    (prior : steps p (fuel i) = cutLaw p i) : steps p (fuel j) = cutLaw p j := by
  have response : steps p (fuel i + 1) = (beforeActivation p j).map (idle (remaining i)) := by
    rw [steps_succ, prior, cutLaw, PMF.bind_map,
      law, PMF.map_bind]
    apply congrArg (PMF.bind _); funext ex
    exact respond_step p _ i ex
  rw [time]
  rw [steps_succ, response, PMF.bind_map, left]
  apply bind_congr_on_support
  intro ex mem
  exact activation_step _ ex j (before_supported p j ex mem).called (fun _ => none)

theorem steps_eq_cutLaw (p : Player → app.Policy) (i : Player) : steps p (fuel i) = cutLaw p i := by
  have hx : steps p (fuel first) = cutLaw p first := by
    rw [show fuel first = 0 + 1 from rfl, steps_succ]
    change (PMF.pure markedControl).bind _ = (PMF.pure markedRoot).map _
    rw [PMF.pure_bind, PMF.pure_map]
    exact activation_step 6 markedRoot first rfl (fun _ => none)
  have hy := advance p first second rfl rfl rfl hx
  have hc := advance p second productCheck rfl rfl rfl hy
  have hd := advance p productCheck equalityCheck rfl rfl rfl hc
  cases i <;> assumption

theorem cutLaw_update (p : Player → app.Policy) (i : Player) (alt : app.Policy) :
    cutLaw (Function.update p i alt) i = cutLaw p i := by
  cases i <;> rfl

end Vegas.Examples.OffPathAudit
