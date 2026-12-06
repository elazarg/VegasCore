module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.Callbacks

@[expose] public section

/-! # Pure deviations in the native continuation after the four markers -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open EventGraphRuntime Interaction GameTheory GameTheory.Math.Probability Player

/-- Read the send bits from the signed envelopes in the actual execution. -/
def sentBits (ex : app.Execution) (i : Player) : Bool :=
  ex.network.inputs.any fun m => decide (m.sender = i ∧ m.id.2 = 1)

theorem sentBits_responses (x y c d : app.Action) :
    sentBits (respondAt (respondAt (respondAt (respondAt markedRoot first x) second y)
      productCheck c) equalityCheck d) =
      bits x.transmission.isSome y.transmission.isSome c.transmission.isSome
        d.transmission.isSome := by
  funext i
  cases i <;> rcases x with ⟨_ | sx⟩ <;> rcases y with ⟨_ | sy⟩ <;>
    rcases c with ⟨_ | sc⟩ <;> rcases d with ⟨_ | sd⟩ <;> rfl

def rowBits (p : Player → app.Policy) (i : Player) : PMF Bool :=
  (p i (callbackInput markedRoot i).1 (callbackInput markedRoot i).2).map
    fun a => a.transmission.isSome

def probability (p : Player → app.Policy) (i : Player) : Set.Icc (0 : ℝ) 1 :=
  ⟨(rowBits p i true).toReal, ENNReal.toReal_nonneg, pmf_toReal_apply_le_one _ _⟩

private theorem represented (p : Player → app.Policy) (i : Player) :
    lottery (probability p i) = rowBits p i := by
  ext b
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  rw [lottery, mix_apply_toReal]
  have sum := pmf_weight_tsum_one (rowBits p i)
  rw [tsum_fintype, Fintype.sum_bool] at sum
  cases b <;> simp [PMF.pure_apply, probability]; linarith

/-- For arbitrary physical callbacks, the four authenticated send bits have
the exact product law of the four rows at the marked continuation. -/
theorem marked_bits_law (p : Player → app.Policy) :
    (app.runRounds builder p 4 markedRoot).map sentBits = choices (probability p) := by
  rw [marked_rounds, choices]
  simp only [represented, rowBits, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    sentBits_responses]

private theorem gain_update (p : Player → ℝ) (i : Player) (r : ℝ) :
    gain (Function.update p i r) i = gain p i := by
  cases i <;> simp [gain]

def fixedBit (i : Player) (send : Bool) : app.Policy :=
  fun _ _ => PMF.pure (if send then ⟨some (mark i)⟩ else ⟨none⟩)

/-- The alternatives in the pure comparisons are legal at every raw decision history. -/
theorem fixedBit_allowed (i : Player) (send : Bool) (past : List app.PlayerEntry)
    (view : app.PlayerView) (a : app.Action) (positive : a ∈ (fixedBit i send past view).support) :
    a ∈ raw.actions i past view := by
  cases send with
  | true =>
    simpa [fixedBit] using (PMF.mem_support_pure_iff ..).mp positive ▸ mark_allowed i past view
  | false =>
    have eq : a = ⟨none⟩ := (PMF.mem_support_pure_iff ..).mp positive
    rw [eq]
    unfold raw MessageBounds.rawMenu
    rw [ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    trivial

def continuationScore (p : Player → app.Policy) (i : Player) : ℝ :=
  expect ((app.runRounds builder p 4 markedRoot).map sentBits) (fun b => (score b i : ℝ))

theorem probability_update (p : Player → app.Policy) (i : Player) (b : Bool) :
    (fun j => (probability (Function.update p i (fixedBit i b)) j).val) =
      Function.update (fun j => (probability p j).val) i (if b then 1 else 0) := by
  funext j
  by_cases eq : j = i
  · subst j
    cases b <;> simp only [probability, rowBits, Function.update_self, fixedBit,
      Bool.false_eq_true, ite_false, ite_true, PMF.pure_map] <;> simp
  · simp [probability, rowBits, Function.update_of_ne eq]

/-- Best responses to just the eight legal pure switches after the marked prefix
already force irrational physical transmission probabilities. -/
theorem send_rates_of_native_comparisons (p : Player → app.Policy)
    (best : ∀ i b, continuationScore (Function.update p i (fixedBit i b)) i ≤
      continuationScore p i) :
    (probability p first).val = (probability p second).val ∧
    2 * (probability p first).val ^ 2 = 1 ∧ Irrational (probability p first).val := by
  have switch (i : Player) (b : Bool) :
      (if b then 1 else 0) * gain (fun j => (probability p j).val) i ≤
        (probability p i).val * gain (fun j => (probability p j).val) i := by
    have bound := best i b
    simp only [continuationScore, marked_bits_law, score_mean] at bound
    have row := probability_update p i b
    have at_i := congrFun row i
    simp only [Function.update_self] at at_i
    simpa only [row, at_i, gain_update] using bound
  exact irrational_of_pure_comparisons _ (fun i => (probability p i).property)
    (fun i => by simpa using switch i false) (fun i => by simpa using switch i true)

end Vegas.Examples.OffPathAudit
