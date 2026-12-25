module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Values

@[expose] public section

/-! # The results of a delivered game

If nothing is late, and the players send at their first chance, then play stays regular
(`GameTheory.Protocol.InformationModel.Delivery.Laws.placed_of_mem`), and everything that can be
read from the final history of the program has the law that it has in the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.terminal_map`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability

variable {ι : Type*} [DecidableEq ι] {T E : ExecutionProtocol ι} [T.FiniteMovers]
  [E.FiniteMovers] {M : InformationModel T} {N : InformationModel E} {D : Delivery M N}
  {profile : (i : ι) → N.BehavioralPolicy i} {program : (i : ι) → M.BehavioralPolicy i}
  {lottery : D.Key → PMF (Option D.Way)}

/-- **Punctual play stays regular**: everything that it reaches stands at a history of the
program, and what is late there is omitted. -/
theorem Laws.placed_of_mem (laws : D.Laws) (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.Settled program none x d) {n : ℕ} {later : E.History}
    (member : later ∈ (N.runBehavioralFrom profile n h).support) :
    ∃ y r, D.place later = some (y, r) ∧ D.Settled program none y r := by
  induction n generalizing later with
  | zero =>
      cases (PMF.mem_support_pure_iff _ _).mp member
      exact ⟨x, d, placed, punctual⟩
  | succ n ih =>
      rw [N.runBehavioralFrom_add, PMF.mem_support_bind_iff] at member
      obtain ⟨before, reached, member⟩ := member
      obtain ⟨y, r, here, settled⟩ := ih reached
      by_cases over : E.terminal before.state
      · rw [N.runBehavioralFrom_of_terminal _ _ over, PMF.mem_support_pure_iff] at member
        exact member ▸ ⟨y, r, here, settled⟩
      have moved : D.place later ∈ (D.move program lottery y r).support :=
        laws.step plays here over ▸ (PMF.mem_support_map_iff _ _ _).mpr ⟨later, member, rfl⟩
      cases found : D.place later with
      | some place =>
          exact ⟨place.1, place.2, rfl, laws.settled_step prompt here over settled (found ▸ moved)⟩
      | none =>
          obtain ⟨possible, none'⟩ := laws.fails_of_settled here over settled (found ▸ moved)
          obtain ⟨_, _, ⟨_, late⟩, _⟩ := laws.fails possible
          cases none'.symm.trans late

open Classical in
private theorem expect_atom {α β : Type*} (law : PMF β) (read : β → α) (a : α) :
    expect law (fun b => if a = read b then (1 : ℝ) else 0) = (law.map read a).toReal := by
  rw [show (fun b => if a = read b then (1 : ℝ) else 0) =
    (fun value => if a = value then 1 else 0) ∘ read from rfl, ← expect_map, expect_ite_eq, mul_one]

variable [Finite E.History]

/-- Punctual play ends in regular histories. -/
theorem Laws.terminal_placed (laws : D.Laws) (ends : E.WellFoundedHistories)
    (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {final : E.History}
    (member : final ∈ (N.runBehavioralTerminalFrom ends profile h).support) :
    ∃ y r, D.place final = some (y, r) := by
  obtain ⟨bound, _, bounded⟩ := E.exists_pos_boundedHorizon
  rw [N.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded ends bounded] at member
  obtain ⟨y, r, here, _⟩ := laws.placed_of_mem plays prompt placed (.inl punctual) member
  exact ⟨y, r, here⟩

/-- **What is read at the end of punctual play has the program's law**, if it can be read
from the history of the program. -/
theorem Laws.terminal_map [Finite T.History] (laws : D.Laws) (ends : T.WellFoundedHistories)
    (ends' : E.WellFoundedHistories) (plays : D.Plays profile program lottery)
    (prompt : ∀ key way, D.prompt key = some way → lottery key = PMF.pure (some way))
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (punctual : D.late d = none) {α : Type*} {read : E.History → α} {read' : T.History → α}
    (agree : ∀ {final y r}, D.place final = some (y, r) → E.terminal final.state →
      read final = read' y) :
    (N.runBehavioralTerminalFrom ends' profile h).map read =
      (M.runBehavioralTerminalFrom ends program x).map read' := by
  classical
  obtain ⟨arrival, _, onTime, values⟩ := laws.exists_arrival ends' ends plays prompt
  ext a
  have reads : D.Reads none (fun y => if a = read' y then 1 else 0)
      (fun h => if a = read h then 1 else 0) 0 :=
    { pays := fun placed over => by rw [agree placed over]
      drops := fun possible none' => by
        obtain ⟨_, ⟨_, late⟩, _⟩ := laws.drops possible
        cases none'.symm.trans late
      fails := fun _ possible none' => by
        obtain ⟨_, _, ⟨_, late⟩, _⟩ := laws.fails possible
        cases none'.symm.trans late }
  have same := values reads h x d placed (.inl punctual)
  have loud : ¬ D.Silent program x d := fun silent => by
    obtain ⟨_, _, late, _⟩ := silent.exists_omission
    cases punctual.symm.trans late
  rw [worth_of_not_silent loud, onTime d punctual, zero_add, one_mul, sub_zero, programValue,
    expect_atom, expect_atom] at same
  exact (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp same

end GameTheory.Protocol.InformationModel.Delivery
