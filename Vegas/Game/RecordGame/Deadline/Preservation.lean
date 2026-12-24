module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadline.LateTurns

@[expose] public section

/-! # Allowing late actions everywhere preserves equilibrium results

In a deadline game, every law of results of a sequential equilibrium without
late actions is also the law of a sequential equilibrium with them
(`Vegas.DeadlineGame.results_subset`).

The proof opens the second turns one at a time, those of earlier events first.
While later events still forbid late actions, play after a late success is a
copy of play after a timely one, so each opening adds a single late turn.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

/-- The laws over final states of the sequential equilibria of a game. -/
def RecordGame.Results (G : RecordGame) (payoff : G.Player → G.State → ℝ) : Set (PMF G.State) :=
  {law | ∃ assessment : G.model.BehavioralAssessment,
    G.IsEquilibrium payoff assessment ∧ G.outcome assessment.strategy = law}

/-- Every record game has a sequential equilibrium. -/
theorem RecordGame.results_nonempty (G : RecordGame) (payoff : G.Player → G.State → ℝ) :
    (G.Results payoff).Nonempty := by
  obtain ⟨assessment, _, _, _, _, equilibrium, -⟩ := G.exists_equilibrium payoff Set.univ
    (tables := fun _ => G.spread) (table := G.spread) (fun _ => G.spread_full)
    (fun _ _ _ => tendsto_const_nhds)
    (fun _ _ _ _ _ _ _ node inside => absurd (Set.mem_univ node) inside)
  exact ⟨_, assessment, equilibrium, rfl⟩

private theorem RecordGame.results_congr {G H : RecordGame} {payoff : G.Player → G.State → ℝ}
    {payoff' : H.Player → H.State → ℝ} (same : G = H) (payoffs : HEq payoff payoff') :
    HEq (G.Results payoff) (H.Results payoff') := by
  subst same
  cases payoffs
  rfl

/-- Adding a late turn keeps every equilibrium result. -/
theorem RecordGame.LateTurn.results_subset {G : RecordGame} {payoff : G.Player → G.State → ℝ}
    (L : G.LateTurn payoff) : L.timely.Results payoff ⊆ G.Results payoff := by
  rintro _ ⟨assessment, equilibrium, rfl⟩
  obtain ⟨assessment', equilibrium', same⟩ := L.exists_same_outcome equilibrium
  exact ⟨assessment', equilibrium', same⟩

namespace DeadlineGame

variable (D : DeadlineGame)

/-- The laws of results when the closed nodes lack the option to wait, or to act
late. -/
def results (closed : Set D.Node) : Set (PMF (D.Node × (D.Player → D.Record))) :=
  (D.game closed).Results D.utility

variable {D}

/-- Forbidding late actions at one more second turn closes its node. -/
theorem forbid_game {closed : Set D.Node} {node : D.Node} (waits : waiting node.1 = true)
    (offered : ∀ record, none ∈ (D.game closed).menu node record) :
    (D.game closed).forbid node none offered = D.game (insert node closed) := by
  have menus : (fun other record => if other = node then {none} else offers closed other record) =
      offers (insert node closed) := by
    funext other record
    ext choice
    by_cases here : other = node
    · rw [ite_eq_left here, here]
      cases choice with
      | none => exact iff_of_true rfl (pass_mem.mpr (.inl waits))
      | some action =>
          exact iff_of_false (by simp) fun offered =>
            (act_mem.mp offered).2 waits (Set.mem_insert _ _)
    · rw [ite_eq_right here]
      cases choice with
      | none => simp only [pass_mem, Set.mem_insert_iff, here, false_or]
      | some action => simp only [act_mem, Set.mem_insert_iff, here, false_or]
  simp only [RecordGame.forbid, RecordGame.restrict, game, menus]

/-- Second turns can be opened at the earliest closed event. -/
theorem results_insert {closed : Set D.Node} {node : D.Node} (waits : waiting node.1 = true)
    (second : ∀ other ∈ closed, waiting other.1 = true) (isOpen : node ∉ closed)
    (later : ∀ other : D.Node, waiting other.1 = true →
      (past node.1).length < (past other.1).length → other ∈ closed) :
    D.results (insert node closed) ⊆ D.results closed := by
  obtain ⟨trail, valid⟩ := node
  match trail, valid, waits, isOpen, later with
  | .wait :: start, valid, waits, isOpen, later =>
      have step := (lateTurn valid closed second isOpen later).results_subset
      have same : D.results (insert ⟨.wait :: start, valid⟩ closed) =
          (lateTurn valid closed second isOpen later).timely.Results D.utility :=
        eq_of_heq (RecordGame.results_congr (G := D.game _)
          (H := (lateTurn valid closed second isOpen later).timely)
          (forbid_game waits fun _ => pass_mem.mpr (.inl waits)).symm HEq.rfl)
      exact same.trans_subset step

/-- A set of second turns that contains all those of later events. -/
def Upward (closed : Set D.Node) : Prop :=
  ∀ node ∈ closed, ∀ other : D.Node, waiting other.1 = true →
    (past node.1).length < (past other.1).length → other ∈ closed

/-- **Late actions keep equilibrium results.** Suppose late actions are
forbidden at some second turns, and at all those of later events. Allowing them
everywhere keeps the law of results of every sequential equilibrium. -/
theorem results_open {closed : Set D.Node} (waits : ∀ node ∈ closed, waiting node.1 = true)
    (upward : Upward closed) : D.results closed ⊆ D.results ∅ := by
  classical
  induction size : closed.ncard using Nat.strong_induction_on generalizing closed with
  | _ total ih =>
  rcases closed.eq_empty_or_nonempty with rfl | nonempty
  · exact subset_rfl
  obtain ⟨node, member, least⟩ := Set.exists_min_image closed
    (fun node => (past node.1).length) closed.toFinite nonempty
  have smaller : (closed \ {node}).ncard < total := size ▸
    Set.ncard_sdiff_singleton_lt_of_mem member
  have step := results_insert (closed := closed \ {node}) (waits node member)
    (fun other inside => waits other inside.1) (fun inside => inside.2 rfl)
    fun other waited after =>
      ⟨upward node member other waited after, fun same => by
        rw [Set.mem_singleton_iff.mp same] at after
        exact lt_irrefl _ after⟩
  rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem member] at step
  refine step.trans (ih _ smaller (fun other inside => waits other inside.1) ?_ rfl)
  intro first inside other waited after
  refine ⟨upward first inside.1 other waited after, fun same => ?_⟩
  rw [Set.mem_singleton_iff.mp same] at after
  exact absurd (least first inside.1) (not_le.mpr after)

variable (D)

/-- The nodes at which an owner has waited. -/
def second : Set D.Node := {node | waiting node.1 = true}

/-- Every law of results of a sequential equilibrium of the game without late
actions is one of the game with late actions at every deadline. -/
theorem results_subset : D.results D.second ⊆ D.results ∅ :=
  results_open (fun _ waits => waits) fun _ _ _ waits _ => waits

end DeadlineGame

end Vegas
