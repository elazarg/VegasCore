module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Weights

@[expose] public section

/-! # Values with a late turn

In the limit nothing is delayed. A late success is worth as much as a timely
one, a failure pays the owner its exit payoff, and the value of any other state
is the one of the smaller game as long as changed play after a failure cannot
be reached from it.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

variable (L) in
/-- The limit of delayed tables when the delayed share vanishes: an owner that
acts surely on time also acts at the second turn, and any other owner stays
silent there. -/
structure Settles (table limit : G.Table) : Prop where
  legal : G.Legal table
  legal_limit : G.Legal limit
  silent : ∀ record, table L.wait record = PMF.pure L.pass
  turn : limit L.turn = table L.turn
  wait_act : ∀ record, L.pass ∉ (table L.turn record).support →
    limit L.wait record = table L.turn record
  wait_pass : ∀ record, L.pass ∈ (table L.turn record).support →
    limit L.wait record = PMF.pure L.pass
  elsewhere : ∀ node, ¬ L.Failed node → node ≠ L.turn → node ≠ L.wait →
    limit node = table (L.base node)

variable {table limit : G.Table}

/-- After a failure the owner has its exit payoff, whatever the others do. -/
theorem value_failed (legal : G.Legal table) {f : G.State → ℝ}
    (exits : ∀ node, L.Failed node → G.Leaf node → ∀ records,
      f (node, records) = L.exit (records L.owner)) (node : G.Node) :
    L.Failed node → ∀ records, G.value table f (node, records) = L.exit (records L.owner) := by
  refine children_induction G (motive := fun node => L.Failed node → ∀ records,
    G.value table f (node, records) = L.exit (records L.owner)) (fun node ih failed records => ?_)
    node
  by_cases stopped : G.Leaf node
  · rw [value_leaf table f stopped, exits node failed stopped]
  · rw [value_step legal f stopped]
    refine (expect_congr_on_support fun action used =>
      (expect_congr_on_support fun child reached => ?_).trans
        (expect_constant _ (L.exit (records L.owner)))).trans (expect_constant _ _)
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) (legal _ _ _ used) reached
    have failed' : L.Failed child.1 := by
      unfold Failed
      rw [failed.child entered parent]
      exact failed
    refine (ih child.1 entered parent failed' _).trans ?_
    exact congrArg L.exit (Function.update_of_ne (Ne.symm (L.owner_out failed stopped)) _ _)

/-- Play after a visible silence has the same value under tables that agree
there. -/
theorem value_silent (legal : G.Legal table) (legal' : G.Legal limit) (f : G.State → ℝ)
    (same : ∀ node, L.place node = .silent → limit node = table node) (node : G.Node) :
    L.place node = .silent → ∀ records,
      G.value limit f (node, records) = G.value table f (node, records) := by
  refine children_induction G (motive := fun node => L.place node = .silent → ∀ records,
    G.value limit f (node, records) = G.value table f (node, records))
    (fun node ih silent records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf _ f stopped, value_leaf _ f stopped]
  · rw [value_step legal f stopped, value_step legal' f stopped, same node silent]
    refine expect_congr_on_support fun action used => expect_congr_on_support
      fun child reached => ?_
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) (legal _ _ _ used) reached
    exact ih child.1 entered parent
      ((Failed.child (.inl silent) entered parent).trans silent) _

/-- A late success is worth as much as a timely one. -/
theorem value_late (settles : L.Settles table limit) {f : G.State → ℝ}
    (forgets : ∀ node, L.place node = .late → G.Leaf node → ∀ records,
      f (L.base node, records) = f (node, records)) (node : G.Node) :
    L.place node = .late → ∀ records,
      G.value limit f (node, records) = G.value table f (L.base node, records) := by
  refine children_induction G (motive := fun node => L.place node = .late → ∀ records,
    G.value limit f (node, records) = G.value table f (L.base node, records))
    (fun node ih late records => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf _ f stopped, value_leaf _ f (state := (L.base node, records))
      ((L.leaf_base late).mpr stopped), forgets node late stopped]
  · have running : ¬ G.Leaf (L.base node) := fun leaf => stopped ((L.leaf_base late).mp leaf)
    have notWait : node ≠ L.wait := fun same => by simp [same, L.place_wait] at late
    have notTurn : node ≠ L.turn := fun same => by simp [same, place_turn] at late
    have alive : ¬ L.Failed node := by simp [Failed, late]
    rw [value_step settles.legal_limit f stopped,
      value_step settles.legal f (state := (L.base node, records)) running,
      settles.elsewhere node alive notTurn notWait]
    simp only [L.mover_base late]
    refine expect_congr_on_support fun action used => ?_
    have offered := settles.legal _ _ _ used
    rw [L.menu_base late] at offered
    rw [← L.move_base late stopped offered, expect_map]
    refine expect_congr_on_support fun child reached => ?_
    obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) offered reached
    have := ih child.1 entered parent ((place_step entered parent notWait).trans late)
      (G.next (node, records) child).2
    refine this.trans ?_
    simp only [next, Function.comp_apply, Prod.map, id, L.mover_base late]

/-- Silence at the second turn leads to the node after silence. -/
theorem value_wait (legal : G.Legal table) (f : G.State → ℝ) {records : G.Player → G.Record}
    (silent : table L.wait (records L.owner) = PMF.pure L.pass) :
    G.value table f (L.wait, records) = G.value table f
      (L.silence, Function.update records L.owner (L.quiet (records L.owner))) := by
  rw [value_step legal f (state := (L.wait, records)) wait_running]
  simp only [L.mover_wait]
  change expect (table L.wait (records L.owner)) _ = _
  rw [silent, expect_pure]
  change expect (G.move L.wait (records L.owner) L.pass) _ = _
  rw [L.move_silent, expect_pure]
  simp only [next, L.mover_wait, owner]

/-- Values before the second turn. `good` marks the owner's records from which
changed play after silence is not reached. -/
theorem value_plain (settles : L.Settles table limit) (f : G.State → ℝ)
    (good : G.Node → G.Record → Prop)
    (others : ∀ child, child ≠ G.root → G.mover (G.parent child) ≠ L.owner → ∀ record,
      good (G.parent child) record → good child record)
    (own : ∀ node record action child, ¬ G.Leaf node → G.mover node = L.owner →
      action ∈ (table node record).support → child ∈ (G.move node record action).support →
        good node record → good child.1 child.2)
    (silence : ∀ record, good L.turn record → L.pass ∈ (table L.turn record).support →
      ∀ records, G.value limit f (L.silence, records) = G.value table f (L.silence, records))
    (node : G.Node) :
    L.place node = .plain → node ≠ L.wait → ∀ records, good node (records L.owner) →
      G.value limit f (node, records) = G.value table f (node, records) := by
  refine children_induction G (motive := fun node => L.place node = .plain → node ≠ L.wait →
    ∀ records, good node (records L.owner) →
      G.value limit f (node, records) = G.value table f (node, records))
    (fun node ih plain notWait records fine => ?_) node
  by_cases stopped : G.Leaf node
  · rw [value_leaf _ f stopped, value_leaf _ f stopped]
  have alive : ¬ L.Failed node := by simp [Failed, plain]
  have same : limit node = table node := by
    by_cases first : node = L.turn
    · rw [first, settles.turn]
    · rw [settles.elsewhere node alive first notWait, L.base_eq (by simp [plain])]
  rw [value_step settles.legal f stopped, value_step settles.legal_limit f stopped, same]
  refine expect_congr_on_support fun action used => expect_congr_on_support
    fun child reached => ?_
  have offered := settles.legal _ _ _ used
  obtain ⟨entered, parent⟩ := G.enters (running_iff.mp stopped) offered reached
  have fine' : good child.1 ((G.next (node, records) child).2 L.owner) := by
    simp only [next]
    by_cases acts : G.mover node = L.owner
    · rw [acts, Function.update_self]
      rw [acts] at used reached
      exact own node _ action child stopped acts used reached fine
    · rw [Function.update_of_ne (Ne.symm acts)]
      exact others child.1 entered (parent ▸ acts) _ (parent ▸ fine)
  by_cases second : child.1 = L.wait
  · have first : node = L.turn := by rw [← parent, second, L.parent_wait]
    subst first
    obtain ⟨record, passes⟩ := pass_of_wait offered (next := child.2) (by
      rwa [show (L.wait, child.2) = child from Prod.ext second.symm rfl])
    subst passes
    have unchanged : G.next (L.turn, records) child = (L.wait, records) := by
      refine Prod.ext second ?_
      simp only [next, ← record, Function.update_eq_self]
    rw [unchanged, value_wait settles.legal f (settles.silent _),
      value_wait settles.legal_limit f (settles.wait_pass _ used)]
    exact silence _ fine used _
  · exact ih child.1 entered parent ((place_step entered parent notWait).trans plain) second _ fine'

end LateTurn

end RecordGame

end Vegas
