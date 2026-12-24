module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Deadline.Preservation
public import Vegas.Game.RecordGame.Exit

@[expose] public section

/-! # Allowing players to withhold

At the top of the tower every owner has to act. The next game lets an owner wait
at a deadline, but then it can only stay silent and fail. An equilibrium keeps
its decisions and beliefs if nobody prefers to fail, by
`Vegas.RecordGame.Exit.exists_same_play` applied to `Vegas.DeadlineGame.withholding`.

In a deterrent game, failing pays at most what any complete play pays. Then
nobody prefers to fail, and together with the late-message step every
equilibrium result of the top game is one of the game with all options
(`Vegas.DeadlineGame.Deterrent.results_subset`).
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Math.Probability

namespace DeadlineGame

variable {D : DeadlineGame}

/-! ## Payoffs after a failure -/

theorem bystander_not_out {trail : D.Trail} (valid : Valid trail) :
    D.bystander ∉ out (past trail) := by
  induction trail with
  | nil => exact Finset.notMem_empty _
  | cons step trail ih =>
      have before := ih valid.tail
      cases step with
      | failed residue =>
          match trail, valid.2 with
          | .wait :: start, _ =>
              have timed : D.timed (past (.wait :: start)) := valid.1.2.2
              intro inside
              rcases Finset.mem_insert.mp inside with same | inside
              · rw [ite_eq_right timed.1] at same
                exact timed.2.1 same.symm
              · exact before inside
      | sent signal => exact before
      | wait => exact before
      | late signal => exact before

/-- A player that is out does not move again. -/
theorem owner_ne_of_out {trail : D.Trail} (valid : Valid trail) {who : D.Player}
    (gone : who ∈ out (past trail)) : D.owner (past trail) ≠ who := by
  unfold owner
  split_ifs with skipped
  · exact fun same => bystander_not_out valid (same ▸ gone)
  · exact fun same => skipped (same ▸ gone)

theorem out_extend (node : D.Node) (step : Step D.Signal D.Residue) :
    out (past node.1) ⊆ out (past (extend node step).1) := by
  unfold extend
  split_ifs
  · cases step with
    | failed residue => exact Finset.subset_insert _ _
    | sent signal => exact subset_rfl
    | wait => exact subset_rfl
    | late signal => exact subset_rfl
  · exact subset_rfl

theorem out_move {closed : Set D.Node} {node : D.Node} {record : D.Record}
    {choice : Option D.Action} {child : D.Node × D.Record}
    (room : (past node.1).length < D.length) (offered : choice ∈ offers closed node record)
    (reached : child ∈ (move node record choice).support) :
    out (past node.1) ⊆ out (past child.1.1) := by
  rcases move_cases room offered reached with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ <;>
  exact out_extend _ _

theorem value_out {closed : Set D.Node} {table : (D.game closed).Table}
    (legal : (D.game closed).Legal table) (who : D.Player) (node : D.Node) :
    who ∈ out (past node.1) → ∀ records : D.Player → D.Record,
      (D.game closed).value table (D.utility who) (node, records) =
        D.exit who (records who).1 := by
  refine RecordGame.children_induction (D.game closed) (motive := fun node : D.Node =>
    who ∈ out (past node.1) → ∀ records : D.Player → D.Record,
      (D.game closed).value table (D.utility who) (node, records) = D.exit who (records who).1)
    (fun node ih gone records => ?_) node
  by_cases stopped : (D.game closed).Leaf node
  · rw [RecordGame.value_leaf _ _ stopped]
    exact ite_eq_left gone
  · rw [RecordGame.value_step legal _ stopped]
    have room := not_not.mp (leaf_iff.not.mp stopped)
    refine (expect_congr_on_support fun action used =>
      (expect_congr_on_support fun child reached => ?_).trans (expect_constant _ _)).trans
        (expect_constant _ _)
    have offered := legal _ _ _ used
    obtain ⟨entered, parent⟩ := move_child room offered reached
    refine (ih child.1 entered parent (out_move room offered reached gone) _).trans ?_
    exact congrArg (fun record : D.Record => D.exit who record.1)
      (Function.update_of_ne (owner_ne_of_out node.2 gone).symm _ _)

/-! ## The step -/

/-- Without a second chance, waiting is worth the exit payoff. -/
theorem value_waited {table : (D.game D.second).Table} (legal : (D.game D.second).Legal table)
    {node : D.Node} (valid : Valid (.wait :: node.1)) (records : D.Player → D.Record) :
    (D.game D.second).value table (D.utility (D.owner (past node.1)))
        ((⟨_, valid⟩ : D.Node), records) =
      D.exit (D.owner (past node.1)) (records (D.owner (past node.1))).1 := by
  have running : ¬ (D.game D.second).Leaf ⟨_, valid⟩ :=
    leaf_iff.not.mpr (not_not.mpr valid.2.2.2.2.2)
  have failed : Valid (.failed none :: .wait :: node.1) := ⟨valid, rfl⟩
  rw [RecordGame.value_step legal _ (state := ((⟨_, valid⟩ : D.Node), records)) running]
  refine (expect_congr_on_support fun choice used => ?_).trans (expect_constant _ _)
  have offered := legal _ _ _ used
  cases choice with
  | some action => exact absurd rfl ((act_mem.mp offered).2 rfl)
  | none =>
      change expect (PMF.pure _) _ = _
      rw [expect_pure]
      refine (value_out legal _ (extend ⟨_, valid⟩ (.failed none)) ?_ _).trans ?_
      · rw [extend_val failed]
        exact Finset.mem_insert_self _ _
      · change D.exit _ (Function.update records (D.owner (past node.1))
          (note (records _) _) _).1 = _
        rw [Function.update_self]
        unfold note
        split_ifs
        · exact exit_quiet _ _
        · rfl

theorem waiting_mem {trail : D.Trail} (waits : waiting trail = true) : Step.wait ∈ trail := by
  match trail, waits with
  | .wait :: _, _ => exact List.mem_cons_self

theorem mem_extend {node : D.Node} {step : Step D.Signal D.Residue}
    (inside : Step.wait ∈ node.1) : Step.wait ∈ (extend node step).1 := by
  unfold extend
  split_ifs
  · exact List.mem_cons_of_mem _ inside
  · exact inside

variable (D) in
/-- Waiting without a second chance is a way to leave. -/
def withholding : (D.game D.second).Exit D.utility where
  door := {node | Valid (.wait :: node.1) ∧ Step.wait ∉ node.1}
  pass := none
  gone := {node | Step.wait ∈ node.1}
  leave node record := D.exit (D.owner (past node.1)) record.1
  duties := offers Set.univ
  duties_sub node record choice offered := by
    cases choice with
    | none => exact pass_mem.mpr ((pass_mem.mp offered).imp_right fun waits =>
        absurd (Set.mem_univ _) waits.2)
    | some action => exact act_mem.mpr ((act_mem.mp offered).imp_right fun late waits =>
        absurd (Set.mem_univ _) (late waits))
  duties_nonempty := (D.game Set.univ).menu_nonempty
  duties_door := by
    rintro node ⟨valid, _⟩ record
    ext choice
    cases choice with
    | none => simp [pass_mem, valid.2.1]
    | some action => simp [act_mem, valid.2.1]
  duties_other := by
    intro node closed here record
    have moves : waiting node.1 = false := by
      by_contra waits
      exact here (waiting_mem (Bool.not_eq_false _ ▸ waits))
    ext choice
    cases choice with
    | none =>
        refine iff_of_false (by simp [pass_mem, moves]) fun offered => ?_
        exact closed ⟨⟨node.2, moves, ((pass_mem.mp offered).resolve_left (by simp [moves])).1⟩,
          here⟩
    | some action => simp [act_mem, moves]
  root_here := List.not_mem_nil
  door_here := And.right
  door_running := fun ⟨valid, _⟩ => leaf_iff.not.mpr (not_not.mpr valid.2.2.2.2.2)
  pass_offered := fun {node} ⟨valid, here⟩ _ => pass_mem.mpr (.inr ⟨valid.2.2, fun waits =>
    here (waiting_mem waits)⟩)
  gone_child {node} _ left := List.mem_of_mem_tail left
  passes := by
    rintro node record child ⟨valid, _⟩ reached
    simp only [move, valid.2.1, Bool.false_eq_true, ite_false, PMF.mem_support_pure_iff] at reached
    subst reached
    change _ ∈ (extend node .wait).1
    rw [extend_val valid]
    exact List.mem_cons_self
  stays := by
    intro node record choice child here running offered reached
    have moves : waiting node.1 = false := by
      by_contra waits
      exact here (waiting_mem (Bool.not_eq_false _ ▸ waits))
    have room := not_not.mp (leaf_iff.not.mp running)
    rcases move_cases room offered reached with ⟨waits, _⟩ | ⟨_, rfl, _⟩ | ⟨waits, _⟩ |
      ⟨waits, _⟩ | ⟨_, action, signal, learned, _, valid, rfl⟩
    · exact absurd (moves.symm.trans waits) Bool.false_ne_true
    · exact absurd offered (by simp [pass_mem, moves])
    · exact absurd (moves.symm.trans waits) Bool.false_ne_true
    · exact absurd (moves.symm.trans waits) Bool.false_ne_true
    · change _ ∉ (extend node (.sent signal)).1
      rw [extend_val valid]
      simpa using here
  pays := by
    rintro node table records child ⟨valid, _⟩ legal reached
    simp only [move, valid.2.1, Bool.false_eq_true, ite_false, PMF.mem_support_pure_iff] at reached
    subst reached
    have state : (D.game D.second).next (node, records)
        (extend node .wait, records (D.owner (past node.1))) =
          ((⟨_, valid⟩ : D.Node), records) :=
      Prod.ext (Subtype.ext (extend_val valid)) (Function.update_eq_self _ _)
    exact (congrArg _ state).trans (value_waited legal valid records)

/-- The game without the option to wait is the game with all nodes closed. -/
theorem withholding_obliged : D.withholding.obliged = D.game Set.univ := rfl

/-- **Withholding keeps equilibrium results** if at none of its information sets
an owner prefers to fail. -/
theorem results_withhold_of_content {assessment : (D.game Set.univ).model.BehavioralAssessment}
    (equilibrium : (D.game Set.univ).IsEquilibrium D.utility assessment)
    (content : ∀ (who : D.Player) (site : (D.game Set.univ).model.InformationSite who),
      Valid (.wait :: site.1.1.1) → D.exit who site.1.2.1 ≤
        (D.game Set.univ).worth D.utility assessment site) :
    (D.game Set.univ).outcome assessment.strategy ∈ D.results D.second := by
  obtain ⟨assessment', equilibrium', same, -⟩ := D.withholding.exists_same_play equilibrium
    fun who site door => by
      have acts : D.owner (past site.1.1.1) = who := (RecordGame.site_acts site).2
      exact (congrArg (D.exit · site.1.2.1) acts).trans_le (content who site door.1)
  exact ⟨assessment', equilibrium', same⟩

/-! ## Deterrent games -/

variable (D) in
/-- A player that completed the actions in `log` gets at most as much by failing
now as by any way to finish the game in which nobody fails. -/
def Deterrent : Prop :=
  ∀ (who : D.Player) (log : D.Log) (past : D.Past) (logs : D.Player → D.Log),
    who ≠ D.bystander → out past = ∅ → past.length = D.length → log <:+ logs who →
      D.exit who log ≤ D.pay who past logs

theorem suffix_note (record : D.Record) (fact : Fact D.Action D.Private) :
    record.1 <:+ (note record fact).1 := by
  unfold note
  split_ifs
  · exact List.suffix_cons _ _
  · exact List.suffix_rfl

theorem out_eq_empty {trail : D.Trail} (valid : Valid trail) (here : Step.wait ∉ trail) :
    out (past trail) = ∅ := by
  induction trail with
  | nil => rfl
  | cons step trail ih =>
      have before := ih valid.tail fun inside => here (List.mem_cons_of_mem _ inside)
      cases step with
      | sent signal => exact before
      | wait => exact before
      | late signal => exact before
      | failed residue => exact absurd (List.mem_cons_of_mem _ (waiting_mem valid.2)) here

theorem Deterrent.exit_le_value (deterrent : D.Deterrent) {table : (D.game D.second).Table}
    (legal : D.withholding.obliged.Legal table) {who : D.Player} (plays : who ≠ D.bystander)
    (log : D.Log) (node : D.Node) : Step.wait ∉ node.1 → ∀ records : D.Player → D.Record,
      log <:+ (records who).1 →
        D.exit who log ≤ (D.game D.second).value table (D.utility who) (node, records) := by
  have legal' := RecordGame.legal_of_restrict (G := D.game D.second)
    (sub := D.withholding.duties_sub) (nonempty := D.withholding.duties_nonempty) legal
  refine RecordGame.children_induction (D.game D.second) (motive := fun node : D.Node =>
    Step.wait ∉ node.1 → ∀ records : D.Player → D.Record, log <:+ (records who).1 →
      D.exit who log ≤ (D.game D.second).value table (D.utility who) (node, records))
    (fun node ih here records earlier => ?_) node
  by_cases stopped : (D.game D.second).Leaf node
  · rw [RecordGame.value_leaf _ _ stopped]
    have none := out_eq_empty node.2 here
    refine (deterrent who log (past node.1) (fun other => (records other).1) plays none
      (le_antisymm (Valid.bound node.2).1 (not_lt.mp (leaf_iff.mp stopped))) earlier).trans_eq ?_
    exact (ite_eq_right (by rw [none]; exact Finset.notMem_empty _)).symm
  · rw [RecordGame.value_step legal' _ stopped]
    refine (expect_constant _ _).symm.trans_le (expect_mono (fun choice used =>
      (expect_constant _ _).symm.trans_le (expect_mono (fun child reached => ?_)
        (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _)))
      (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _))
    have duty := legal _ _ _ used
    have offered := D.withholding.duties_sub _ _ duty
    have room := not_not.mp (leaf_iff.not.mp stopped)
    obtain ⟨entered, parent⟩ := move_child room offered reached
    refine ih child.1 entered parent (D.withholding.stays here stopped duty reached) _
      (earlier.trans ?_)
    by_cases acts : who = D.owner (past node.1)
    · subst acts
      change _ <:+ (Function.update records _ child.2 _).1
      rw [Function.update_self]
      rcases move_cases room offered reached with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ |
        ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · exact suffix_note _ _
      · exact List.suffix_rfl
      all_goals exact suffix_note _ _
    · change _ <:+ (Function.update records _ child.2 _).1
      rw [Function.update_of_ne acts]

/-- In a deterrent game withholding keeps equilibrium results. -/
theorem Deterrent.results_withhold (deterrent : D.Deterrent) :
    D.results Set.univ ⊆ D.results D.second := by
  rintro _ ⟨assessment, equilibrium, rfl⟩
  obtain ⟨assessment', equilibrium', same, -⟩ := D.withholding.exists_same_play equilibrium
    (D.withholding.leave_le_worth equilibrium fun node door table legal records =>
      deterrent.exit_le_value legal (by
        rw [owner_timed door.1.2.2]
        exact door.1.2.2.2.1) _ node door.2 records List.suffix_rfl)
  exact ⟨assessment', equilibrium', same⟩

/-- **Two steps of the tower.** In a deterrent game, every law of results of a
sequential equilibrium in which everyone has to act is one of the game in which
players may withhold, wait and act late. -/
theorem Deterrent.results_subset (deterrent : D.Deterrent) :
    D.results Set.univ ⊆ D.results ∅ :=
  deterrent.results_withhold.trans D.results_subset

end DeadlineGame

end Vegas
