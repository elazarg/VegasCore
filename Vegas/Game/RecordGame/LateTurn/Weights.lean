module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.LateTurn.Basic

@[expose] public section

/-! # Late play as a scaled copy of timely play

`delay` turns a table of the smaller game into one of the larger game. Each
action of the first turn is moved, with the same small probability for every
record, to the second turn. The probabilities of the records after a late
success are then proportional to those after a timely one, so both carry the
same belief.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

namespace LateTurn

variable {G : RecordGame} {payoff : G.Player → G.State → ℝ} {L : G.LateTurn payoff}

/-! ## The delayed table -/

/-- The probability of waiting when a share `rate` of every action is delayed. -/
def waiting (rate pass : ℝ) : ℝ := rate + (1 - rate) * pass

theorem waiting_pos {rate pass : ℝ} (positive : 0 < rate) (small : rate < 1) (nonneg : 0 ≤ pass) :
    0 < waiting rate pass := by
  have := mul_nonneg (sub_nonneg.mpr small.le) nonneg
  unfold waiting
  linarith

theorem ratio_nonneg {rate pass : ℝ} (positive : 0 < rate) (small : rate < 1)
    (nonneg : 0 ≤ pass) : 0 ≤ rate / waiting rate pass :=
  div_nonneg positive.le (waiting_pos positive small nonneg).le

theorem ratio_le_one {rate pass : ℝ} (positive : 0 < rate) (small : rate < 1)
    (nonneg : 0 ≤ pass) : rate / waiting rate pass ≤ 1 := by
  refine (div_le_one (waiting_pos positive small nonneg)).mpr ?_
  have := mul_nonneg (sub_nonneg.mpr small.le) nonneg
  unfold waiting
  linarith

variable (L) in
/-- The share `rate` of every action of the first turn moves to the second one. -/
def delay (early : G.Table) (rate : ℝ) (positive : 0 < rate) (small : rate < 1) : G.Table :=
  fun node record =>
    if node = L.turn then
      mix rate positive.le small.le (PMF.pure L.pass) (early L.turn record)
    else if node = L.wait then
      mix (rate / waiting rate (early L.turn record L.pass).toReal)
        (ratio_nonneg positive small ENNReal.toReal_nonneg)
        (ratio_le_one positive small ENNReal.toReal_nonneg) (early L.turn record)
        (PMF.pure L.pass)
    else early (L.base node) record

variable (L) in
/-- A table of the larger game plays like a delayed table where no failure has
happened. -/
structure Delays (early late : G.Table) (rate : ℝ) : Prop where
  positive : 0 < rate
  small : rate < 1
  legal : G.Legal early
  legal_late : G.Legal late
  silent : ∀ record, early L.wait record = PMF.pure L.pass
  turn_act : ∀ record action, action ≠ L.pass →
    (late L.turn record action).toReal = (1 - rate) * (early L.turn record action).toReal
  wait_act : ∀ record action, action ≠ L.pass →
    (late L.turn record L.pass).toReal * (late L.wait record action).toReal =
      rate * (early L.turn record action).toReal
  wait_pass : ∀ record,
    (late L.turn record L.pass).toReal * (late L.wait record L.pass).toReal =
      (early L.turn record L.pass).toReal
  elsewhere : ∀ node, ¬ L.Failed node → node ≠ L.turn → node ≠ L.wait →
    late node = early (L.base node)

theorem delay_full {early : G.Table} (full : L.timely.Full early) {rate : ℝ} (positive : 0 < rate)
    (small : rate < 1) : G.Full (L.delay early rate positive small) := by
  have fullTurn (record : G.Record) (action : G.Action) :
      action ∈ (early L.turn record).support ↔ action ∈ G.menu L.turn record := by
    refine (full L.turn record action).trans ?_
    simp only [timely, turn_ne_wait, ite_false]
  have missing (record : G.Record) (action : G.Action)
      (unused : action ∉ (early L.turn record).support) :
      early L.turn record action = 0 ∧ PMF.pure L.pass action = 0 := by
    refine ⟨(PMF.apply_eq_zero_iff _ _).mpr unused,
      (PMF.apply_eq_zero_iff _ _).mpr fun passes => ?_⟩
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp passes
    exact unused ((fullTurn record _).mpr (L.pass_offered record))
  intro node record action
  unfold delay
  split_ifs with first second
  · subst first
    refine Iff.trans ⟨fun used => ?_, fun used => ?_⟩ (fullTurn record action)
    · by_contra unused
      obtain ⟨zero, zero'⟩ := missing record action unused
      exact (PMF.mem_support_iff _ _).mp used (by rw [mix_apply, zero, zero']; simp)
    · exact mem_support_mix_right _ _ _ small used
  · subst second
    rw [L.menu_wait]
    refine Iff.trans ⟨fun used => ?_, fun used => ?_⟩ (fullTurn record action)
    · by_contra unused
      obtain ⟨zero, zero'⟩ := missing record action unused
      exact (PMF.mem_support_iff _ _).mp used (by rw [mix_apply, zero, zero']; simp)
    · exact mem_support_mix_left _ _ _
        (div_pos positive (waiting_pos positive small ENNReal.toReal_nonneg)) used
  · refine (full (L.base node) record action).trans ?_
    simp only [timely, base_ne_wait_of_ne second, ite_false, menu_base_of_any]

theorem legal_of_timely {early : G.Table} (legal : L.timely.Legal early) : G.Legal early := by
  intro node record action used
  have allowed := legal node record action used
  simp only [timely] at allowed
  split_ifs at allowed with here
  · rw [Set.mem_singleton_iff.mp allowed, here, L.menu_wait]
    exact L.pass_offered record
  · exact allowed

theorem silent_of_timely {early : G.Table} (legal : L.timely.Legal early) (record : G.Record) :
    early L.wait record = PMF.pure L.pass := by
  refine law_ext fun f => ?_
  rw [expect_pure, ← expect_constant (early L.wait record) (f L.pass)]
  refine expect_congr_on_support fun action used => ?_
  have allowed := legal L.wait record action used
  simp only [timely, ite_true] at allowed
  rw [Set.mem_singleton_iff.mp allowed]

/-- A table that is the delayed one outside failures delays play. -/
theorem delays_of_eq {early late : G.Table} (full : L.timely.Full early) (legal : G.Legal late)
    {rate : ℝ} (positive : 0 < rate) (small : rate < 1)
    (same : ∀ node, ¬ L.Failed node → late node = L.delay early rate positive small node) :
    L.Delays early late rate := by
  have turn (record : G.Record) : late L.turn record =
      mix rate positive.le small.le (PMF.pure L.pass) (early L.turn record) := by
    rw [same _ not_failed_turn]
    exact ite_eq_left rfl
  have wait (record : G.Record) : late L.wait record =
      mix (rate / waiting rate (early L.turn record L.pass).toReal)
        (ratio_nonneg positive small ENNReal.toReal_nonneg)
        (ratio_le_one positive small ENNReal.toReal_nonneg) (early L.turn record)
        (PMF.pure L.pass) := by
    rw [same _ not_failed_wait]
    exact (ite_eq_right turn_ne_wait.symm).trans (ite_eq_left rfl)
  have waits (record : G.Record) : (late L.turn record L.pass).toReal =
      waiting rate (early L.turn record L.pass).toReal := by
    rw [turn, mix_apply_toReal]
    simp [waiting]
  have nonzero (record : G.Record) : waiting rate (early L.turn record L.pass).toReal ≠ 0 :=
    (waiting_pos positive small ENNReal.toReal_nonneg).ne'
  refine ⟨positive, small, legal_of_timely full.legal, legal, silent_of_timely full.legal,
    fun record action acts => ?_, fun record action acts => ?_, fun record => ?_,
    fun node alive other other' => ?_⟩
  · rw [turn, mix_apply_toReal]
    simp [PMF.pure_apply, acts]
  · rw [waits, wait, mix_apply_toReal]
    simp only [PMF.pure_apply, acts, ite_false, ENNReal.toReal_zero, mul_zero, add_zero]
    field_simp [nonzero record]
  · rw [waits, wait, mix_apply_toReal]
    simp only [PMF.pure_apply, ite_true, ENNReal.toReal_one, mul_one]
    field_simp [nonzero record]
    unfold waiting
    ring
  · rw [same _ alive]
    exact funext fun _ => (ite_eq_right other).trans (ite_eq_right other')

/-! ## Weights without a failure -/

section Weights

variable {early late : G.Table} {rate : ℝ}

/-- A positive multiple. -/
def Proportional (first second : G.Record → ℝ) : Prop :=
  ∃ factor : ℝ, 0 < factor ∧ ∀ record, first record = factor * second record

theorem Proportional.refl (weights : G.Record → ℝ) : Proportional weights weights :=
  ⟨1, one_pos, fun _ => (one_mul _).symm⟩

theorem Proportional.positive {first second : G.Record → ℝ} (same : Proportional first second)
    (record : G.Record) : 0 < first record ↔ 0 < second record := by
  obtain ⟨factor, positive, scaled⟩ := same
  rw [scaled]
  exact mul_pos_iff_of_pos_left positive

/-- The owner reaches its second turn by passing. -/
theorem weight_passed {table : G.Table} (legal : G.Legal table) (record : G.Record) :
    G.weight table L.owner L.wait record =
      G.weight table L.owner L.turn record * (table L.turn record L.pass).toReal := by
  classical
  have step := weight_own table L.wait_ne_root record
  rw [L.parent_wait] at step
  refine step.trans ((Finset.sum_eq_single record (fun prior _ different => ?_)
    fun absent => absurd (Finset.mem_univ _) absent).trans ?_)
  · refine mul_eq_zero_of_right _ ((expect_congr_on_support fun action used => ?_).trans
      (expect_constant (table L.turn prior) 0))
    rw [(PMF.apply_eq_zero_iff _ _).mpr fun reached => ?_, ENNReal.toReal_zero]
    exact different (pass_of_wait (legal _ _ _ used) reached).1
  · congr 1
    rw [← mul_one (table L.turn record L.pass).toReal, ← expect_ite_eq]
    refine expect_congr_on_support fun action used => ?_
    by_cases acts : L.pass = action
    · rw [← acts, L.move_pass, PMF.pure_apply_self, ENNReal.toReal_one, ite_eq_left rfl]
    · rw [ite_eq_right acts, (PMF.apply_eq_zero_iff _ _).mpr fun reached => ?_,
        ENNReal.toReal_zero]
      exact acts (pass_of_wait (legal _ _ _ used) reached).2.symm

private theorem pass_elsewhere {node : G.Node} (other : node ≠ L.wait) (record next : G.Record) :
    (G.move L.turn record L.pass (node, next)).toReal = 0 := by
  rw [L.move_pass, PMF.pure_apply, ite_eq_right, ENNReal.toReal_zero]
  exact fun same => other (congrArg Prod.fst same)

private theorem owner_turn (delays : L.Delays early late rate) {node : G.Node}
    (entered : node ≠ G.root) (parent : G.parent node = L.turn) (other : node ≠ L.wait)
    (before : ∀ record, G.weight late L.owner L.turn record =
      G.weight early L.owner L.turn record) (record : G.Record) :
    G.weight late L.owner node record = (1 - rate) * G.weight early L.owner node record := by
  have own (table : G.Table) : G.weight table L.owner node record =
      ∑ prior, G.weight table L.owner L.turn prior * expect (table L.turn prior) fun action =>
        (G.move L.turn prior action (node, record)).toReal := by
    have step := weight_own table entered record
    rwa [parent] at step
  rw [own, own, Finset.mul_sum]
  refine Finset.sum_congr rfl fun prior _ => ?_
  rw [before, mul_left_comm]
  congr 1
  rw [expect_eq_sum, expect_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun action _ => ?_
  by_cases acts : action = L.pass
  · rw [acts, pass_elsewhere other, mul_zero, mul_zero, mul_zero]
  · rw [delays.turn_act prior action acts, mul_assoc]

private theorem owner_wait (delays : L.Delays early late rate) {node : G.Node}
    (entered : node ≠ G.root) (parent : G.parent node = L.wait) (alive : ¬ L.Failed node)
    (before : ∀ record, G.weight late L.owner L.turn record =
      G.weight early L.owner L.turn record) (record : G.Record) :
    G.weight late L.owner node record =
      rate * L.inclusion * G.weight early L.owner (L.base node) record := by
  have isLate := late_after entered parent alive
  have ownLate : G.weight late L.owner node record =
      ∑ prior, G.weight late L.owner L.wait prior * expect (late L.wait prior) fun action =>
        (G.move L.wait prior action (node, record)).toReal := by
    have step := weight_own late entered record
    rw [parent, L.mover_wait] at step
    exact step
  have ownEarly : G.weight early L.owner (L.base node) record =
      ∑ prior, G.weight early L.owner L.turn prior * expect (early L.turn prior) fun action =>
        (G.move L.turn prior action (L.base node, record)).toReal := by
    have step := weight_own early (L.base_ne_root isLate) record
    rwa [L.parent_base_after isLate parent] at step
  rw [ownLate, ownEarly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun prior _ => ?_
  rw [weight_passed delays.legal_late, before, mul_assoc, mul_left_comm (rate * L.inclusion)]
  congr 1
  rw [expect_eq_sum, expect_eq_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun action _ => ?_
  rw [← mul_assoc]
  by_cases acts : action = L.pass
  · have different : node ≠ L.silence := fun same => by
      rw [same, L.place_silence] at isLate
      exact Place.noConfusion isLate
    have never : (G.move L.wait prior L.pass (node, record)).toReal = 0 := by
      rw [L.move_silent, PMF.pure_apply, ite_eq_right, ENNReal.toReal_zero]
      exact fun same => different (congrArg Prod.fst same)
    rw [acts, never, pass_elsewhere (L.base_ne_wait isLate), mul_zero, mul_zero, mul_zero]
  · rw [delays.wait_act prior action acts]
    by_cases offered : action ∈ G.menu L.turn prior
    · have copied : (L.sent prior action (node, record)).toReal =
          (G.move L.turn prior action (L.base node, record)).toReal := by
        rw [← L.sent_base offered acts]
        refine congrArg ENNReal.toReal (copy_apply alive (fun child reached => ?_) record).symm
        have moved : child ∈ (G.move L.wait prior action).support := by
          rw [L.move_late offered acts]
          exact mem_support_mix_left _ _ _ L.inclusion_pos reached
        exact ⟨(G.enters (running_iff.mp wait_running) (L.menu_wait prior ▸ offered) moved).2.trans
          parent.symm, (L.sent_late offered acts reached).trans isLate.symm⟩
      have missed : (L.dropped prior action (node, record)).toReal = 0 := by
        rw [(PMF.apply_eq_zero_iff _ _).mpr, ENNReal.toReal_zero]
        exact fun reached => alive (L.dropped_failed offered acts reached)
      rw [L.move_late offered acts, mix_apply_toReal, copied, missed]
      ring
    · rw [(PMF.apply_eq_zero_iff _ _).mpr fun used => offered (delays.legal _ _ _ used)]
      simp

private theorem weight_step_other {table : G.Table} {who : G.Player} {node : G.Node}
    (entered : node ≠ G.root) {parent : G.Node} (same : G.parent node = parent)
    (other : G.mover parent ≠ who) : G.weight table who node = G.weight table who parent := by
  subst same
  exact weight_other table entered other

/-- A late node lies below the second turn. -/
theorem late_below (node : G.Node) : L.place node = .late → G.rank L.wait < G.rank node := by
  refine parent_induction G (motive := fun node => L.place node = .late →
    G.rank L.wait < G.rank node) (fun isLate => ?_) (fun node entered ih isLate => ?_) node
  · rw [L.place_root] at isLate
    exact Place.noConfusion isLate
  · have := G.rank_parent entered
    by_cases after : G.parent node = L.wait
    · rw [after] at this
      omega
    · have := ih (by rwa [← L.place_child entered after])
      omega

/-- Up to the first turn both tables have the same weights. -/
theorem weight_early (delays : L.Delays early late rate) (node : G.Node) :
    G.rank node ≤ G.rank L.turn → ¬ L.Failed node → node ≠ L.wait →
      ∀ who, G.weight late who node = G.weight early who node := by
  refine parent_induction G (motive := fun node => G.rank node ≤ G.rank L.turn →
    ¬ L.Failed node → node ≠ L.wait → ∀ who, G.weight late who node = G.weight early who node)
    (fun _ _ _ who => funext fun record => by rw [weight_root, weight_root])
    (fun node entered ih shallow alive other who => ?_) node
  have deeper := G.rank_parent entered
  have parentWait : G.parent node ≠ L.wait := fun same => by
    have := G.rank_parent L.wait_ne_root
    rw [L.parent_wait] at this
    rw [same] at deeper
    omega
  have parentTurn : G.parent node ≠ L.turn := fun same => by
    rw [same] at deeper
    omega
  have before := ih (by omega) (alive_parent entered alive) parentWait
  by_cases own : G.mover (G.parent node) = who
  · subst own
    funext record
    rw [weight_own late entered, weight_own early entered, before]
    have plain : L.base (G.parent node) = G.parent node := by
      refine L.base_eq fun isLate => ?_
      have := late_below _ isLate
      have := G.rank_parent L.wait_ne_root
      rw [L.parent_wait] at this
      omega
    rw [delays.elsewhere _ (alive_parent entered alive) parentTurn parentWait, plain]
  · rw [weight_other late entered own, weight_other early entered own, before]

theorem weight_turn_eq (delays : L.Delays early late rate) (who : G.Player) (record : G.Record) :
    G.weight late who L.turn record = G.weight early who L.turn record :=
  congrFun (weight_early delays L.turn le_rfl not_failed_turn turn_ne_wait who) record

/-- Before a failure, every player's weights are proportional to those at the
timely node. The owner's weights at its second turn are the exception. -/
theorem weight_base (delays : L.Delays early late rate) (who : G.Player) (node : G.Node) :
    ¬ L.Failed node → (node = L.wait → who ≠ L.owner) →
      Proportional (G.weight late who node) (G.weight early who (L.base node)) := by
  have scaled : 0 < 1 - rate := sub_pos.mpr delays.small
  have atTurn (who : G.Player) : G.weight late who L.turn = G.weight early who L.turn :=
    funext (weight_turn_eq delays who)
  refine parent_induction G (motive := fun node => ¬ L.Failed node →
    (node = L.wait → who ≠ L.owner) →
      Proportional (G.weight late who node) (G.weight early who (L.base node)))
    (fun _ _ => ?_) (fun node entered ih alive allowed => ?_) node
  · rw [L.base_eq (by simp [L.place_root])]
    exact ⟨1, one_pos, fun record => by rw [weight_root, weight_root, one_mul]⟩
  · by_cases after : G.parent node = L.wait
    · have isLate := late_after entered after alive
      by_cases own : who = L.owner
      · subst own
        exact ⟨rate * L.inclusion, mul_pos delays.positive L.inclusion_pos,
          owner_wait delays entered after alive fun record => congrFun (atTurn _) record⟩
      · have notOwner : G.mover L.wait ≠ who := fun same => own (same ▸ L.mover_wait)
        have notOwner' : G.mover L.turn ≠ who := fun same => own same.symm
        rw [weight_step_other entered after notOwner,
          weight_step_other L.wait_ne_root L.parent_wait notOwner', atTurn,
          weight_step_other (L.base_ne_root isLate) (L.parent_base_after isLate after) notOwner']
        exact .refl _
    · obtain ⟨inside, parent⟩ := base_step entered alive after
      have before := ih (alive_parent entered alive) fun same => absurd same after
      by_cases own : G.mover (G.parent node) = who
      · by_cases atFirst : G.parent node = L.turn
        · have plain : L.base node = node := L.base_eq (by
            rw [L.place_child entered after, atFirst, place_turn]
            exact Place.noConfusion)
          have isOwner : who = L.owner := by rw [← own, atFirst]; rfl
          subst isOwner
          rw [plain]
          exact ⟨1 - rate, scaled, owner_turn delays entered atFirst
            (fun same => allowed same rfl) fun record => congrFun (atTurn _) record⟩
        · obtain ⟨factor, positive, same⟩ := before
          subst own
          refine ⟨factor, positive, fun record => ?_⟩
          have ownEarly := weight_own early inside record
          rw [parent, mover_base_of_alive (alive_parent entered alive)] at ownEarly
          rw [weight_own late entered, ownEarly, Finset.mul_sum,
            delays.elsewhere _ (alive_parent entered alive) atFirst after]
          refine Finset.sum_congr rfl fun prior _ => ?_
          rw [same, mul_assoc]
          congr 2
          refine expect_congr_on_support fun action used => congrArg ENNReal.toReal ?_
          have offered := delays.legal _ _ _ used
          rw [menu_base_of_any] at offered
          exact (move_copy entered alive after offered record).symm
      · have other : G.mover (L.base (G.parent node)) ≠ who := by
          rwa [mover_base_of_alive (alive_parent entered alive)]
        rw [weight_step_other entered rfl own, weight_step_other inside parent other]
        exact before

end Weights

end LateTurn

end RecordGame

end Vegas
