module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Beliefs.ReachBounds
public import GameTheoryExtensions.Math.Probability.Support
public import GameTheoryExtensions.Protocol.SingleStep
public import Vegas.Game.RecordForm.Basic

@[expose] public section

/-! # Private parts are independent

In a protocol in record form, plays that show the same can exchange what a player keeps. The two
plays that result are together as likely as the two before
(`Vegas.RecordForm.historyReachWeight_exchange`). So among the plays in which the others keep
something given, what the player keeps always has the same law (`Vegas.RecordForm.exists_share`).
-/

noncomputable section

namespace Vegas.RecordForm

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability
open scoped ENNReal

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E}
  (R : RecordForm M)

/-! ## Histories and the ones before them -/

/-- A history other than the first is the result of a step. -/
theorem _root_.GameTheory.Protocol.ExecutionProtocol.History.exists_extend {x y : E.History}
    (moved : y ≠ E.initHistory) (prior : y.prior = x) :
    ∃ (joint : ∀ i, Option (E.Action i)) (legal : E.Legal x.state joint) (target : E.State)
      (reached : target ∈ (E.step x.state ⟨joint, legal⟩).support), y = x.extend legal reached := by
  subst prior
  obtain ⟨state, trace⟩ := y
  cases trace with
  | start => exact (moved rfl).elim
  | extend prior joint legal reached => exact ⟨joint, legal, _, reached, rfl⟩

theorem ne_init_of_shown {y y' : E.History} (same : R.shown y.state = R.shown y'.state)
    (moved : y ≠ E.initHistory) : y' ≠ E.initHistory := by
  rintro rfl
  exact moved (R.eq_init_of_shown same)

theorem shown_prior {y y' : E.History} (moved : y ≠ E.initHistory)
    (same : R.shown y.state = R.shown y'.state) :
    R.shown y.prior.state = R.shown y'.prior.state := by
  obtain ⟨_, legal, _, reached, first⟩ := History.exists_extend moved rfl
  obtain ⟨_, legal', _, reached', second⟩ :=
    History.exists_extend (R.ne_init_of_shown same moved) rfl
  rw [first, second] at same
  exact R.back legal legal' reached reached' same

/-- After the start, whoever does not move keeps the same. -/
theorem kept_prior {y : E.History} {i : ι} (later : y.prior ≠ E.initHistory)
    (idle : ¬ E.active y.prior.state i) : R.kept i y.state = R.kept i y.prior.state := by
  have moved : y ≠ E.initHistory := by
    rintro rfl
    exact later rfl
  obtain ⟨_, legal, _, reached, same⟩ := History.exists_extend moved rfl
  rw [congrArg (fun y : E.History => R.kept i y.state) same]
  exact R.other legal (R.state_ne_init later) reached idle

/-- Whoever keeps the same now kept the same before. -/
theorem kept_back {y y' : E.History} (moved : y ≠ E.initHistory)
    (same : R.shown y.state = R.shown y'.state) {i : ι}
    (keeps : R.kept i y.state = R.kept i y'.state) :
    R.kept i y.prior.state = R.kept i y'.prior.state := by
  obtain ⟨_, legal, _, reached, first⟩ := History.exists_extend moved rfl
  obtain ⟨_, legal', _, reached', second⟩ :=
    History.exists_extend (R.ne_init_of_shown same moved) rfl
  rw [first, second] at same keeps
  exact (R.own legal legal' reached reached' same keeps).1

theorem history_eq {y y' : E.History} (same : R.shown y.state = R.shown y'.state)
    (keeps : ∀ i, R.kept i y.state = R.kept i y'.state) : y = y' :=
  R.unique y.trace y'.trace same keeps

/-- If a play joins two others, then so did the plays before the last step. -/
theorem Join.prior {who : ι} {x y z : E.History} (moved : z ≠ E.initHistory)
    (joins : R.Join who x.state y.state z.state) (same : R.shown x.state = R.shown y.state) :
    R.Join who x.prior.state y.prior.state z.prior.state :=
  ⟨R.shown_prior moved joins.1, R.kept_back moved (joins.1.trans same.symm) joins.2.1,
    fun i different => R.kept_back moved joins.1 (joins.2.2 i different)⟩

/-! ## The probability of a step -/

/-- What an action shows and what the mover keeps then depend only on what it kept and on what was
shown. -/
theorem follow_congr [DecidableEq ι] {x x' : E.History} {i : ι} (acts : E.active x.state i)
    (shown : R.shown x.state = R.shown x'.state) (kept : R.kept i x.state = R.kept i x'.state)
    (action : Option (E.Action i)) :
    (x.follow (E.singletonJoint i action)).map
        (fun y => (R.shown y.state, R.kept i y.state)) =
      (x'.follow (E.singletonJoint i action)).map
        fun y => (R.shown y.state, R.kept i y.state) := by
  have only (j : ι) (moves : E.active x.state j) : R.kept j x.state = R.kept j x'.state := by
    obtain rfl := R.alone x acts moves
    exact kept
  by_cases legal : E.Legal x.state (E.singletonJoint i action)
  · have legal' := R.legal_same legal shown only
    rw [x.follow_map_eq legal _ (fun target => (R.shown target, R.kept i target)) fun _ _ => rfl,
      x'.follow_map_eq legal' _ (fun target => (R.shown target, R.kept i target)) fun _ _ => rfl]
    exact R.law legal legal' acts shown kept
  · have illegal : ¬ E.Legal x'.state (E.singletonJoint i action) := fun legal' =>
      legal (R.legal_same legal' shown.symm fun j moves =>
        (only j (R.active_shown shown.symm moves)).symm)
    rw [History.follow, History.follow, dite_eq_right legal, dite_eq_right illegal, PMF.pure_map,
      PMF.pure_map, shown, kept]

theorem follow_noop_congr {x x' : E.History} (still : E.IsChance x.state)
    (shown : R.shown x.state = R.shown x'.state) :
    (x.follow E.noop).map (fun y => R.shown y.state) =
      (x'.follow E.noop).map fun y => R.shown y.state := by
  have still' : E.IsChance x'.state :=
    ⟨mt (R.terminal_iff shown).mpr still.1, fun i => mt (R.active_iff shown i).mpr (still.2 i)⟩
  rw [x.follow_map_eq (E.noop_isLegal still.1 still.2) _ R.shown fun _ _ => rfl,
    x'.follow_map_eq (E.noop_isLegal still'.1 still'.2) _ R.shown fun _ _ => rfl]
  exact R.law_idle _ _ still.2 shown

variable [E.FiniteMovers] (profile : (i : ι) → M.BehavioralPolicy i)

omit [E.FiniteMovers] in
/-- The probability of one result, if something read from it tells it apart from the others. -/
private theorem apply_eq_map {law : PMF E.History} {α : Type} (read : E.History → α) {y : E.History}
    (only : ∀ z ∈ law.support, read z = read y → z = y) : law y = law.map read (read y) := by
  classical
  refine Eq.symm ((PMF.map_apply _ _ _).trans
    ((tsum_eq_single y fun z different => ?_).trans (ite_eq_left rfl)))
  exact ite_eq_right_iff.mpr fun same => by_contra fun possible =>
    different (only z ((PMF.mem_support_iff _ _).mpr possible) same.symm)

/-- After the start, the probability of a step depends on what everyone sees and on what the mover
keeps. -/
theorem step_congr {x y x' y' : E.History} (moved : y ≠ E.initHistory) (prior : y.prior = x)
    (prior' : y'.prior = x') (later : x ≠ E.initHistory)
    (shown : R.shown x.state = R.shown x'.state)
    (shown' : R.shown y.state = R.shown y'.state) (keeps : ∀ i, E.active x.state i →
      R.kept i x.state = R.kept i x'.state ∧ R.kept i y.state = R.kept i y'.state) :
    M.runBehavioralFrom profile 1 x y = M.runBehavioralFrom profile 1 x' y' := by
  classical
  have running : ¬ E.terminal x.state :=
    (History.exists_extend moved prior).choose_spec.choose.1
  have running' : ¬ E.terminal x'.state := mt (R.terminal_iff shown).mpr running
  have later' := R.ne_init_of_shown shown later
  have others {x y z : E.History} (later : x ≠ E.initHistory) (prior : y.prior = x)
      (prior' : z.prior = x) {i : ι} (idle : ¬ E.active x.state i) :
      R.kept i z.state = R.kept i y.state := by
    subst prior
    rw [R.kept_prior later idle, R.kept_prior (prior' ▸ later) (prior'.symm ▸ idle), prior']
  by_cases moves : ∃ i, E.active x.state i
  · obtain ⟨i, acts⟩ := moves
    have acts' := R.active_shown shown acts
    let read (y : E.History) := (R.shown y.state, R.kept i y.state)
    have only {x y : E.History} (running : ¬ E.terminal x.state) (later : x ≠ E.initHistory)
        (acts : E.active x.state i) (prior : y.prior = x) :
        ∀ z ∈ (M.runBehavioralFrom profile 1 x).support, read z = read y → z = y := by
      intro z member same
      have prior' := (M.prior_of_mem_runBehavioralFrom_one profile running member).2
      refine R.history_eq (congrArg Prod.fst same) fun j => ?_
      by_cases mover : E.active x.state j
      · obtain rfl := R.alone x acts mover
        exact congrArg Prod.snd same
      · exact others later prior prior' mover
    rw [apply_eq_map read (only running later acts prior),
      apply_eq_map read (only running' later' acts' prior'),
      M.runBehavioralFrom_one_of_active profile running fun _ other => R.alone x other acts,
      M.runBehavioralFrom_one_of_active profile running' fun _ other => R.alone x' other acts',
      PMF.map_bind, PMF.map_bind]
    simp only [read, R.follow_congr acts shown (keeps i acts).1]
    rw [R.info_iff.mpr ⟨shown, (keeps i acts).1⟩, shown', (keeps i acts).2]
  · have idle (i : ι) : ¬ E.active x.state i := fun acts => moves ⟨i, acts⟩
    have idle' (i : ι) : ¬ E.active x'.state i := mt (R.active_iff shown i).mpr (idle i)
    let read (y : E.History) := R.shown y.state
    have only {x y : E.History} (running : ¬ E.terminal x.state) (later : x ≠ E.initHistory)
        (idle : ∀ i, ¬ E.active x.state i) (prior : y.prior = x) :
        ∀ z ∈ (M.runBehavioralFrom profile 1 x).support, read z = read y → z = y :=
      fun z member same => R.history_eq same fun j => others later prior
        (M.prior_of_mem_runBehavioralFrom_one profile running member).2 (idle j)
    rw [apply_eq_map read (only running later idle prior),
      apply_eq_map read (only running' later' idle' prior'),
      M.runBehavioralFrom_one_of_idle profile running idle,
      M.runBehavioralFrom_one_of_idle profile running' idle']
    simp only [read, R.follow_noop_congr ⟨running, idle⟩ shown, shown']

/-! ## Exchanging what a player keeps -/

include R in
/-- The first step is the draw. -/
private theorem first_step {y : E.History} (legal : E.Legal E.init E.noop)
    (prior : y.prior = E.initHistory) (moved : y ≠ E.initHistory) :
    y.state ∈ (E.step E.init ⟨E.noop, legal⟩).support ∧
      M.runBehavioralFrom profile 1 E.initHistory y = E.step E.init ⟨E.noop, legal⟩ y.state := by
  obtain ⟨joint, legal', target, reached, same⟩ := History.exists_extend moved prior
  obtain rfl : joint = E.noop := funext fun i =>
    (E.legalOption_of_legal legal' i).eq_none_of_inactive _ (R.start_idle i)
  subst same
  refine ⟨reached, ?_⟩
  rw [M.runBehavioralFrom_one_of_idle profile (h := E.initHistory) legal.1 R.start_idle,
    apply_eq_map History.state fun z _ same => R.tree same,
    E.initHistory.follow_map_state legal]
  rfl

/-- **Two plays can exchange what a player keeps**: together, they are as likely as the two that
result. -/
theorem historyReachWeight_exchange {who : ι} {x y z w : E.History}
    (same : R.shown x.state = R.shown y.state) (first : R.Join who x.state y.state z.state)
    (second : R.Join who y.state x.state w.state) :
    M.historyReachWeight profile x * M.historyReachWeight profile y =
      M.historyReachWeight profile z * M.historyReachWeight profile w := by
  obtain ⟨state, trace⟩ := x
  induction trace generalizing y z w with
  | start =>
      cases R.eq_init_of_shown same.symm
      cases R.eq_init_of_shown first.1
      cases R.eq_init_of_shown second.1
      rfl
  | @extend source target prior joint legal reached ih =>
      let x := History.extend ⟨source, prior⟩ legal reached
      have moved : x ≠ E.initHistory := History.extend_ne_initHistory _ legal reached
      have moved_y : y ≠ E.initHistory := R.ne_init_of_shown (y := x) same moved
      have moved_z : z ≠ E.initHistory := R.ne_init_of_shown first.1.symm moved_y
      have moved_w : w ≠ E.initHistory := R.ne_init_of_shown (y := x) second.1.symm moved
      have before : R.shown x.prior.state = R.shown y.prior.state := R.shown_prior moved same
      have first' := Join.prior R (x := x) moved_z first same
      have second' := Join.prior R (y := x) moved_w second same.symm
      have steps : M.runBehavioralFrom profile 1 x.prior x *
          M.runBehavioralFrom profile 1 y.prior y =
            M.runBehavioralFrom profile 1 z.prior z * M.runBehavioralFrom profile 1 w.prior w := by
        by_cases start : x.prior = E.initHistory
        · have start_y : y.prior = E.initHistory := R.eq_init_of_shown (before.symm.trans
            (congrArg (fun h : E.History => R.shown h.state) start))
          have start_z : z.prior = E.initHistory := R.eq_init_of_shown (first'.1.trans
            (congrArg (fun h : E.History => R.shown h.state) start_y))
          have start_w : w.prior = E.initHistory := R.eq_init_of_shown (second'.1.trans
            (congrArg (fun h : E.History => R.shown h.state) start))
          have running : ¬ E.terminal E.init :=
            (History.exists_extend moved start).choose_spec.choose.1
          have still : E.Legal E.init E.noop := E.noop_isLegal running R.start_idle
          obtain ⟨in_x, law_x⟩ := R.first_step profile still start moved
          obtain ⟨in_y, law_y⟩ := R.first_step profile still start_y moved_y
          obtain ⟨in_z, law_z⟩ := R.first_step profile still start_z moved_z
          obtain ⟨in_w, law_w⟩ := R.first_step profile still start_w moved_w
          rw [start, start_y, start_z, start_w, law_x, law_y, law_z, law_w]
          obtain ⟨third, fourth, joins, joins', equal⟩ := R.draw still who in_x in_y same
          have nonzero := equal ▸ mul_ne_zero ((PMF.mem_support_iff _ _).mp in_x)
            ((PMF.mem_support_iff _ _).mp in_y)
          have unique {own rest a b : E.State} (one : R.Join who own rest a)
              (other : R.Join who own rest b)
              (possible : a ∈ (E.step E.init ⟨E.noop, still⟩).support)
              (possible' : b ∈ (E.step E.init ⟨E.noop, still⟩).support) : a = b := by
            refine R.faithful (h := E.initHistory) still possible possible'
              (one.1.trans other.1.symm) fun i => ?_
            by_cases mine : i = who
            · subst mine
              exact one.2.1.trans other.2.1.symm
            · exact (one.2.2 i mine).trans (other.2.2 i mine).symm
          rw [equal, unique joins first
              ((PMF.mem_support_iff _ _).mpr (left_ne_zero_of_mul nonzero)) in_z,
            unique joins' second
              ((PMF.mem_support_iff _ _).mpr (right_ne_zero_of_mul nonzero)) in_w]
        · by_cases acts : E.active x.prior.state who
          · have only {i : ι} (moves : E.active x.prior.state i) : i = who :=
              R.alone x.prior moves acts
            rw [R.step_congr profile moved rfl rfl start (before.trans first'.1.symm)
                (same.trans first.1.symm) fun i moves =>
                  only moves ▸ ⟨first'.2.1.symm, first.2.1.symm⟩,
              R.step_congr profile moved_y rfl rfl (R.ne_init_of_shown before start)
                (before.symm.trans second'.1.symm) (same.symm.trans second.1.symm) fun i moves =>
                  only (R.active_shown before.symm moves) ▸ ⟨second'.2.1.symm, second.2.1.symm⟩]
          · have other {i : ι} (moves : E.active x.prior.state i) : i ≠ who := fun equal =>
              acts (equal ▸ moves)
            rw [R.step_congr profile moved rfl rfl start second'.1.symm second.1.symm
                fun i moves => ⟨(second'.2.2 i (other moves)).symm,
                  (second.2.2 i (other moves)).symm⟩,
              R.step_congr profile moved_y rfl rfl (R.ne_init_of_shown before start) first'.1.symm
                first.1.symm fun i moves =>
                  have apart := other (R.active_shown before.symm moves)
                  ⟨(first'.2.2 i apart).symm, (first.2.2 i apart).symm⟩, mul_comm]
      have weight {y : E.History} (moved : y ≠ E.initHistory) :=
        (M.reach_mul_step profile moved rfl).symm
      have earlier : M.historyReachWeight profile x.prior * M.historyReachWeight profile y.prior =
          M.historyReachWeight profile z.prior * M.historyReachWeight profile w.prior :=
        ih before first' second'
      change M.historyReachWeight profile x * _ = _
      rw [weight moved, weight moved_y, weight moved_z, weight moved_w, mul_mul_mul_comm,
        earlier, steps, mul_mul_mul_comm]

/-- The plays that show what `x` shows and in which the players of `known` keep what they keep in
`x`. -/
def Fiber (known : Set ι) (x : E.History) : Set E.History :=
  {y | R.shown y.state = R.shown x.state ∧ ∀ i ∈ known, R.kept i y.state = R.kept i x.state}

/-- **What a player keeps is independent of the rest.** Among the plays in which some of the
others keep something given, the weights of what the player knows are always the same, up to a
factor. -/
theorem exists_share (mixed : ∀ x, M.historyReachWeight profile x ≠ 0) {who : ι} (x : E.History)
    (f g : M.InfoState who → ℝ≥0∞) (bounded : ∀ info, g info ≤ 1)
    (positive : g (M.infoOf who x.trace) ≠ 0) :
    ∃ share, ∀ {known : Set ι}, who ∉ known → ∀ {y : E.History},
      R.shown y.state = R.shown x.state →
        ∑' z, (R.Fiber known y).indicator (fun z =>
            M.historyReachWeight profile z * f (M.infoOf who z.trace)) z =
          (∑' z, (R.Fiber known y).indicator (fun z =>
            M.historyReachWeight profile z * g (M.infoOf who z.trace)) z) * share := by
  classical
  choose join shows keeps others using fun y z : {y : E.History // R.shown y.state =
    R.shown x.state} => R.splice who y.1.trace z.1.trace (y.2.trans z.2.symm)
  let base (f : M.InfoState who → ℝ≥0∞) : ℝ≥0∞ :=
    ∑' z : R.Fiber {who}ᶜ x, M.historyReachWeight profile z.1 * f (M.infoOf who z.1.trace)
  have factors {known : Set ι} (free : who ∉ known) {y : E.History}
      (same : R.shown y.state = R.shown x.state) : ∃ total, ∀ f : M.InfoState who → ℝ≥0∞,
        M.historyReachWeight profile x * ∑' z, (R.Fiber known y).indicator (fun z =>
          M.historyReachWeight profile z * f (M.infoOf who z.trace)) z = base f * total := by
    let y' := join ⟨x, rfl⟩ ⟨y, same⟩
    have shows' : R.shown y'.state = R.shown x.state := (shows _ _).trans same
    have apart {i : ι} (member : i ∈ known) : i ≠ who := fun equal => free (equal ▸ member)
    have others' {i : ι} (member : i ∈ known) : R.kept i y'.state = R.kept i y.state :=
      others ⟨x, rfl⟩ ⟨y, same⟩ i (apart member)
    refine ⟨∑' z : R.Fiber (insert who known) y', M.historyReachWeight profile z.1, fun f => ?_⟩
    -- a play exchanges what `who` keeps with `x`
    let pairs : R.Fiber {who}ᶜ x × R.Fiber (insert who known) y' ≃ R.Fiber known y :=
      { toFun := fun pair =>
          ⟨join ⟨pair.1.1, pair.1.2.1⟩ ⟨pair.2.1, pair.2.2.1.trans shows'⟩,
            (shows _ _).trans (pair.2.2.1.trans (shows _ _)), fun i member =>
              (others _ _ i (apart member)).trans ((pair.2.2.2 i (.inr member)).trans
                (others' member))⟩
        invFun := fun z =>
          (⟨join ⟨z.1, z.2.1.trans same⟩ ⟨x, rfl⟩, shows _ _, fun i different =>
              others _ _ i different⟩,
            ⟨join ⟨x, rfl⟩ ⟨z.1, z.2.1.trans same⟩,
              (shows _ _).trans (z.2.1.trans (same.trans shows'.symm)), by
                rintro i (rfl | member)
                · exact (keeps _ _).trans (keeps _ _).symm
                · exact (others _ _ i (apart member)).trans ((z.2.2 i member).trans
                    (others' member).symm)⟩)
        left_inv := by
          rintro ⟨⟨z, shown, kept⟩, ⟨w, shown', kept'⟩⟩
          refine Prod.ext (Subtype.ext (R.history_eq ?_ fun i => ?_))
            (Subtype.ext (R.history_eq ?_ fun i => ?_))
          · exact (shows _ _).trans shown.symm
          · by_cases own : i = who
            · subst own
              exact (keeps _ _).trans (keeps _ _)
            · exact (others _ _ i own).trans (kept i own).symm
          · exact (shows _ _).trans (shows _ _)
          · by_cases own : i = who
            · subst own
              exact (keeps _ _).trans ((kept' i (.inl rfl)).trans (keeps _ _)).symm
            · exact (others _ _ i own).trans (others _ _ i own)
        right_inv := by
          rintro ⟨z, shown, kept⟩
          refine Subtype.ext (R.history_eq ?_ fun i => ?_)
          · exact (shows _ _).trans (shows _ _)
          · by_cases own : i = who
            · subst own
              exact (keeps _ _).trans (keeps _ _)
            · exact (others _ _ i own).trans (others _ _ i own) }
    rw [← tsum_subtype, ← pairs.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    have shown : R.shown (pairs (z, w)).1.state = R.shown x.state :=
      (shows _ _).trans (w.2.1.trans shows')
    have kept : R.kept who (pairs (z, w)).1.state = R.kept who z.1.state := keeps _ _
    have exchange := R.historyReachWeight_exchange profile shown
      (z := z.1) (w := w.1) ⟨z.2.1, kept.symm, z.2.2⟩
        ⟨w.2.1.trans (shows'.trans shown.symm), (w.2.2 who (.inl rfl)).trans (keeps _ _),
          fun i different => (others ⟨z.1, z.2.1⟩ ⟨w.1, w.2.1.trans shows'⟩ i different).symm⟩
    rw [R.info_iff.mpr ⟨shown.trans z.2.1.symm, kept⟩, ← mul_assoc, mul_comm (_ : ℝ≥0∞)
      (M.historyReachWeight profile (pairs (z, w)).1), exchange, mul_right_comm]
  have small (z : E.History) : M.historyReachWeight profile z ≤ 1 := PMF.coe_le_one _ _
  have nonzero : base g ≠ 0 := fun zero =>
    mul_ne_zero (mixed x) positive (tsum_eq_zero_iff.mp zero ⟨x, rfl, fun _ _ => rfl⟩)
  have finite : base g ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc base g ≤ ∑' z : R.Fiber {who}ᶜ x, M.runBehavioral profile x.trace.length z.1 :=
          tsum_le_tsum fun z => by
            rw [← R.length_eq z.1.trace x.trace z.2.1]
            exact mul_le_of_le_one_right' (bounded _)
      _ ≤ ∑' z, M.runBehavioral profile x.trace.length z :=
          tsum_comp_le_tsum_of_injective Subtype.val_injective _
      _ = 1 := PMF.tsum_coe _
  refine ⟨base f / base g, fun {known} free {y} same => ?_⟩
  obtain ⟨total, all⟩ := factors free same
  refine (ENNReal.mul_right_inj (mixed x) (ne_top_of_le_ne_top ENNReal.one_ne_top (small x))).mp ?_
  rw [← mul_assoc, all, all, mul_right_comm, ENNReal.mul_div_cancel nonzero finite]

end Vegas.RecordForm
