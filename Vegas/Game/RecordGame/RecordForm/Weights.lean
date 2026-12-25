module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.ReachBounds
public import GameTheoryExtensions.Math.Probability.Support
public import GameTheoryExtensions.Protocol.SingleStep
public import Vegas.Game.RecordGame.RecordForm.Basic

@[expose] public section

/-! # Private parts are independent

In a protocol in record form, the probability of a play is a product of two factors. One comes
from the moves of a given player, and depends on the public part and on what this player keeps.
The other comes from all other moves, and does not depend on what the player keeps
(`Vegas.RecordForm.historyReachWeight_eq`, `Vegas.RecordForm.part_congr`).

Plays that show the same can exchange what the player keeps. So among the plays in which the
others keep something given, the player's own part always has the same law
(`Vegas.RecordForm.exists_share`).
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

include R in
theorem shown_ne_init {y : E.History} (moved : y ≠ E.initHistory) :
    R.shown y.state ≠ R.shown E.init := by
  obtain ⟨_, legal, _, reached, same⟩ := History.exists_extend moved rfl
  rw [same]
  exact R.fresh legal reached

theorem ne_init_of_shown {y y' : E.History} (same : R.shown y.state = R.shown y'.state)
    (moved : y ≠ E.initHistory) : y' ≠ E.initHistory := by
  rintro rfl
  exact R.shown_ne_init moved same

theorem shown_prior {y y' : E.History} (moved : y ≠ E.initHistory)
    (same : R.shown y.state = R.shown y'.state) :
    R.shown y.prior.state = R.shown y'.prior.state := by
  obtain ⟨_, legal, _, reached, first⟩ := History.exists_extend moved rfl
  obtain ⟨_, legal', _, reached', second⟩ :=
    History.exists_extend (R.ne_init_of_shown same moved) rfl
  rw [first, second] at same
  exact R.back legal legal' reached reached' same

/-- Whoever does not move keeps the same. -/
theorem kept_prior {y : E.History} {i : ι} (idle : ¬ E.active y.prior.state i) :
    R.kept i y.state = R.kept i y.prior.state := by
  by_cases moved : y = E.initHistory
  · subst moved
    rfl
  · obtain ⟨_, legal, _, reached, same⟩ := History.exists_extend moved rfl
    rw [congrArg (fun y : E.History => R.kept i y.state) same]
    exact R.other legal reached idle

/-- Whoever keeps the same now kept the same before. -/
theorem kept_back {y y' : E.History} (moved : y ≠ E.initHistory)
    (same : R.shown y.state = R.shown y'.state) {i : ι}
    (keeps : R.kept i y.state = R.kept i y'.state) :
    R.kept i y.prior.state = R.kept i y'.prior.state := by
  have before := R.shown_prior moved same
  by_cases acts : E.active y.prior.state i
  · obtain ⟨_, legal, _, reached, first⟩ := History.exists_extend moved rfl
    obtain ⟨_, legal', _, reached', second⟩ :=
      History.exists_extend (R.ne_init_of_shown same moved) rfl
    rw [first, second] at same keeps
    exact (R.own legal legal' reached reached' acts same keeps).1
  · rw [← R.kept_prior acts, ← R.kept_prior (mt (R.active_iff before i).mpr acts), keeps]

theorem history_eq {y y' : E.History} (same : R.shown y.state = R.shown y'.state)
    (keeps : ∀ i, R.kept i y.state = R.kept i y'.state) : y = y' :=
  R.unique y.trace y'.trace same keeps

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

/-- The probability of a step depends on what everyone sees and on what the mover keeps. -/
theorem step_congr {x y x' y' : E.History} (moved : y ≠ E.initHistory) (prior : y.prior = x)
    (prior' : y'.prior = x') (shown : R.shown x.state = R.shown x'.state)
    (shown' : R.shown y.state = R.shown y'.state) (keeps : ∀ i, E.active x.state i →
      R.kept i x.state = R.kept i x'.state ∧ R.kept i y.state = R.kept i y'.state) :
    M.runBehavioralFrom profile 1 x y = M.runBehavioralFrom profile 1 x' y' := by
  classical
  have running : ¬ E.terminal x.state :=
    (History.exists_extend moved prior).choose_spec.choose.1
  have running' : ¬ E.terminal x'.state := mt (R.terminal_iff shown).mpr running
  have atom {α : Type} (read : E.History → α) {x y : E.History} (running : ¬ E.terminal x.state)
      (only : ∀ z, z ≠ E.initHistory → z.prior = x → read y = read z → z = y) :
      M.runBehavioralFrom profile 1 x y =
        (M.runBehavioralFrom profile 1 x).map read (read y) := by
    refine Eq.symm ((PMF.map_apply _ _ _).trans
      ((tsum_eq_single y fun z different => ?_).trans (ite_eq_left rfl)))
    refine ite_eq_right_iff.mpr fun same => by_contra fun possible => different ?_
    obtain ⟨moved, prior⟩ := M.prior_of_mem_runBehavioralFrom_one profile running
      ((PMF.mem_support_iff _ _).mpr possible)
    exact only z moved prior same
  have others {x y z : E.History} (prior : y.prior = x) (prior' : z.prior = x) {i : ι}
      (idle : ¬ E.active x.state i) : R.kept i z.state = R.kept i y.state := by
    subst prior
    rw [R.kept_prior idle, R.kept_prior (prior'.symm ▸ idle), prior']
  by_cases moves : ∃ i, E.active x.state i
  · obtain ⟨i, acts⟩ := moves
    have acts' := R.active_shown shown acts
    let read (y : E.History) := (R.shown y.state, R.kept i y.state)
    have only {x y z : E.History} (acts : E.active x.state i) (prior : y.prior = x)
        (prior' : z.prior = x) (same : read y = read z) : z = y := by
      refine R.history_eq (congrArg Prod.fst same).symm fun j => ?_
      by_cases mover : E.active x.state j
      · obtain rfl := R.alone x acts mover
        exact (congrArg Prod.snd same).symm
      · exact others prior prior' mover
    rw [atom read running fun z _ prior' => only acts prior prior',
      atom read running' fun z _ prior'' => only acts' prior' prior'',
      M.runBehavioralFrom_one_of_active profile running fun _ other => R.alone x other acts,
      M.runBehavioralFrom_one_of_active profile running' fun _ other => R.alone x' other acts',
      PMF.map_bind, PMF.map_bind]
    simp only [read, R.follow_congr acts shown (keeps i acts).1]
    rw [R.info_iff.mpr ⟨shown, (keeps i acts).1⟩, shown', (keeps i acts).2]
  · have idle (i : ι) : ¬ E.active x.state i := fun acts => moves ⟨i, acts⟩
    have idle' (i : ι) : ¬ E.active x'.state i := mt (R.active_iff shown i).mpr (idle i)
    let read (y : E.History) := R.shown y.state
    rw [atom read running fun z _ prior' same =>
        R.history_eq same.symm fun j => others prior prior' (idle j),
      atom read running' fun z _ prior'' same =>
        R.history_eq same.symm fun j => others prior' prior'' (idle' j),
      M.runBehavioralFrom_one_of_idle profile running idle,
      M.runBehavioralFrom_one_of_idle profile running' idle']
    simp only [read, R.follow_noop_congr ⟨running, idle⟩ shown, shown']

/-! ## The two factors of a play -/

open Classical in
variable (M) in
/-- The part of the probability of a play that comes from some of its steps. -/
def part (mine : E.State → Prop) : ∀ {state}, E.Trace state → ℝ≥0∞
  | _, .start => 1
  | _, .extend (source := source) prior joint legal reached => part mine prior *
      if mine source then M.runBehavioralFrom profile 1 ⟨source, prior⟩
        ⟨_, .extend prior joint legal reached⟩ else 1

theorem historyReachWeight_eq (mine : E.State → Prop) (y : E.History) :
    M.historyReachWeight profile y =
      part M profile mine y.trace * part M profile (fun state => ¬ mine state) y.trace := by
  obtain ⟨state, trace⟩ := y
  induction trace with
  | start => exact (M.historyReachWeight_initHistory profile).trans (one_mul 1).symm
  | extend prior joint legal reached ih =>
      refine (M.reach_mul_step profile
        (History.extend_ne_initHistory ⟨_, prior⟩ legal reached) rfl).symm.trans ?_
      rw [show (History.extend ⟨_, prior⟩ legal reached).prior = ⟨_, prior⟩ from rfl, ih]
      simp only [part, History.extend]
      split_ifs <;> ring

/-- The part of some players depends on what everyone sees and on what these players keep. -/
theorem part_congr {mine : E.State → Prop} {movers : Set ι}
    (alike : ∀ {x x' : E.History}, R.shown x.state = R.shown x'.state →
      (mine x.state ↔ mine x'.state))
    (moves : ∀ {x : E.History} {i}, mine x.state → E.active x.state i → i ∈ movers) :
    ∀ {first second : E.State} (trace : E.Trace first) (trace' : E.Trace second),
      R.shown first = R.shown second → (∀ i ∈ movers, R.kept i first = R.kept i second) →
        part M profile mine trace = part M profile mine trace'
  | _, _, .start, .start, _, _ => rfl
  | _, _, .start, .extend prior _ legal reached, same, _ =>
      absurd same.symm (R.fresh (h := ⟨_, prior⟩) legal reached)
  | _, _, .extend prior _ legal reached, .start, same, _ =>
      absurd same (R.fresh (h := ⟨_, prior⟩) legal reached)
  | first, second, .extend (source := source) prior joint legal reached,
      .extend (source := source') prior' joint' legal' reached', same, keeps => by
      let y := History.extend ⟨source, prior⟩ legal reached
      let y' := History.extend ⟨source', prior'⟩ legal' reached'
      have moved : y ≠ E.initHistory := History.extend_ne_initHistory _ legal reached
      have before : R.shown source = R.shown source' :=
        R.shown_prior (y := y) (y' := y') moved same
      have kept (i : ι) (member : i ∈ movers) : R.kept i source = R.kept i source' :=
        R.kept_back (y := y) (y' := y') moved same (keeps i member)
      simp only [part]
      rw [part_congr alike moves prior prior' before kept]
      by_cases counts : mine source
      · rw [ite_eq_left counts, ite_eq_left
          ((alike (x := ⟨source, prior⟩) (x' := ⟨source', prior'⟩) before).mp counts)]
        refine congrArg _ (R.step_congr profile (y := y) (y' := y') moved rfl rfl before same
          fun i acts => ?_)
        have member := moves (x := ⟨source, prior⟩) counts acts
        exact ⟨kept i member, keeps i member⟩
      · rw [ite_eq_right counts, ite_eq_right (mt
          (alike (x := ⟨source, prior⟩) (x' := ⟨source', prior'⟩) before).mpr counts)]

/-! ## Exchanging what a player keeps -/

/-- The part of a player's own moves. -/
abbrev ownPart (who : ι) (y : E.History) : ℝ≥0∞ :=
  part M profile (fun state => E.active state who) y.trace

/-- The part of all other moves. -/
abbrev restPart (who : ι) (y : E.History) : ℝ≥0∞ :=
  part M profile (fun state => ¬ E.active state who) y.trace

theorem ownPart_congr {who : ι} {x y : E.History} (same : R.shown x.state = R.shown y.state)
    (keeps : R.kept who x.state = R.kept who y.state) :
    ownPart profile who x = ownPart profile who y :=
  R.part_congr profile (mine := fun state => E.active state who) (movers := {who})
    (fun same => R.active_iff same who) (fun {x _} acts acts' => R.alone x acts' acts)
    x.trace y.trace same fun _ member => member ▸ keeps

theorem restPart_congr {who : ι} {x y : E.History} (same : R.shown x.state = R.shown y.state)
    (keeps : ∀ i ≠ who, R.kept i x.state = R.kept i y.state) :
    restPart profile who x = restPart profile who y :=
  R.part_congr profile (mine := fun state => ¬ E.active state who) (movers := {who}ᶜ)
    (fun same => not_congr (R.active_iff same who))
    (fun idle acts => fun member => idle (member ▸ acts)) x.trace y.trace same
    fun i member => keeps i member

/-- The plays that show what `x` shows and in which the players of `known` keep what they keep in
`x`. -/
def Fiber (known : Set ι) (x : E.History) : Set E.History :=
  {y | R.shown y.state = R.shown x.state ∧ ∀ i ∈ known, R.kept i y.state = R.kept i x.state}

/-- **The own part of a player is independent of the rest.** Among the plays in which some of the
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
  -- `join y z` keeps what `who` keeps in `y`, and what the others keep in `z`
  choose join shows keeps others using fun y z : {y : E.History // R.shown y.state =
    R.shown x.state} => R.splice who y.1.trace z.1.trace (y.2.trans z.2.symm)
  let base (f : M.InfoState who → ℝ≥0∞) : ℝ≥0∞ :=
    ∑' z : R.Fiber {who}ᶜ x, ownPart profile who z.1 * f (M.infoOf who z.1.trace)
  have factors {known : Set ι} (free : who ∉ known) {y : E.History}
      (same : R.shown y.state = R.shown x.state) : ∃ total, ∀ f : M.InfoState who → ℝ≥0∞,
        ∑' z, (R.Fiber known y).indicator (fun z =>
          M.historyReachWeight profile z * f (M.infoOf who z.trace)) z = base f * total := by
    let y' := join ⟨x, rfl⟩ ⟨y, same⟩
    have shows' : R.shown y'.state = R.shown x.state := (shows _ _).trans same
    have apart {i : ι} (member : i ∈ known) : i ≠ who := fun equal => free (equal ▸ member)
    have others' {i : ι} (member : i ∈ known) : R.kept i y'.state = R.kept i y.state :=
      others ⟨x, rfl⟩ ⟨y, same⟩ i (apart member)
    refine ⟨∑' z : R.Fiber (insert who known) y', restPart profile who z.1, fun f => ?_⟩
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
    rw [← tsum_subtype, ← pairs.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun z => ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun w => ?_
    have shown : R.shown (pairs (z, w)).1.state = R.shown z.1.state :=
      (shows _ _).trans (w.2.1.trans (shows'.trans z.2.1.symm))
    have kept : R.kept who (pairs (z, w)).1.state = R.kept who z.1.state := keeps _ _
    have shown' : R.shown (pairs (z, w)).1.state = R.shown w.1.state := shows _ _
    have kept' : ∀ i ≠ who, R.kept i (pairs (z, w)).1.state = R.kept i w.1.state := others _ _
    rw [historyReachWeight_eq profile (fun state => E.active state who),
      R.info_iff.mpr ⟨shown, kept⟩]
    change ownPart profile who _ * restPart profile who _ * _ = _
    rw [R.ownPart_congr profile shown kept, R.restPart_congr profile shown' kept']
    ring
  have here : x ∈ R.Fiber {who}ᶜ x := ⟨rfl, fun _ _ => rfl⟩
  have factors_x := historyReachWeight_eq profile (fun state => E.active state who) x
  have own_ne : ownPart profile who x ≠ 0 := left_ne_zero_of_mul (factors_x ▸ mixed x)
  have rest_ne : restPart profile who x ≠ 0 := right_ne_zero_of_mul (factors_x ▸ mixed x)
  have nonzero : base g ≠ 0 := fun zero =>
    mul_ne_zero own_ne positive (tsum_eq_zero_iff.mp zero ⟨x, here⟩)
  have finite : base g ≠ ⊤ := by
    have small : base g * restPart profile who x ≤ 1 := by
      calc base g * restPart profile who x
          = ∑' z : R.Fiber {who}ᶜ x,
              M.historyReachWeight profile z.1 * g (M.infoOf who z.1.trace) := by
            rw [← ENNReal.tsum_mul_right]
            refine tsum_congr fun z => ?_
            rw [historyReachWeight_eq profile (fun state => E.active state who)]
            change _ = ownPart profile who _ * restPart profile who _ * _
            rw [R.restPart_congr profile z.2.1 z.2.2]
            ring
        _ ≤ ∑' z : R.Fiber {who}ᶜ x, M.runBehavioral profile x.trace.length z.1 :=
            tsum_le_tsum fun z => by
              rw [← R.length_eq z.1.trace x.trace z.2.1]
              exact mul_le_of_le_one_right' (bounded _)
        _ ≤ ∑' z, M.runBehavioral profile x.trace.length z :=
            tsum_comp_le_tsum_of_injective Subtype.val_injective _
        _ = 1 := PMF.tsum_coe _
    rintro top
    rw [top, ENNReal.top_mul rest_ne] at small
    exact absurd small (by simp)
  refine ⟨base f / base g, fun {known} free {y} same => ?_⟩
  obtain ⟨total, all⟩ := factors free same
  rw [all, all, mul_assoc, mul_comm total, ← mul_assoc, ENNReal.mul_div_cancel nonzero finite]

end Vegas.RecordForm
