module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.BehavioralBayes
public import GameTheory.Analysis.Protocol.SequentialOneShot
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Settling
public import Vegas.Game.RecordGame.RecordForm.Weights

@[expose] public section

/-! # Players who leave the game

In some protocols a player can leave the game (`Vegas.RecordForm.Exits`). Everyone sees who has
left, and nobody comes back. Then what such a player keeps does not matter any more
(`Vegas.RecordForm.Exits.outline`).

When a player leaves, the others learn only that it left. If the private parts are independent,
the plays that differ in what the others keep are then as likely, relative to each other, as they
were before (`Vegas.RecordForm.Exits.exists_share`).
-/

noncomputable section

namespace Vegas.RecordForm

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability
open scoped ENNReal

variable {ι : Type} [DecidableEq ι] {E : ExecutionProtocol ι} {M : InformationModel E}

/-- **Players can leave the game.** At each turn there is one choice with which a player leaves. -/
structure Exits (R : RecordForm M) where
  /-- The players who have left. -/
  out : R.Public → Set ι
  /-- The next step is the turn of a player who has left. -/
  skips : R.Public → Prop
  /-- The choice with which a player leaves. -/
  omission : ∀ i (info : M.InfoState i), M.Choice i info
  inside : ∀ {h : E.History} {i}, E.active h.state i → i ∉ out (R.shown h.state)
  remains : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target},
    target ∈ (E.step h.state ⟨joint, legal⟩).support →
      out (R.shown h.state) ⊆ out (R.shown target)
  /-- Only a player who moves can leave. -/
  mover : ∀ {h : E.History} {joint} (legal : E.Legal h.state joint) {target i},
    target ∈ (E.step h.state ⟨joint, legal⟩).support → i ∈ out (R.shown target) →
      i ∈ out (R.shown h.state) ∨ E.active h.state i
  forced : ∀ {h : E.History}, skips (R.shown h.state) →
    E.IsChance h.state ∧ ∃ y, h.follow E.noop = PMF.pure y
  leaves : ∀ {h : E.History} {i}, E.active h.state i →
    ∃ y, h.follow (E.singletonJoint i (omission i (M.infoOf i h.trace)).1) = PMF.pure y
  leaves_iff : ∀ {h y : E.History} {i} {choice : M.Choice i (M.infoOf i h.trace)},
    E.active h.state i → y ∈ (h.follow (E.singletonJoint i choice.1)).support →
      (i ∈ out (R.shown y.state) ↔ choice = omission i (M.infoOf i h.trace))
  /-- Nobody sees more than that the player left. -/
  alike : ∀ {h h' y y' : E.History} {i}, R.shown h.state = R.shown h'.state →
    E.active h.state i →
      h.follow (E.singletonJoint i (omission i (M.infoOf i h.trace)).1) = PMF.pure y →
      h'.follow (E.singletonJoint i (omission i (M.infoOf i h'.trace)).1) = PMF.pure y' →
        R.shown y.state = R.shown y'.state

namespace Exits

variable {R : RecordForm M} (X : R.Exits)

open Classical in
/-- What matters of a play: what everyone sees, and what the players keep who are still there. -/
def spot (h : E.History) : R.Public × (ι → Option R.Private) :=
  (R.shown h.state, fun i =>
    if i ∈ X.out (R.shown h.state) then none else some (R.kept i h.state))

theorem spot_eq_iff {h h' : E.History} : X.spot h = X.spot h' ↔
    R.shown h.state = R.shown h'.state ∧
      ∀ i ∉ X.out (R.shown h.state), R.kept i h.state = R.kept i h'.state := by
  classical
  constructor
  · intro same
    have shown := congrArg Prod.fst same
    refine ⟨shown, fun i inside => ?_⟩
    have keeps := congrFun (congrArg Prod.snd same) i
    change ite _ _ _ = ite _ _ _ at keeps
    have shown : R.shown h.state = R.shown h'.state := shown
    rw [← shown, ite_eq_right inside, ite_eq_right inside] at keeps
    exact Option.some.inj keeps
  · rintro ⟨shown, keeps⟩
    refine Prod.ext shown (funext fun i => ?_)
    change ite _ _ _ = ite _ _ _
    rw [← shown]
    split_ifs with outside
    · rfl
    · exact congrArg some (keeps i outside)

/-- Nobody comes back. -/
theorem out_prior (y : E.History) :
    X.out (R.shown y.prior.state) ⊆ X.out (R.shown y.state) := by
  by_cases moved : y = E.initHistory
  · subst moved
    exact subset_rfl
  · obtain ⟨_, legal, _, reached, same⟩ := History.exists_extend moved rfl
    rw [congrArg (fun y : E.History => R.shown y.state) same]
    exact X.remains legal reached

/-- What matters after a step follows from what mattered before, what everyone sees now, and what
the mover keeps now. -/
theorem spot_step {y y' : E.History} (before : X.spot y.prior = X.spot y'.prior)
    (shown : R.shown y.state = R.shown y'.state)
    (keeps : ∀ i, E.active y.prior.state i → R.kept i y.state = R.kept i y'.state) :
    X.spot y = X.spot y' := by
  obtain ⟨shown', keeps'⟩ := X.spot_eq_iff.mp before
  refine X.spot_eq_iff.mpr ⟨shown, fun i inside => ?_⟩
  by_cases acts : E.active y.prior.state i
  · exact keeps i acts
  · rw [R.kept_prior acts, R.kept_prior (mt (R.active_iff shown' i).mpr acts)]
    exact keeps' i fun outside => inside (X.out_prior y outside)

omit [DecidableEq ι] in
private theorem map_congr {law law' : PMF E.History} {α β : Type} (read : E.History → α)
    (tell : E.History → β) (same : law.map read = law'.map read)
    (factors : ∀ y ∈ law.support, ∀ y' ∈ law'.support, read y = read y' → tell y = tell y') :
    law.map tell = law'.map tell := by
  rw [← PMF.bind_pure_comp, ← PMF.bind_pure_comp]
  exact bind_eq_of_map_eq law law' read read same _ _ fun y member y' member' same =>
    congrArg PMF.pure (factors y member y' member' same)

/-- **What a player keeps does not matter after it has left.** -/
def outline : Outline M where
  Spot := R.Public × (ι → Option R.Private)
  spot := X.spot
  length {x y} same := R.length_eq x.trace y.trace (X.spot_eq_iff.mp same).1
  terminal same := R.terminal_shown (X.spot_eq_iff.mp same).1
  active same := R.active_shown (X.spot_eq_iff.mp same).1
  info same acts :=
    have parts := X.spot_eq_iff.mp same
    R.info_iff.mpr ⟨parts.1, parts.2 _ (X.inside acts)⟩
  step := by
    intro x y i same running acts action
    obtain ⟨shown, keeps⟩ := X.spot_eq_iff.mp same
    have kept := keeps i (X.inside acts)
    have acts' := R.active_shown shown acts
    by_cases legal : E.Legal x.state (E.singletonJoint i action)
    · have only (j : ι) (moves : E.active x.state j) :
          R.kept j x.state = R.kept j y.state := by
        obtain rfl := R.alone x acts moves
        exact kept
      have legal' := R.legal_same legal shown only
      refine map_congr _ _ (R.follow_congr acts shown kept action) ?_
      intro z member z' member' parts
      obtain ⟨_, rfl⟩ := History.prior_of_mem_follow legal member
      obtain ⟨_, rfl⟩ := History.prior_of_mem_follow legal' member'
      refine X.spot_step same (congrArg Prod.fst parts) fun j moves => ?_
      obtain rfl := R.alone _ acts moves
      exact congrArg Prod.snd parts
    · have illegal : ¬ E.Legal y.state (E.singletonJoint i action) := fun legal' =>
        legal (R.legal_same legal' shown.symm fun j moves => by
          obtain rfl := R.alone y acts' moves
          exact kept.symm)
      rw [History.follow, History.follow, dite_eq_right legal, dite_eq_right illegal, PMF.pure_map,
        PMF.pure_map, same]
  chance := by
    intro x y same still
    have shown := (X.spot_eq_iff.mp same).1
    have still' : E.IsChance y.state := ⟨mt (R.terminal_iff shown).mpr still.1,
      fun i => mt (R.active_iff shown i).mpr (still.2 i)⟩
    refine map_congr _ _ (R.follow_noop_congr still shown) ?_
    intro z member z' member' parts
    obtain ⟨_, rfl⟩ := History.prior_of_mem_follow (E.noop_isLegal still.1 still.2) member
    obtain ⟨_, rfl⟩ := History.prior_of_mem_follow (E.noop_isLegal still'.1 still'.2) member'
    exact X.spot_step same parts fun j moves => (still.2 j moves).elim
  skips h := X.skips (R.shown h.state)
  forced := X.forced
  skips_congr same := (X.spot_eq_iff.mp same).1 ▸ id

/-! ## Settling -/

theorem kept_settle (i : ι) (x : E.History) :
    R.kept i (X.outline.settle x).state = R.kept i x.state := by
  have passes := Outline.passes_settle (O := X.outline) x
  generalize X.outline.settle x = y at passes
  induction passes with
  | refl => rfl
  | tail _ step ih =>
      obtain ⟨_, rfl⟩ := step.prior
      exact (R.kept_prior ((X.forced step.1).1.2 i)).trans ih

theorem shown_settle {x y : E.History} (same : R.shown x.state = R.shown y.state) :
    R.shown (X.outline.settle x).state = R.shown (X.outline.settle y).state :=
  Outline.settle_congr (O := X.outline) (fun h => R.shown h.state)
    (fun {_ y} same skips => (same ▸ skips : X.skips (R.shown y.state)))
    (fun same skips => R.follow_noop_congr (X.forced skips).1 same) same

theorem out_settle (x : E.History) :
    X.out (R.shown (X.outline.settle x).state) = X.out (R.shown x.state) := by
  have passes := Outline.passes_settle (O := X.outline) x
  generalize X.outline.settle x = y at passes
  induction passes with
  | refl => rfl
  | @tail w y _ step ih =>
      obtain ⟨moved, rfl⟩ := step.prior
      refine Eq.trans (Set.Subset.antisymm (fun i gone => ?_) (X.out_prior y)) ih
      obtain ⟨_, legal, _, reached, same⟩ := History.exists_extend moved rfl
      rw [congrArg (fun y : E.History => R.shown y.state) same] at gone
      exact (X.mover legal reached gone).resolve_right ((X.forced step.1).1.2 i)

/-- If a play shows the same as one after some steps that do not matter, then it is one too. -/
theorem exists_passage {x y : E.History} (passes : Relation.ReflTransGen X.outline.Skipped x y)
    (moved : x ≠ E.initHistory) {y' : E.History} (same : R.shown y'.state = R.shown y.state) :
    ∃ x', x' ≠ E.initHistory ∧ R.shown x'.state = R.shown x.state ∧
      Relation.ReflTransGen X.outline.Skipped x' y' := by
  induction passes generalizing y' with
  | refl => exact ⟨y', R.ne_init_of_shown same.symm moved, same, .refl⟩
  | @tail w y _ step ih =>
      obtain ⟨later, rfl⟩ := step.prior
      have before := R.shown_prior later same.symm
      obtain ⟨x', moved', shown, passes⟩ := ih before.symm
      refine ⟨x', moved', shown, passes.tail ?_⟩
      have skips : X.skips (R.shown y'.prior.state) := before ▸ step.1
      obtain ⟨still, next, forced⟩ := X.forced skips
      obtain ⟨joint, legal, _, reached, extends_⟩ :=
        History.exists_extend (R.ne_init_of_shown same.symm later) rfl
      have idle : joint = E.noop := funext fun i =>
        (E.legalOption_of_legal legal i).eq_none_of_inactive _ (still.2 i)
      have member : y' ∈ (y'.prior.follow E.noop).support := by
        subst idle
        exact (History.mem_follow_support legal).mpr ⟨_, reached, extends_⟩
      rw [forced, PMF.mem_support_pure_iff] at member
      exact ⟨skips, member ▸ forced⟩

/-! ## Leaving -/

open Classical in
/-- The history after a player left, up to the next step that matters. -/
def left (who : ι) (x : E.History) : E.History :=
  if acts : E.active x.state who then X.outline.settle (X.leaves acts).choose else x

variable {X} {who : ι} {x x' y : E.History}

theorem advance_omission (acts : E.active x.state who) :
    X.outline.advance x (E.singletonJoint who (X.omission who (M.infoOf who x.trace)).1) =
      PMF.pure (X.left who x) := by
  rw [Outline.advance, (X.leaves acts).choose_spec, PMF.pure_map, left, dite_eq_left acts]

/-- The leaving player's step, and what follows it. -/
private theorem leaving (acts : E.active x.state who) :
    ∃ y, x.follow (E.singletonJoint who (X.omission who (M.infoOf who x.trace)).1) = PMF.pure y ∧
      y ≠ E.initHistory ∧ y.prior = x ∧ who ∈ X.out (R.shown y.state) ∧
        X.left who x = X.outline.settle y := by
  have running := R.active_running x acts
  have legal := M.legal_singletonJoint running (fun _ other => R.alone x other acts)
    (X.omission who (M.infoOf who x.trace))
  obtain ⟨y, chosen, law⟩ : ∃ y, y = (X.leaves acts).choose ∧
      x.follow (E.singletonJoint who (X.omission who (M.infoOf who x.trace)).1) = PMF.pure y :=
    ⟨_, rfl, (X.leaves acts).choose_spec⟩
  have member : y ∈ (x.follow (E.singletonJoint who
      (X.omission who (M.infoOf who x.trace)).1)).support := by
    rw [law]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  obtain ⟨moved, prior⟩ := History.prior_of_mem_follow legal member
  refine ⟨y, law, moved, prior, (X.leaves_iff acts member).mpr rfl, ?_⟩
  rw [chosen]
  exact dite_eq_left acts

/-- A choice leads to leaving only if it is the one with which the player leaves. -/
theorem eq_left_of_out {y : E.History} (acts : E.active x.state who)
    (onward : X.outline.Onward x y) (gone : who ∈ X.out (R.shown y.state)) : y = X.left who x := by
  obtain ⟨first, moved, prior, settles⟩ := onward
  rw [← settles, X.out_settle] at gone
  subst prior
  obtain ⟨joint, legal, _, reached, extends_⟩ := History.exists_extend moved rfl
  have single : joint = E.singletonJoint who (joint who) := funext fun j => by
    by_cases own : j = who
    · subst own
      exact (E.singletonJoint_self _ _).symm
    · rw [E.singletonJoint_of_ne _ _ own]
      exact (E.legalOption_of_legal legal j).eq_none_of_inactive _ fun moves =>
        own (R.alone _ moves acts)
  let choice : M.Choice who (M.infoOf who first.prior.trace) :=
    ⟨joint who, (M.menu_adequate who _ _).mpr (E.legalOption_of_legal legal who)⟩
  have member : first ∈ (first.prior.follow (E.singletonJoint who choice.1)).support := by
    rw [← single]
    exact (History.mem_follow_support legal).mpr ⟨_, reached, extends_⟩
  have omits : choice = X.omission who _ := (X.leaves_iff acts member).mp gone
  obtain ⟨_, law, _, _, _, settles'⟩ := leaving (X := X) acts
  rw [omits, law, PMF.mem_support_pure_iff] at member
  rw [settles', ← member, settles]

theorem onward_left (acts : E.active x.state who) : X.outline.Onward x (X.left who x) := by
  obtain ⟨y, _, moved, prior, _, same⟩ := leaving (X := X) acts
  exact ⟨y, moved, prior, same.symm⟩

theorem mem_out_left (acts : E.active x.state who) :
    who ∈ X.out (R.shown (X.left who x).state) := by
  obtain ⟨y, _, _, _, gone, same⟩ := leaving (X := X) acts
  rw [same, X.out_settle]
  exact gone

theorem shown_left (same : R.shown x.state = R.shown x'.state) (acts : E.active x.state who) :
    R.shown (X.left who x).state = R.shown (X.left who x').state := by
  obtain ⟨y, law, _, _, _, settles⟩ := leaving (X := X) acts
  obtain ⟨y', law', _, _, _, settles'⟩ := leaving (X := X) (R.active_shown same acts)
  rw [settles, settles']
  exact X.shown_settle (X.alike same acts law law')

/-- What the others keep does not change when a player leaves. -/
theorem kept_left (acts : E.active x.state who) {i : ι} (other : i ≠ who) :
    R.kept i (X.left who x).state = R.kept i x.state := by
  obtain ⟨y, _, _, prior, _, settles⟩ := leaving (X := X) acts
  subst prior
  rw [settles, X.kept_settle]
  exact R.kept_prior fun moves => other (R.alone _ moves acts)

theorem spot_left_iff (same : R.shown x.state = R.shown x'.state) (acts : E.active x.state who) :
    X.spot (X.left who x) = X.spot (X.left who x') ↔
      ∀ i ∉ X.out (R.shown (X.left who x).state), R.kept i x.state = R.kept i x'.state := by
  rw [X.spot_eq_iff, and_iff_right (shown_left same acts)]
  refine forall₂_congr fun i inside => ?_
  have other : i ≠ who := fun equal => inside (equal.symm ▸ mem_out_left acts)
  rw [kept_left acts other, kept_left (R.active_shown same acts) other]

/-- **A play that shows that a player left comes from one in which it did.** -/
theorem exists_left (ends : E.WellFoundedHistories) (acts : E.active x.state who)
    (same : R.shown y.state = R.shown (X.left who x).state) :
    ∃ x', R.shown x'.state = R.shown x.state ∧ X.left who x' = y := by
  obtain ⟨first, law, moved, prior, gone, settles⟩ := leaving (X := X) acts
  obtain ⟨first', moved', shown, passes⟩ := X.exists_passage
    (Outline.passes_settle first) moved (same.trans (by rw [settles]))
  have before : R.shown first'.prior.state = R.shown x.state := by
    rw [← prior]
    exact R.shown_prior moved' shown
  refine ⟨first'.prior, before, ?_⟩
  refine (eq_left_of_out (R.active_shown before.symm acts) ⟨first', moved', rfl,
    Outline.settle_eq passes ?_⟩ ?_).symm
  · change ¬ X.skips (R.shown y.state)
    rw [same, settles]
    exact Outline.rests_settle (O := X.outline) ends first
  · rw [same]
    exact mem_out_left acts

/-- What a player leaves behind can be combined with what the others keep in another play. -/
theorem exists_exchange (acts : E.active x.state who) (same : R.shown x'.state = R.shown x.state) :
    ∃ z, R.shown z.state = R.shown x.state ∧ R.kept who z.state = R.kept who x.state ∧
      X.spot (X.left who z) = X.spot (X.left who x') := by
  obtain ⟨z, shown, keeps, others⟩ := R.splice who x.trace x'.trace same.symm
  have acts' := R.active_shown (shown.trans same).symm acts
  refine ⟨z, shown.trans same, keeps, (spot_left_iff shown acts').mpr fun i inside => ?_⟩
  exact others i fun equal => inside (equal.symm ▸ mem_out_left acts')

/-! ## Weights -/

section Weights

variable [E.FiniteMovers] (profile : (i : ι) → M.BehavioralPolicy i)

theorem historyReachWeight_left (acts : E.active x.state who) :
    M.historyReachWeight profile (X.left who x) = M.historyReachWeight profile x *
      profile who (M.infoOf who x.trace) (X.omission who (M.infoOf who x.trace)) := by
  obtain ⟨y, law, moved, prior, gone, settles⟩ := leaving (X := X) acts
  have running := R.active_running x acts
  have alone (j : ι) (other : E.active x.state j) : j = who := R.alone x other acts
  rw [settles, Outline.historyReachWeight_settle, ← M.reach_mul_step profile moved prior,
    M.runBehavioralFrom_one_of_active profile running alone,
    bind_apply_of_unique_branch _ _ y (X.omission who (M.infoOf who x.trace))
      fun choice _ member => (X.leaves_iff acts member).mp gone, law, PMF.pure_apply_self, mul_one]

/-- The weight of the plays in which a player does not leave. -/
theorem tsum_stays (rests : ¬ X.outline.skips x) (acts : E.active x.state who) :
    ∑' y, {y | X.outline.Onward x y ∧ who ∉ X.out (R.shown y.state)}.indicator
        (M.historyReachWeight profile) y = M.historyReachWeight profile x *
      (1 - profile who (M.infoOf who x.trace) (X.omission who (M.infoOf who x.trace))) := by
  classical
  have running := R.active_running x acts
  have whole : ∑' y, {y | X.outline.Onward x y}.indicator (M.historyReachWeight profile) y =
      M.historyReachWeight profile x := by
    have moves (y : E.History) :
        {y | X.outline.Onward x y}.indicator (M.historyReachWeight profile) y =
          M.historyReachWeight profile x *
            (M.runBehavioralFrom profile 1 x).map X.outline.settle y := by
      rw [Outline.historyReachWeight_mul_advance profile running rests]
      exact Set.indicator_apply ..
    simp only [moves]
    rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  have splits (y : E.History) :
      {y | X.outline.Onward x y}.indicator (M.historyReachWeight profile) y =
        {y | X.outline.Onward x y ∧ who ∉ X.out (R.shown y.state)}.indicator
            (M.historyReachWeight profile) y +
          if y = X.left who x then M.historyReachWeight profile (X.left who x) else 0 := by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    by_cases same : y = X.left who x
    · subst same
      rw [ite_eq_left rfl, ite_eq_left (onward_left acts),
        ite_eq_right fun member => member.2 (mem_out_left acts), zero_add]
    · rw [ite_eq_right same, add_zero]
      exact if_congr ⟨fun onward => ⟨onward, fun gone => same (eq_left_of_out acts onward gone)⟩,
        And.left⟩ rfl rfl
  simp only [splits] at whole
  rw [tsum_add, tsum_ite_eq, historyReachWeight_left profile acts] at whole
  have finite : M.historyReachWeight profile x * profile who (M.infoOf who x.trace)
      (X.omission who (M.infoOf who x.trace)) ≠ ⊤ :=
    ENNReal.mul_ne_top (M.historyReachWeight_ne_top profile x) (PMF.apply_ne_top _ _)
  rw [ENNReal.mul_sub fun _ _ => M.historyReachWeight_ne_top profile x, mul_one]
  exact ENNReal.eq_sub_of_add_eq finite whole

/-- **Leaving keeps the proportions.** Among the plays in which a player leaves at the same point,
those that differ in what the others keep are as likely, relative to each other, as they were
before, whatever weight is given to what the player keeps. -/
theorem exists_share (ends : E.WellFoundedHistories)
    (mixed : ∀ i (site : M.InformationSite i), FullSupport (profile i site.1))
    (acts : E.active x.state who) (f : M.InfoState who → ℝ≥0∞) :
    ∃ share, ∀ y, R.shown y.state = R.shown (X.left who x).state →
      ∑' z, {z | R.shown z.state = R.shown x.state ∧ X.spot (X.left who z) = X.spot y}.indicator
          (fun z => M.historyReachWeight profile z * f (M.infoOf who z.trace)) z =
        (∑' z, {z | X.spot z = X.spot y}.indicator (M.historyReachWeight profile) z) * share := by
  have positive (y : E.History) : M.historyReachWeight profile y ≠ 0 :=
    (M.historyReachWeight_pos_of_fullSupport profile mixed y).ne'
  have omits : profile who (M.infoOf who x.trace) (X.omission who (M.infoOf who x.trace)) ≠ 0 :=
    right_ne_zero_of_mul (historyReachWeight_left (X := X) profile acts ▸ positive _)
  obtain ⟨share, shares⟩ := R.exists_share profile positive x f
    (fun info => profile who info (X.omission who info)) (fun _ => PMF.coe_le_one _ _) omits
  refine ⟨share, fun y same => ?_⟩
  obtain ⟨x', shown, rfl⟩ := exists_left ends acts same
  have acts' := R.active_shown shown.symm acts
  have fiber : {z | R.shown z.state = R.shown x.state ∧
      X.spot (X.left who z) = X.spot (X.left who x')} =
        R.Fiber (X.out (R.shown (X.left who x').state))ᶜ x' := by
    ext z
    constructor
    · rintro ⟨here, alike⟩
      refine ⟨here.trans shown.symm, fun i inside => ?_⟩
      exact ((spot_left_iff (shown.trans here.symm) acts').mp alike.symm i inside).symm
    · rintro ⟨here, alike⟩
      exact ⟨here.trans shown,
        ((spot_left_iff here.symm acts').mpr fun i inside => (alike i inside).symm).symm⟩
  rw [fiber, shares (Set.notMem_compl_iff.mpr (mem_out_left acts')) shown]
  refine congrArg (· * share) ?_
  have leaves {z : E.History} (member : z ∈ R.Fiber (X.out (R.shown (X.left who x').state))ᶜ x') :
      E.active z.state who := R.active_shown member.1.symm acts'
  have rests {z : E.History} (acts : E.active z.state who) : ¬ X.outline.skips z := fun skips =>
    (X.forced skips).1.2 who acts
  have image : {z | X.spot z = X.spot (X.left who x')} =
      X.left who '' R.Fiber (X.out (R.shown (X.left who x').state))ᶜ x' := by
    ext z
    constructor
    · intro alike
      obtain ⟨w, here, rfl⟩ := exists_left ends acts' (X.spot_eq_iff.mp alike).1
      exact ⟨w, fiber ▸ ⟨here.trans shown, alike⟩, rfl⟩
    · rintro ⟨w, member, rfl⟩
      exact (fiber.symm ▸ member : w ∈ {z | _}).2
  rw [image, ← tsum_subtype, ← tsum_subtype, tsum_image]
  · exact tsum_congr fun z => (historyReachWeight_left profile (leaves z.2)).symm
  · intro z member w member' same
    exact (onward_left (leaves member)).unique (rests (leaves member)) (rests (leaves member'))
      (same ▸ onward_left (leaves member'))

end Weights

end Exits

end Vegas.RecordForm
