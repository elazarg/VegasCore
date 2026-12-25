module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Basic
public import GameTheoryExtensions.Analysis.Protocol.ReachBounds

@[expose] public section

/-! # Beliefs in a delivered game factor

If the players of a delivered game choose their ways by lotteries that depend on
their keys, and carry the choices of a program profile, then the place moves as a chain
(`GameTheory.Protocol.InformationModel.Delivery.chainLaw`), and the probability of a
place `(x, d)` is the probability of the program history `x` times a weight of the
record `d` (`GameTheory.Protocol.InformationModel.Delivery.Laws.exists_weight`). So
what a player learns from the delivery says nothing about the program beyond what
the program shows.
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

variable [DecidableEq ι] [E.FiniteMovers]

/-- The law of the place after some number of steps. -/
def placeLaw (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i) (n : ℕ) :
    PMF (Option (T.History × D.Record)) :=
  (N.runBehavioral profile n).map D.place

/-- The game is over at the record. -/
def Over (D : Delivery M N) (d : D.Record) : Prop :=
  ∃ h x, D.place h = some (x, d) ∧ E.terminal h.state

omit [DecidableEq ι] in
theorem placed_of_placeLaw_ne_zero {profile : (i : ι) → N.BehavioralPolicy i} {n : ℕ}
    {x : T.History} {d : D.Record} (reached : D.placeLaw profile n (some (x, d)) ≠ 0) :
    ∃ h, D.place h = some (x, d) := by
  obtain ⟨h, _, placed⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr reached)
  exact ⟨h, placed⟩

/-- After an irregular history, no history is regular. -/
theorem Laws.step_of_irregular (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i)
    {h : E.History} (irregular : D.place h = none) :
    (N.runBehavioralFrom profile 1 h).map D.place = PMF.pure none := by
  by_cases ended : E.terminal h.state
  · rw [N.runBehavioralFrom_of_terminal profile 1 ended, PMF.pure_map, irregular]
  · refine (bind_congr_on_support _ fun later member => ?_).trans (PMF.bind_const _ _)
    obtain ⟨_, prior⟩ := N.prior_of_mem_runBehavioralFrom_one profile ended member
    exact congrArg PMF.pure (laws.closed (prior ▸ irregular))

theorem Laws.step_of_over (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i)
    {h : E.History} {x : T.History} {d : D.Record} (placed : D.place h = some (x, d))
    (ended : D.Over d) :
    (N.runBehavioralFrom profile 1 h).map D.place = PMF.pure (some (x, d)) := by
  obtain ⟨h', x', placed', terminal⟩ := ended
  rw [N.runBehavioralFrom_of_terminal profile 1 (laws.over placed' placed terminal), PMF.pure_map,
    placed]

variable [T.FiniteMovers]

open Classical in
/-- One step of the place. -/
def chain (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF D.Way) :
    Option (T.History × D.Record) → PMF (Option (T.History × D.Record))
  | none => PMF.pure none
  | some (x, d) => if D.Over d then PMF.pure (some (x, d)) else
      (D.moves lottery d).bind fun p => p.arrive x (M.runBehavioralFrom program 1 x)

omit [DecidableEq ι] in
/-- A step of the program carries the reach weight along. -/
theorem reach_mul_step (M : InformationModel T) (program : (i : ι) → M.BehavioralPolicy i)
    {x y : T.History} (later : y ≠ T.initHistory) (prior : y.prior = x) :
    M.historyReachWeight program x * M.runBehavioralFrom program 1 x y =
      M.historyReachWeight program y := by
  subst prior
  refine (M.historyReachWeight_eq_prior_mul program y (Nat.pos_of_ne_zero fun zero => ?_)).symm
  obtain ⟨state, trace⟩ := y
  cases trace with
  | start => exact later rfl
  | extend => exact Nat.succ_ne_zero _ zero

/-- The law of the place if everyone follows the program and the lotteries. -/
def chainLaw (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF D.Way) (n : ℕ) : PMF (Option (T.History × D.Record)) :=
  (fun law => law.bind (D.chain program lottery))^[n] (PMF.pure (D.place E.initHistory))

omit [DecidableEq ι] [E.FiniteMovers] in
theorem chainLaw_succ (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF D.Way)
    (n : ℕ) : D.chainLaw program lottery (n + 1) =
      (D.chainLaw program lottery n).bind (D.chain program lottery) :=
  Function.iterate_succ_apply' _ _ _

open Classical in
/-- The mass a passage carries to a place, when the mass before it factors. -/
private theorem carried (laws : D.Laws) {law : PMF (Option (T.History × D.Record))}
    (placed : ∀ x d, law (some (x, d)) ≠ 0 → ∃ h, D.place h = some (x, d))
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (positive : ∀ x, M.historyReachWeight program x ≠ 0) {weight : D.Record → ℝ≥0∞}
    (factors : ∀ x d, D.Fits x d →
      law (some (x, d)) = M.historyReachWeight program x * weight d)
    {d : D.Record} (running : ¬ D.Over d) {p : Passage T D.Record}
    (member : p ∈ (D.moves lottery d).support) (y : T.History) (d' : D.Record) :
    ∑' x, law (some (x, d)) *
        p.arrive x (M.runBehavioralFrom program 1 x) (some (y, d')) =
      M.historyReachWeight program y *
        if ∃ x, D.Fits x d ∧ p.Leads x y d' then weight d else 0 := by
  have single (x : T.History) : law (some (x, d)) *
        p.arrive x (M.runBehavioralFrom program 1 x) (some (y, d')) =
      if D.Fits x d ∧ p.Leads x y d' then M.historyReachWeight program y * weight d else 0 := by
    by_cases reached : law (some (x, d)) = 0
    · rw [reached, zero_mul]
      split_ifs with holds
      · have none' := factors x d holds.1
        rw [reached] at none'
        rw [(mul_eq_zero.mp none'.symm).resolve_left (positive x), mul_zero]
      · rfl
    · obtain ⟨h, here⟩ := placed x d reached
      have fits := laws.fits here
      have possible : D.Possible x d p :=
        possible_of_mem here (fun terminal => running ⟨h, x, here, terminal⟩) member
      rw [factors x d fits]
      cases p with
      | fails =>
          rw [ite_eq_right fun holds => holds.2]
          simp [Passage.arrive]
      | stays next =>
          simp only [Passage.arrive, PMF.pure_apply, Option.some.injEq, Prod.mk.injEq,
            Passage.Leads, fits, true_and, mul_ite, mul_one, mul_zero]
          by_cases same : y = x
          · subst same
            simp only [true_and]
          · simp only [same, false_and, ↓reduceIte]
      | moves next =>
          have going := laws.going possible
          rw [Passage.arrive, PMF.map_apply, tsum_eq_single y (by
            intro other different
            exact ite_eq_right fun same =>
              different (congrArg Prod.fst (Option.some.inj same)).symm)]
          simp only [Option.some.injEq, Prod.mk.injEq, true_and, Passage.Leads, fits]
          by_cases same : d' = next y
          · simp only [same, ↓reduceIte, and_true]
            by_cases extends' : y ≠ T.initHistory ∧ y.prior = x
            · rw [ite_eq_left extends', mul_right_comm,
                reach_mul_step M program extends'.1 extends'.2]
            · rw [ite_eq_right extends', show M.runBehavioralFrom program 1 x y = 0 from by
                by_contra possible'
                exact extends' (M.prior_of_mem_runBehavioralFrom_one program going
                  ((PMF.mem_support_iff _ _).mpr possible')), mul_zero]
          · simp only [same, ↓reduceIte, mul_zero, and_false]
  rw [tsum_congr single]
  by_cases some' : ∃ x, D.Fits x d ∧ p.Leads x y d'
  · obtain ⟨x, holds⟩ := some'
    rw [tsum_eq_single x fun other different => ite_eq_right fun holds' =>
      different (holds'.2.source_unique holds.2), ite_eq_left holds, ite_eq_left ⟨x, holds⟩]
  · rw [ite_eq_right some', mul_zero, tsum_eq_zero_iff]
    exact fun x => ite_eq_right fun holds => some' ⟨x, holds⟩

/-- **The probability of a place factors.** It is the reach weight of the program
history times a weight of the record. -/
theorem Laws.exists_weight (laws : D.Laws) {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF D.Way} (positive : ∀ x, M.historyReachWeight program x ≠ 0)
    (placed : ∀ n x d, D.chainLaw program lottery n (some (x, d)) ≠ 0 →
      ∃ h, D.place h = some (x, d)) (n : ℕ) :
    ∃ weight : D.Record → ℝ≥0∞, ∀ x d, D.Fits x d →
      D.chainLaw program lottery n (some (x, d)) = M.historyReachWeight program x * weight d := by
  classical
  induction n with
  | zero =>
      obtain ⟨start, begins, _, only⟩ := laws.start
      refine ⟨fun d => if d = start then 1 else 0, fun x d fits => ?_⟩
      rw [show D.chainLaw program lottery 0 = PMF.pure (D.place E.initHistory) from rfl, begins,
        PMF.pure_apply]
      by_cases same : d = start
      · subst same
        rw [only x fits, historyReachWeight_initHistory]
        simp
      · simp [same]
  | succ n ih =>
      obtain ⟨weight, factors⟩ := ih
      let term (y : T.History) (d' d : D.Record) : ℝ≥0∞ :=
        if D.Over d then (if d' = d then weight d else 0) else
          ∑' p, D.moves lottery d p * if ∃ x, D.Fits x d ∧ p.Leads x y d' then weight d else 0
      have total (y : T.History) (d' : D.Record) (fits : D.Fits y d') :
          D.chainLaw program lottery (n + 1) (some (y, d')) =
            M.historyReachWeight program y * ∑' d, term y d' d := by
        rw [chainLaw_succ, PMF.bind_apply, ← (Option.some_injective _).tsum_eq (by
            rintro (_ | place) nonzero
            · exact (nonzero (by simp [chain])).elim
            · exact ⟨place, rfl⟩),
          tsum_prod', tsum_comm, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun d => ?_
        by_cases ended : D.Over d
        · simp only [term, chain, ended, ↓reduceIte, PMF.pure_apply, Option.some.injEq,
            Prod.mk.injEq]
          rw [tsum_eq_single y fun other different => by simp [Ne.symm different]]
          by_cases same : d' = d
          · subst same
            simp [factors y d' fits]
          · simp [same]
        · simp only [term, chain, ended, ↓reduceIte, PMF.bind_apply, ← ENNReal.tsum_mul_left]
          rw [tsum_comm]
          refine tsum_congr fun p => ?_
          by_cases member : D.moves lottery d p = 0
          · simp [member]
          · rw [mul_left_comm, ← carried laws (placed n) positive factors ended
              ((PMF.mem_support_iff _ _).mpr member) y d', ← ENNReal.tsum_mul_left]
            exact tsum_congr fun x => mul_left_comm _ _ _
      have same (y y' : T.History) (d' d : D.Record) (fits : D.Fits y d') (fits' : D.Fits y' d') :
          term y d' d = term y' d' d := by
        simp only [term]
        split_ifs with ended
        · rfl
        · rfl
        · refine tsum_congr fun p => ?_
          by_cases member : D.moves lottery d p = 0
          · simp [member]
          · have onward {y y' : T.History} (fits' : D.Fits y' d') (nonzero : weight d ≠ 0) :
                (∃ x, D.Fits x d ∧ p.Leads x y d') → ∃ x, D.Fits x d ∧ p.Leads x y' d' := by
              rintro ⟨x, fitsBefore, leads⟩
              have reached : D.chainLaw program lottery n (some (x, d)) ≠ 0 := by
                rw [factors x d fitsBefore]
                exact mul_ne_zero (positive x) nonzero
              obtain ⟨h, here⟩ := placed n x d reached
              exact laws.recalls (possible_of_mem here
                (fun terminal => ended ⟨h, x, here, terminal⟩)
                ((PMF.mem_support_iff _ _).mpr member)) leads fits'
            by_cases nonzero : weight d = 0
            · simp [nonzero]
            · rw [ite_congr (propext ⟨onward fits' nonzero, onward fits nonzero⟩)
                (fun _ => rfl) fun _ => rfl]
      refine ⟨fun d' => if fitting : ∃ y, D.Fits y d' then ∑' d, term fitting.choose d' d else 0,
        fun y d' fits => ?_⟩
      have fitting : ∃ y, D.Fits y d' := ⟨y, fits⟩
      refine (total y d' fits).trans (congrArg _ (Eq.trans ?_ (dite_eq_left fitting).symm))
      exact tsum_congr fun d => same _ _ _ _ fits fitting.choose_spec

end GameTheory.Protocol.InformationModel.Delivery
