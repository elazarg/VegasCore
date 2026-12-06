module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.BehavioralContinuity

@[expose] public section

/-! # Relative likelihoods at two information sites with common ancestral histories -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open GameTheory.Math.Probability ExecutionProtocol Filter
open scoped ENNReal

variable {ι : Type} {E : ExecutionProtocol ι} [E.FiniteMovers] (M : InformationModel E)

/-- A descendant's reach probability factors into the reach of its ancestor and
the probability of its exact continuation from that ancestor. -/
theorem reachWeight_via_ancestor (p : ∀ i, M.BehavioralPolicy i) (root leaf : E.History)
    (ancestry : E.HistoryReaches root leaf) :
    M.historyReachWeight p leaf = M.historyReachWeight p root *
      M.runBehavioralFrom p (leaf.trace.length - root.trace.length) root leaf := by
  classical
  obtain ⟨fuel, path⟩ := ancestry
  have depth := path.trace_length_le
  change M.runBehavioralFrom p leaf.trace.length E.initHistory leaf = _
  conv_lhs => rw [show leaf.trace.length = root.trace.length +
    (leaf.trace.length - root.trace.length) by omega, M.runBehavioralFrom_add, PMF.bind_apply]
  apply tsum_eq_single root
  intro other different
  by_contra nonzero
  obtain ⟨before, after⟩ := mul_ne_zero_iff.mp nonzero
  exact different (M.eq_of_runBehavioral_support_and_cone p root other leaf
    ((PMF.mem_support_iff ..).2 before) ((PMF.mem_support_iff ..).2 after) ⟨fuel, path⟩)

variable [Finite ι]
  [∀ who (site : M.InformationSite who), Finite (M.Choice who site.1)]

/-- Conditional odds below one public prefix survive even when that prefix has
zero equilibrium probability. Cross multiplication also covers zero-probability leaves. -/
theorem belief_mul_reach_from_common_ancestor (transitions : E.FiniteTransitions)
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) (who : ι)
    (site : M.InformationSite who) (root : E.History)
    (ancestry : ∀ h : M.InformationHistory who site.1, E.HistoryReaches root h.1)
    (h k : M.InformationHistory who site.1) :
    a.belief who site k * M.runBehavioralFrom a.strategy
      (h.1.trace.length - root.trace.length) root h.1 =
    a.belief who site h * M.runBehavioralFrom a.strategy
      (k.1.trace.length - root.trace.length) root k.1 := by
  classical
  let step (b : M.BehavioralAssessment) (j : M.InformationHistory who site.1) :=
    M.runBehavioralFrom b.strategy (j.1.trace.length - root.trace.length) root j.1
  obtain ⟨seq, approx, conv⟩ := consistent
  have identity (n : ℕ) : (seq n).belief who site k * step (seq n) h =
      (seq n).belief who site h * step (seq n) k := by
    obtain ⟨mixed, bayes⟩ := approx n
    have pos := M.informationMass_pos_of_fullSupport (seq n).strategy mixed who site
    rw [bayes who site pos, bayes who site pos,
      M.reachWeight_via_ancestor _ root k.1 (ancestry k),
      M.reachWeight_via_ancestor _ root h.1 (ancestry h)]
    simp only [step, div_eq_mul_inv]
    ring
  have next (j : M.InformationHistory who site.1) :
      Tendsto (fun n => (step (seq n) j).toReal) atTop (nhds (step a j).toReal) := by
    have tend := M.runBehavioralFrom_expect_tendsto transitions (fun n => (seq n).strategy)
      a.strategy conv.strategy (fun z => if j.1 = z then 1 else 0)
      (j.1.trace.length - root.trace.length) root
    simpa only [expect_ite_eq, mul_one, step] using tend
  have left := ((conv.belief who site).toReal k).mul (next h)
  have right := ((conv.belief who site).toReal h).mul (next k)
  have same (n : ℕ) := congrArg ENNReal.toReal (identity n)
  simp only [ENNReal.toReal_mul] at same
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (PMF.apply_ne_top _ _)) (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))).mp
  simpa only [ENNReal.toReal_mul] using tendsto_nhds_unique (left.congr same) right

/-- If play from a public prefix reaches this information site for sure, its
conditional law is the assessed belief, including at off-equilibrium prefixes. -/
theorem belief_eq_of_common_ancestor (transitions : E.FiniteTransitions)
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) (who : ι)
    (site : M.InformationSite who) (root : E.History)
    (ancestry : ∀ h : M.InformationHistory who site.1, E.HistoryReaches root h.1)
    (conditional : PMF (M.InformationHistory who site.1))
    (law : ∀ h : M.InformationHistory who site.1, conditional h =
      M.runBehavioralFrom a.strategy (h.1.trace.length - root.trace.length) root h.1) :
    a.belief who site = conditional := by
  ext h
  have products (k : M.InformationHistory who site.1) :
      a.belief who site k * conditional h = a.belief who site h * conditional k := by
    simpa only [law] using M.belief_mul_reach_from_common_ancestor transitions a antichain
      consistent who site root ancestry h k
  have total : (∑' k, a.belief who site k * conditional h) =
      ∑' k, a.belief who site h * conditional k := tsum_congr products
  simpa only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, PMF.tsum_coe,
    one_mul, mul_one] using total.symm

/-- If all histories in an information set descend from one prefix, every
history reached with positive conditional probability from that prefix has
positive assessed belief. The prefix itself may have zero equilibrium reach. -/
theorem belief_support_from_common_ancestor (transitions : E.FiniteTransitions)
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) (who : ι)
    (site : M.InformationSite who) (root : E.History)
    (ancestry : ∀ h : M.InformationHistory who site.1, E.HistoryReaches root h.1)
    (h : M.InformationHistory who site.1)
    (possible : h.1 ∈ (M.runBehavioralFrom a.strategy
      (h.1.trace.length - root.trace.length) root).support) :
    h ∈ (a.belief who site).support := by
  classical
  obtain ⟨k, positive⟩ := (a.belief who site).support_nonempty
  have equal := congrArg ENNReal.toReal (M.belief_mul_reach_from_common_ancestor
    transitions a antichain consistent who site root ancestry h k)
  simp only [ENNReal.toReal_mul] at equal
  by_contra excluded
  rw [(PMF.apply_eq_zero_iff ..).mpr excluded, ENNReal.toReal_zero, zero_mul] at equal
  exact (mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp positive) (PMF.apply_ne_top _ _))
    (ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp possible) (PMF.apply_ne_top _ _))).ne' equal

/-- Consistent beliefs at two sites cannot both give positive mass to the crossed
histories if each matching history is conditionally reachable and a crossed one
is impossible. The two ancestral histories may themselves have zero equilibrium
probability. No common rate of perturbation, or common decision depth, is required. -/
theorem cross_site_belief_zero (transitions : E.FiniteTransitions)
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) (who : ι)
    (first second : M.InformationSite who) (x y : E.History)
    (xf yf : M.InformationHistory who first.1) (xs ys : M.InformationHistory who second.1)
    (axf : E.HistoryReaches x xf.1) (ayf : E.HistoryReaches y yf.1)
    (axs : E.HistoryReaches x xs.1) (ays : E.HistoryReaches y ys.1)
    (firstPossible : xf.1 ∈ (M.runBehavioralFrom a.strategy
      (xf.1.trace.length - x.trace.length) x).support)
    (secondPossible : ys.1 ∈ (M.runBehavioralFrom a.strategy
      (ys.1.trace.length - y.trace.length) y).support)
    (impossible : yf.1 ∉ (M.runBehavioralFrom a.strategy
      (yf.1.trace.length - y.trace.length) y).support) :
    a.belief who first yf = 0 ∨ a.belief who second xs = 0 := by
  classical
  obtain ⟨seq, approx, conv⟩ := consistent
  let step (b : M.BehavioralAssessment) (h k : E.History) :=
    M.runBehavioralFrom b.strategy (k.trace.length - h.trace.length) h k
  let left (b : M.BehavioralAssessment) := b.belief who first yf * b.belief who second xs *
    (step b x xf.1 * step b y ys.1)
  let right (b : M.BehavioralAssessment) := b.belief who first xf * b.belief who second ys *
    (step b y yf.1 * step b x xs.1)
  have identity (n : ℕ) : left (seq n) = right (seq n) := by
    obtain ⟨mixed, bayes⟩ := approx n
    have pos (s) := M.informationMass_pos_of_fullSupport (seq n).strategy mixed who s
    unfold left right
    rw [bayes who first (pos first), bayes who first (pos first),
      bayes who second (pos second), bayes who second (pos second)]
    rw [M.reachWeight_via_ancestor _ x xf.1 axf, M.reachWeight_via_ancestor _ y yf.1 ayf,
      M.reachWeight_via_ancestor _ x xs.1 axs, M.reachWeight_via_ancestor _ y ys.1 ays]
    simp only [step, div_eq_mul_inv]
    ring
  have next (h k : E.History) : Tendsto (fun n => (step (seq n) h k).toReal) atTop
      (nhds (step a h k).toReal) := by
    have tend := M.runBehavioralFrom_expect_tendsto transitions (fun n => (seq n).strategy)
      a.strategy conv.strategy (fun z => if k = z then 1 else 0)
      (k.trace.length - h.trace.length) h
    simpa only [expect_ite_eq, mul_one, step] using tend
  have l := (((conv.belief who first).toReal yf).mul ((conv.belief who second).toReal xs)).mul
    ((next x xf.1).mul (next y ys.1))
  have r := (((conv.belief who first).toReal xf).mul ((conv.belief who second).toReal ys)).mul
    ((next y yf.1).mul (next x xs.1))
  have lhs : Tendsto (fun n => (left (seq n)).toReal) atTop (nhds (left a).toReal) := by
    simpa only [left, ENNReal.toReal_mul] using l
  have rhs : Tendsto (fun n => (right (seq n)).toReal) atTop (nhds (right a).toReal) := by
    simpa only [right, ENNReal.toReal_mul] using r
  simp only [identity] at lhs
  have eq := tendsto_nhds_unique lhs rhs
  have zero : step a y yf.1 = 0 := (PMF.apply_eq_zero_iff ..).2 impossible
  have pos₁ : (step a x xf.1).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 firstPossible) (PMF.apply_ne_top _ _)).ne'
  have pos₂ : (step a y ys.1).toReal ≠ 0 :=
    (ENNReal.toReal_pos ((PMF.mem_support_iff ..).1 secondPossible) (PMF.apply_ne_top _ _)).ne'
  simp only [left, right, zero, zero_mul, mul_zero, ENNReal.toReal_zero,
    ENNReal.toReal_mul, mul_eq_zero, pos₁, pos₂, or_self, or_false] at eq
  rcases eq with h | h
  · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (PMF.apply_ne_top _ _))
  · exact Or.inr ((ENNReal.toReal_eq_zero_iff _).mp h |>.resolve_right (PMF.apply_ne_top _ _))

end GameTheory.Protocol.InformationModel
