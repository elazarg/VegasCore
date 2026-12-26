module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.BehavioralContinuity

@[expose] public section

/-! # Relative likelihoods at information sites with common ancestral histories

The probabilities of the histories of a site that descend from one history are in proportion to
the continuations from there, also off the equilibrium path
(`GameTheory.Protocol.InformationModel.belief_mul_reach_from_common_ancestor`). Two sites are
compared in the same way. If only a lottery decides which of the two is reached, then the beliefs
about the past are the same at both
(`GameTheory.Protocol.InformationModel.belief_map_eq_of_proportional_continuation`).
-/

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

open Classical in
/-- The mark of a history if the player is at the information site, and nothing elsewhere. -/
def InformationSite.sighting {β : Type*} {who : ι} (site : M.InformationSite who)
    (mark : E.History → β) (h : E.History) : Option β :=
  if M.infoOf who h.trace = site.1 then some (mark h) else none

omit [E.FiniteMovers] in
theorem InformationSite.sighting_eq_some {β : Type*} {who : ι} {site : M.InformationSite who}
    {mark : E.History → β} {h : E.History} {b : β} :
    site.sighting M mark h = some b ↔ M.infoOf who h.trace = site.1 ∧ mark h = b := by
  unfold sighting
  split <;> simp_all

open Classical in
/-- At a site whose histories all have one depth, the weight of a mark is the probability to be
at the site with this mark at this depth. -/
theorem InformationSite.sighting_weight {β : Type*} {who : ι} (site : M.InformationSite who)
    (mark : E.History → β) (depth : ℕ)
    (deep : ∀ h : M.InformationHistory who site.1, h.1.trace.length = depth)
    (p : ∀ i, M.BehavioralPolicy i) (b : β) :
    (∑' h : M.InformationHistory who site.1,
        if b = mark h.1 then M.historyReachWeight p h.1 else 0) =
      ((M.runBehavioral p depth).map (site.sighting M mark)) (some b) := by
  rw [PMF.map_apply, ← tsum_subtype_eq_of_support_subset
    (s := {h : E.History | M.infoOf who h.trace = site.1})]
  · refine tsum_congr fun h => ?_
    have here : M.infoOf who h.1.trace = site.1 := h.2
    simp only [sighting, here, ↓reduceIte, Option.some.injEq, historyReachWeight, deep h]
  · intro h present
    by_contra elsewhere
    have away : M.infoOf who h.trace ≠ site.1 := elsewhere
    simp [sighting, away] at present

/-- **Two sites after the same past have the same beliefs about it.** All histories of the two
sites have one depth. If from every history at an earlier depth, the probabilities to be at the
first site and at the second one, with any given mark, have a fixed ratio under every profile, then
consistent beliefs at the two sites give the marks the same probabilities. Neither site needs to
be on the equilibrium path. -/
theorem belief_map_eq_of_proportional_continuation
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) {who : ι}
    (first second : M.InformationSite who) {β : Type*} (mark : E.History → β) (early late : ℕ)
    (firstDepth : ∀ h : M.InformationHistory who first.1, h.1.trace.length = early + late)
    (secondDepth : ∀ h : M.InformationHistory who second.1, h.1.trace.length = early + late)
    {left right : ℝ≥0∞} (leftPos : left ≠ 0) (leftFinite : left ≠ ⊤) (rightPos : right ≠ 0)
    (rightFinite : right ≠ ⊤)
    (proportional : ∀ (p : ∀ i, M.BehavioralPolicy i) (root : E.History),
      root.trace.length = early → ∀ b,
        left * ((M.runBehavioralFrom p late root).map (first.sighting M mark)) (some b) =
          right * ((M.runBehavioralFrom p late root).map (second.sighting M mark)) (some b)) :
    (a.belief who first).map (fun h => mark h.1) =
      (a.belief who second).map fun h => mark h.1 := by
  classical
  let weight (site : M.InformationSite who) (p : ∀ i, M.BehavioralPolicy i) (b : β) :=
    ∑' h : M.InformationHistory who site.1,
      if b = mark h.1 then M.historyReachWeight p h.1 else 0
  have ratio (p) (b : β) : left * weight first p b = right * weight second p b := by
    unfold weight
    rw [first.sighting_weight M mark _ firstDepth, second.sighting_weight M mark _ secondDepth]
    unfold runBehavioral
    rw [M.runBehavioralFrom_add, PMF.map_bind, PMF.map_bind, PMF.bind_apply, PMF.bind_apply,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun root => ?_
    by_cases reached : root ∈ (M.runBehavioralFrom p early E.initHistory).support
    · rw [mul_left_comm, mul_left_comm right]
      congr 1
      by_cases depth : root.trace.length = early
      · exact proportional p root depth b
      · have bound : root.trace.length ≤ early := by
          simpa [ExecutionProtocol.initHistory, ExecutionProtocol.Trace.length] using
            (M.runBehavioralFrom_reachesWithin p early E.initHistory root
              reached).trace_length_le_add
        have ended : E.terminal root.state :=
          (E.runRandomizedFor_terminal_or_length (M.randomizedChooser p) early E.initHistory root
            reached).resolve_right fun long => depth (bound.antisymm (by
              simpa [ExecutionProtocol.initHistory, ExecutionProtocol.Trace.length] using long))
        have never (site : M.InformationSite who)
            (deep : ∀ h : M.InformationHistory who site.1, h.1.trace.length = early + late) :
            ((M.runBehavioralFrom p late root).map (site.sighting M mark)) (some b) = 0 := by
          rw [M.runBehavioralFrom_of_terminal p late ended, PMF.pure_map, PMF.pure_apply_of_ne]
          intro here
          have at_ := deep ⟨root, ((InformationSite.sighting_eq_some M).mp here.symm).1⟩
          change root.trace.length = early + late at at_
          omega
        rw [never first firstDepth, never second secondDepth, mul_zero, mul_zero]
    · rw [(PMF.apply_eq_zero_iff ..).mpr reached, zero_mul, zero_mul, mul_zero, mul_zero]
  have total (site : M.InformationSite who) (p) :
      ∑' b, weight site p b = M.informationMass p who site := by
    unfold weight informationMass
    rw [tsum_comm]
    exact tsum_congr fun h => tsum_ite_eq (mark h.1) _
  have masses (p) : left * M.informationMass p who first =
      right * M.informationMass p who second := by
    rw [← total, ← total, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    exact tsum_congr (ratio p)
  obtain ⟨seq, approx, conv⟩ := consistent
  have same (n : ℕ) : ((seq n).belief who first).map (fun h => mark h.1) =
      ((seq n).belief who second).map fun h => mark h.1 := by
    obtain ⟨mixed, bayes⟩ := approx n
    have law (site : M.InformationSite who) (b : β) :
        (((seq n).belief who site).map fun h => mark h.1) b =
          weight site (seq n).strategy b / M.informationMass (seq n).strategy who site := by
      unfold weight
      rw [PMF.map_apply, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      refine tsum_congr fun h => ?_
      rw [bayes who site (M.informationMass_pos_of_fullSupport (seq n).strategy mixed who site) h,
        div_eq_mul_inv, ite_mul, zero_mul]
    ext b
    rw [law, law, ← ENNReal.mul_div_mul_left _ _ leftPos leftFinite, ratio, masses,
      ENNReal.mul_div_mul_left _ _ rightPos rightFinite]
  have limit := (conv.belief who first).map fun h => mark h.1
  simp only [same] at limit
  exact limit.unique ((conv.belief who second).map fun h => mark h.1)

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
