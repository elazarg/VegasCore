module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Trembles

@[expose] public section

/-! # Consistent beliefs in a delivered game

Take fully mixed play that follows a program and lotteries over ways up to trembles,
and let the trembles vanish faster than any turn is reached. At a turn, the limit
belief is then a product: the player's belief in the program, and a belief about the
record that all turns with the same key share
(`GameTheory.Protocol.InformationModel.Delivery.Approach.exists_hidden_belief`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel.Delivery

open ExecutionProtocol Math.Probability Filter
open scoped ENNReal

variable {ι : Type*} {T E : ExecutionProtocol ι} {M : InformationModel T}
  {N : InformationModel E} {D : Delivery M N}

section Product

variable {X R : Type*}

/-- A law on places is a product if its rows are proportional to one law. -/
theorem eq_bind_of_proportional [Nonempty R] {joint : PMF (Option (X × R))} {law : PMF X}
    (never : joint none = 0) (proportional : ∀ x y r,
      joint (some (x, r)) * law y = joint (some (y, r)) * law x) :
    joint = law.bind fun x =>
      (joint.map fun place => (place.map Prod.snd).getD (Classical.arbitrary R)).map
        fun r => some (x, r) := by
  classical
  have column (r : R) : joint.map (fun place => (place.map Prod.snd).getD
      (Classical.arbitrary R)) r = ∑' x, joint (some (x, r)) := by
    rw [PMF.map_apply, ← (Option.some_injective (X × R)).tsum_eq (by
      rintro (_ | place) nonzero
      · exact (nonzero (by simp [never])).elim
      · exact ⟨place, rfl⟩), tsum_prod']
    refine tsum_congr fun x => ?_
    simp only [Option.map_some, Option.getD_some]
    exact (tsum_eq_single r fun other different => ite_eq_right (Ne.symm different)).trans
      (ite_eq_left rfl)
  ext place
  rw [PMF.bind_apply]
  rcases place with _ | ⟨x, r⟩
  · rw [never]
    refine (tsum_eq_zero_iff.mpr fun x => ?_).symm
    rw [PMF.map_apply]
    simp
  · rw [tsum_eq_single x fun other different => by
      rw [PMF.map_apply]
      simp [Ne.symm different]]
    rw [PMF.map_apply, tsum_eq_single r fun other different => by simp [Ne.symm different],
      ite_eq_left rfl, column, ← ENNReal.tsum_mul_left]
    calc _ = joint (some (x, r)) * ∑' y, law y := by rw [PMF.tsum_coe, mul_one]
      _ = _ := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun y => (proportional x y r).trans (mul_comm _ _)

/-- Two products whose entries can be exchanged have the same second factor. -/
theorem eq_of_exchange {law law' : PMF X} {hidden hidden' : PMF R}
    (exchange : ∀ x x' r r', law x * hidden r * (law' x' * hidden' r') =
      law' x' * hidden' r * (law x * hidden r')) : hidden = hidden' := by
  obtain ⟨x, member⟩ := law.support_nonempty
  obtain ⟨x', member'⟩ := law'.support_nonempty
  ext r
  have entry (r' : R) : hidden r * hidden' r' = hidden' r * hidden r' := by
    have same := exchange x x' r r'
    have nonzero : law x * law' x' ≠ 0 := mul_ne_zero member member'
    have finite : law x * law' x' ≠ ⊤ :=
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
    refine (ENNReal.mul_right_inj nonzero finite).mp ?_
    calc _ = law x * hidden r * (law' x' * hidden' r') := by ring
      _ = _ := same
      _ = _ := by ring
  calc hidden r = ∑' r', hidden r * hidden' r' := by
        rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    _ = ∑' r', hidden' r * hidden r' := tsum_congr entry
    _ = hidden' r := by rw [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]

end Product

section Visits

variable [E.FiniteMovers]

/-- The expected number of visits to a place before the horizon. -/
def visits (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i) (horizon : ℕ)
    (place : T.History × D.Record) : ℝ≥0∞ :=
  ∑ n ∈ Finset.range horizon, D.placeLaw profile n (some place)

open Classical in
/-- Visits to a running place add up the reach weights of its histories. -/
theorem tsum_reach_eq_visits (profile : (i : ι) → N.BehavioralPolicy i) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) {place : T.History × D.Record}
    (running : ∀ h, D.place h = some place → ¬ E.terminal h.state) :
    ∑' h, (if some place = D.place h then N.historyReachWeight profile h else 0) =
      D.visits profile horizon place := by
  simp only [visits, placeLaw, PMF.map_apply]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun h => ?_
  split_ifs with here
  · have going := running h here.symm
    rw [Finset.sum_eq_single h.trace.length]
    · rfl
    · exact fun n _ different =>
        N.runBehavioral_prob_eq_zero_of_length_ne profile n h going (Ne.symm different)
    · intro beyond
      exact (going (bounded _ h.trace (by simpa using beyond))).elim
  · simp

end Visits

variable [DecidableEq ι] [T.FiniteMovers] [E.FiniteMovers]

/-- Visits factor, up to the trembles. -/
theorem Laws.exists_visits_weight (laws : D.Laws) {weight : ℝ} {nonnegative : 0 ≤ weight}
    {small : weight < 1} {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (trembles : D.Trembles weight nonnegative small.le profile program lottery)
    (positive : ∀ x, M.historyReachWeight program x ≠ 0) (horizon : ℕ) :
    ∃ total : D.Record → ℝ≥0∞, ∀ x d, D.Fits x d →
      D.visits profile horizon (x, d) ≤ M.historyReachWeight program x * total d ∧
        ENNReal.ofReal (1 - weight) ^ horizon * (M.historyReachWeight program x * total d) ≤
          D.visits profile horizon (x, d) := by
  have nonzero : ENNReal.ofReal (1 - weight) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have placed (n : ℕ) (x : T.History) (d : D.Record)
      (reached : D.chainLaw program lottery n (some (x, d)) ≠ 0) :
      ∃ h, D.place h = some (x, d) := by
    refine placed_of_placeLaw_ne_zero (profile := profile) (n := n) fun zero => ?_
    have below := laws.le_placeLaw trembles n (x, d)
    rw [zero, nonpos_iff_eq_zero] at below
    exact mul_ne_zero (pow_ne_zero n nonzero) reached below
  choose part factors using laws.exists_weight positive placed
  refine ⟨fun d => ∑ n ∈ Finset.range horizon, part n d, fun x d fits => ⟨?_, ?_⟩⟩
  · rw [visits, Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ =>
      (laws.placeLaw_le trembles n (x, d)).trans (factors n x d fits).le
  · rw [visits, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n member => ?_
    rw [← factors n x d fits]
    refine le_trans (mul_le_mul_left ?_ _) (laws.le_placeLaw trembles n (x, d))
    exact pow_le_pow_of_le_one zero_le (ENNReal.ofReal_le_one.mpr (by linarith))
      (Finset.mem_range.mp member).le

/-- What the player believes about the place. -/
def placeBelief (D : Delivery M N) (assessment : N.BehavioralAssessment) {i : ι}
    (site : N.InformationSite i) : PMF (Option (T.History × D.Record)) :=
  (assessment.belief i site).map fun h => D.place h.1

omit [T.FiniteMovers] in
/-- By Bayes' rule, the belief in a place is its share of the visits. -/
theorem Laws.placeBelief_mul_mass (laws : D.Laws) {assessment : N.BehavioralAssessment}
    {antichain : N.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent N assessment antichain) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) {i : ι} {site : N.InformationSite i}
    (reached : 0 < N.informationMass assessment.strategy i site)
    {h : E.History} {x x' : T.History} {d d' : D.Record} (acts : D.Acting i h x d)
    (here : N.infoOf i h.trace = site.1) (alike : M.infoOf i x'.trace = M.infoOf i x.trace)
    (turn : D.turn d' = some i) (key : D.keyOf d' = D.keyOf d) :
    D.placeBelief assessment site (some (x', d')) * N.informationMass assessment.strategy i site =
      D.visits assessment.strategy horizon (x', d') := by
  classical
  have finite : N.informationMass assessment.strategy i site ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (N.informationMass_le_one _ i site (antichain i site))
  have running (h' : E.History) (placed : D.place h' = some (x', d')) :
      ¬ E.terminal h'.state := (laws.acting ⟨placed, turn⟩).1
  have inside : Function.support (fun h' => if some (x', d') = D.place h' then
      N.historyReachWeight assessment.strategy h' else 0) ⊆
      Set.range (Subtype.val : N.InformationHistory i site.1 → E.History) := by
    intro h' nonzero
    have placed : D.place h' = some (x', d') := by
      by_contra different
      exact nonzero (ite_eq_right (Ne.symm different))
    exact ⟨⟨h', (laws.tells acts ⟨placed, turn⟩ alike key).trans here⟩, rfl⟩
  rw [← tsum_reach_eq_visits assessment.strategy bounded running, placeBelief, PMF.map_apply,
    ← ENNReal.tsum_mul_right, ← Subtype.val_injective.tsum_eq inside]
  refine tsum_congr fun h' => ?_
  split_ifs with same
  · rw [bayes i site reached h', ENNReal.div_mul_cancel reached.ne' finite]
  · rw [zero_mul]

omit [T.FiniteMovers] in
/-- A place the player believes in at a turn is a turn. -/
theorem Laws.acting_of_placeBelief (laws : D.Laws) {assessment : N.BehavioralAssessment} {i : ι}
    {site : N.InformationSite i} (own : D.Own i site.1) {x : T.History} {d : D.Record}
    (believed : D.placeBelief assessment site (some (x, d)) ≠ 0) :
    ∃ h, D.Acting i h x d ∧ N.infoOf i h.trace = site.1 := by
  obtain ⟨h₀, x₀, d₀, acts, info⟩ := own
  obtain ⟨h, _, placed⟩ :=
    (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr believed)
  exact ⟨h.1, ⟨placed, laws.aware acts placed (h.2.trans info.symm)⟩, h.2⟩

omit [T.FiniteMovers] in
/-- At a turn the player also has a decision in the program. -/
theorem Laws.isDecisionInfo (laws : D.Laws) {i : ι} {info : N.InfoState i} (own : D.Own i info) :
    M.IsDecisionInfo i (D.view i info) := by
  obtain ⟨h, x, d, acts, rfl⟩ := own
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  obtain ⟨site, same⟩ := M.exists_informationSite_of_active i x going active
  rw [laws.view_eq acts, ← same]
  exact site.2

/-- What the player believes about the program's history. -/
def programBelief (assessment : M.BehavioralAssessment) {i : ι} (site : M.InformationSite i) :
    PMF T.History :=
  (assessment.belief i site).map Subtype.val

omit [DecidableEq ι] in
theorem programBelief_mul_mass {assessment : M.BehavioralAssessment}
    {antichain : M.DecisionInformationAntichain}
    (bayes : BehavioralAssessment.IsBayesConsistent M assessment antichain) {i : ι}
    {site : M.InformationSite i} (reached : 0 < M.informationMass assessment.strategy i site)
    {x : T.History} (here : M.infoOf i x.trace = site.1) :
    programBelief assessment site x * M.informationMass assessment.strategy i site =
      M.historyReachWeight assessment.strategy x := by
  have finite : M.informationMass assessment.strategy i site ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (M.informationMass_le_one _ i site (antichain i site))
  rw [programBelief, pmf_map_apply_of_injective _ Subtype.val_injective ⟨x, here⟩,
    bayes i site reached ⟨x, here⟩, ENNReal.div_mul_cancel reached.ne' finite]

omit [DecidableEq ι] [T.FiniteMovers] in
theorem infoOf_of_programBelief {assessment : M.BehavioralAssessment} {i : ι}
    {site : M.InformationSite i} {x : T.History}
    (believed : programBelief assessment site x ≠ 0) : M.infoOf i x.trace = site.1 := by
  obtain ⟨h, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ((PMF.mem_support_iff _ _).mpr believed)
  exact h.2

/-- Trembling play of a program that approaches an assessment of the delivered game. -/
structure Approach (D : Delivery M N) (remembers : M.DecisionInformationAntichain)
    (remembers' : N.DecisionInformationAntichain) (source : M.BehavioralAssessment)
    (limit : N.BehavioralAssessment) where
  program : ℕ → M.BehavioralAssessment
  play : ℕ → N.BehavioralAssessment
  weight : ℕ → ℝ
  lotteries : ℕ → D.Key → PMF D.Way
  nonnegative : ∀ n, 0 ≤ weight n
  small : ∀ n, weight n < 1
  vanishes : Tendsto weight atTop (nhds 0)
  programMixed : ∀ n, (program n).IsFullyMixed
  programBayes : ∀ n, BehavioralAssessment.IsBayesConsistent M (program n) remembers
  programTends : BehavioralAssessmentConvergesPointwise program source
  playMixed : ∀ n, (play n).IsFullyMixed
  playBayes : ∀ n, BehavioralAssessment.IsBayesConsistent N (play n) remembers'
  playTends : BehavioralAssessmentConvergesPointwise play limit
  trembles : ∀ n, D.Trembles (weight n) (nonnegative n) (small n).le (play n).strategy
    (program n).strategy (lotteries n)
  rare : ∀ i (site : N.InformationSite i), D.Own i site.1 → Tendsto (fun n =>
    ENNReal.ofReal (weight n) / N.informationMass (play n).strategy i site) atTop (nhds 0)

namespace Approach

variable {remembers : M.DecisionInformationAntichain}
  {remembers' : N.DecisionInformationAntichain} {source : M.BehavioralAssessment}
  {limit : N.BehavioralAssessment} (A : Approach D remembers remembers' source limit)
include A

omit [DecidableEq ι] in
theorem programMass_pos (n : ℕ) {i : ι} (site : M.InformationSite i) :
    0 < M.informationMass (A.program n).strategy i site :=
  M.informationMass_pos_of_fullSupport _ (A.programMixed n) i site

omit [DecidableEq ι] in
theorem playMass_pos (n : ℕ) {i : ι} (site : N.InformationSite i) :
    0 < N.informationMass (A.play n).strategy i site :=
  N.informationMass_pos_of_fullSupport _ (A.playMixed n) i site

omit [DecidableEq ι] in
theorem reach_ne_zero (n : ℕ) (x : T.History) :
    M.historyReachWeight (A.program n).strategy x ≠ 0 :=
  (M.historyReachWeight_pos_of_fullSupport _ (A.programMixed n) x).ne'

omit [DecidableEq ι] in
theorem factor_tends (horizon : ℕ) :
    Tendsto (fun n => ENNReal.ofReal (1 - A.weight n) ^ horizon) atTop (nhds 1) := by
  have base : Tendsto (fun n => ENNReal.ofReal (1 - A.weight n)) atTop (nhds 1) := by
    simpa using ENNReal.tendsto_ofReal (tendsto_const_nhds (x := (1 : ℝ)).sub A.vanishes)
  simpa using ENNReal.Tendsto.pow (n := horizon) base

/-- At every step of the approach, the beliefs in two places with one record are nearly
proportional to the beliefs in the program. -/
theorem proportional (laws : D.Laws) {horizon : ℕ} (bounded : E.BoundedHorizon horizon) (n : ℕ)
    {i : ι} {site : N.InformationSite i} (own : D.Own i site.1) (x y : T.History) (d : D.Record) :
    ENNReal.ofReal (1 - A.weight n) ^ horizon * (D.placeBelief (A.play n) site (some (x, d)) *
        programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ y) ≤
      D.placeBelief (A.play n) site (some (y, d)) *
        programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ x := by
  by_cases first : D.placeBelief (A.play n) site (some (x, d)) = 0
  · simp [first]
  by_cases second : programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ y = 0
  · simp [second]
  obtain ⟨h, acts, here⟩ := laws.acting_of_placeBelief own first
  have info : M.infoOf i x.trace = D.view i site.1 := by rw [← laws.view_eq acts, here]
  have info' : M.infoOf i y.trace = D.view i site.1 := infoOf_of_programBelief second
  obtain ⟨total, bounds⟩ := laws.exists_visits_weight (small := A.small n)
    (A.trembles n) (A.reach_ne_zero n) horizon
  have upper := (bounds x d (laws.knows acts acts rfl rfl)).1
  have lower := (bounds y d (laws.knows acts acts rfl (info'.trans info.symm))).2
  have mass := A.playMass_pos n site
  have mass' := A.programMass_pos n ⟨_, laws.isDecisionInfo own⟩
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site (remembers' i site))
  have finite' := ne_top_of_le_ne_top ENNReal.one_ne_top
    (M.informationMass_le_one (A.program n).strategy i ⟨_, laws.isDecisionInfo own⟩
      (remembers i _))
  have here₁ := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts.2 rfl
  have here₂ := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here
    (info'.trans info.symm) acts.2 rfl
  have there₁ := programBelief_mul_mass (A.programBayes n) mass' info
  have there₂ := programBelief_mul_mass (A.programBayes n) mass' info'
  refine (ENNReal.mul_le_mul_iff_left (mul_ne_zero mass.ne' mass'.ne')
    (ENNReal.mul_ne_top finite finite')).mp ?_
  calc _ = ENNReal.ofReal (1 - A.weight n) ^ horizon *
          ((D.placeBelief (A.play n) site (some (x, d)) *
              N.informationMass (A.play n).strategy i site) *
            (programBelief (A.program n) ⟨_, laws.isDecisionInfo own⟩ y *
              M.informationMass (A.program n).strategy i ⟨_, laws.isDecisionInfo own⟩)) := by ring
    _ ≤ ENNReal.ofReal (1 - A.weight n) ^ horizon *
          (M.historyReachWeight (A.program n).strategy x * total d *
            M.historyReachWeight (A.program n).strategy y) := by
        rw [here₁, there₂]
        exact mul_le_mul_right (mul_le_mul_left upper _) _
    _ = ENNReal.ofReal (1 - A.weight n) ^ horizon *
          (M.historyReachWeight (A.program n).strategy y * total d) *
            M.historyReachWeight (A.program n).strategy x := by ring
    _ ≤ D.visits (A.play n).strategy horizon (y, d) *
          M.historyReachWeight (A.program n).strategy x := mul_le_mul_left lower _
    _ = _ := by
        rw [← here₂, ← there₁]
        ring

/-- At every step of the approach, two turns with one key nearly agree on how likely the
records are. -/
theorem exchange (laws : D.Laws) {horizon : ℕ} (bounded : E.BoundedHorizon horizon) (n : ℕ)
    {i : ι} {site site' : N.InformationSite i} (own : D.Own i site.1) (own' : D.Own i site'.1)
    (same : D.key i site.1 = D.key i site'.1) (x x' : T.History) (d d' : D.Record) :
    ENNReal.ofReal (1 - A.weight n) ^ horizon * ENNReal.ofReal (1 - A.weight n) ^ horizon *
        (D.placeBelief (A.play n) site (some (x, d)) *
          D.placeBelief (A.play n) site' (some (x', d'))) ≤
      D.placeBelief (A.play n) site' (some (x', d)) *
        D.placeBelief (A.play n) site (some (x, d')) := by
  by_cases first : D.placeBelief (A.play n) site (some (x, d)) = 0
  · simp [first]
  by_cases second : D.placeBelief (A.play n) site' (some (x', d')) = 0
  · simp [second]
  obtain ⟨h, acts, here⟩ := laws.acting_of_placeBelief own first
  obtain ⟨h', acts', here'⟩ := laws.acting_of_placeBelief own' second
  have key : D.keyOf d = D.keyOf d' := by
    rw [← laws.key_eq acts, ← laws.key_eq acts', here, here', same]
  obtain ⟨total, bounds⟩ := laws.exists_visits_weight (small := A.small n)
    (A.trembles n) (A.reach_ne_zero n) horizon
  have mass := A.playMass_pos n site
  have mass' := A.playMass_pos n site'
  have finite := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site (remembers' i site))
  have finite' := ne_top_of_le_ne_top ENNReal.one_ne_top
    (N.informationMass_le_one (A.play n).strategy i site' (remembers' i site'))
  have xd := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts.2 rfl
  have xd' := laws.placeBelief_mul_mass (A.playBayes n) bounded mass acts here rfl acts'.2 key.symm
  have x'd := laws.placeBelief_mul_mass (A.playBayes n) bounded mass' acts' here' rfl acts.2 key
  have x'd' := laws.placeBelief_mul_mass (A.playBayes n) bounded mass' acts' here' rfl acts'.2 rfl
  refine (ENNReal.mul_le_mul_iff_left (mul_ne_zero mass.ne' mass'.ne')
    (ENNReal.mul_ne_top finite finite')).mp ?_
  set near := ENNReal.ofReal (1 - A.weight n) ^ horizon
  set reach := M.historyReachWeight (A.program n).strategy
  calc _ = near * near * (D.visits (A.play n).strategy horizon (x, d) *
          D.visits (A.play n).strategy horizon (x', d')) := by
        rw [← xd, ← x'd']
        ring
    _ ≤ near * near * (reach x * total d * (reach x' * total d')) := by
        gcongr
        · exact (bounds x d (laws.knows acts acts rfl rfl)).1
        · exact (bounds x' d' (laws.knows acts' acts' rfl rfl)).1
    _ = near * (reach x' * total d) * (near * (reach x * total d')) := by ring
    _ ≤ D.visits (A.play n).strategy horizon (x', d) *
          D.visits (A.play n).strategy horizon (x, d') := by
        gcongr
        · exact (bounds x' d (laws.knows acts' acts key rfl)).2
        · exact (bounds x d' (laws.knows acts acts' key.symm rfl)).2
    _ = _ := by
        rw [← x'd, ← xd']
        ring

omit [DecidableEq ι] in
theorem placeBelief_tends {i : ι} (site : N.InformationSite i) :
    PMFConvergesPointwise (fun n => D.placeBelief (A.play n) site) (D.placeBelief limit site) :=
  (A.playTends.belief i site).map _

omit [DecidableEq ι] in
theorem programBelief_tends {i : ι} (site : M.InformationSite i) :
    PMFConvergesPointwise (fun n => programBelief (A.program n) site) (programBelief source site) :=
  (A.programTends.belief i site).map _

/-- In the limit a player at a turn is sure that play is regular. -/
theorem placeBelief_none [Finite E.History] (laws : D.Laws) {i : ι} {site : N.InformationSite i}
    (own : D.Own i site.1) : D.placeBelief limit site none = 0 := by
  classical
  let _ : Fintype (N.InformationHistory i site.1) := Fintype.ofFinite _
  have bound (n : ℕ) : D.placeBelief (A.play n) site none ≤
      Fintype.card (N.InformationHistory i site.1) * (ENNReal.ofReal (A.weight n) /
        N.informationMass (A.play n).strategy i site) := by
    rw [placeBelief, PMF.map_apply, tsum_fintype, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.sum_le_card_nsmul _ _ _ fun h _ => ?_
    split_ifs with irregular
    · rw [A.playBayes n i site (A.playMass_pos n site) h]
      exact ENNReal.div_le_div_right
        (laws.reach_le_of_irregular (A.trembles n) irregular.symm (h.2.symm ▸ own)) _
    · exact zero_le
  have vanishing := ENNReal.Tendsto.const_mul
    (a := (Fintype.card (N.InformationHistory i site.1) : ℝ≥0∞)) (A.rare i site own)
    (Or.inr (ENNReal.natCast_ne_top _))
  rw [mul_zero] at vanishing
  exact tendsto_nhds_unique (A.placeBelief_tends site none)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds vanishing
      (fun _ => zero_le) bound)

/-- **What a player believes at a turn.** The belief is a product of what the player
believes in the program, and of a belief about the record that depends on the key only. -/
theorem exists_hidden_belief [Finite E.History] (laws : D.Laws) {horizon : ℕ}
    (bounded : E.BoundedHorizon horizon) :
    ∃ hidden : D.Key → PMF D.Record, ∀ i (site : N.InformationSite i) (own : D.Own i site.1),
      D.placeBelief limit site =
        (programBelief source ⟨_, laws.isDecisionInfo own⟩).bind fun x =>
          (hidden (D.key i site.1)).map fun d => some (x, d) := by
  classical
  obtain ⟨start, _⟩ := laws.start
  have _ : Nonempty D.Record := ⟨start⟩
  let part {i : ι} (site : N.InformationSite i) : PMF D.Record :=
    (D.placeBelief limit site).map fun place =>
      (place.map Prod.snd).getD (Classical.arbitrary D.Record)
  have product {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) :
      D.placeBelief limit site = (programBelief source ⟨_, laws.isDecisionInfo own⟩).bind
        fun x => (part site).map fun d => some (x, d) := by
    refine eq_bind_of_proportional (A.placeBelief_none laws own) fun x y d => ?_
    have half (x y : T.History) : D.placeBelief limit site (some (x, d)) *
        programBelief source ⟨_, laws.isDecisionInfo own⟩ y ≤
          D.placeBelief limit site (some (y, d)) *
            programBelief source ⟨_, laws.isDecisionInfo own⟩ x := by
      have pair (x y : T.History) := ENNReal.Tendsto.mul
        (A.placeBelief_tends site (some (x, d))) (Or.inr (PMF.apply_ne_top _ _))
        (A.programBelief_tends ⟨_, laws.isDecisionInfo own⟩ y) (Or.inr (PMF.apply_ne_top _ _))
      have scaled := ENNReal.Tendsto.mul (A.factor_tends horizon) (Or.inl one_ne_zero)
        (pair x y) (Or.inr ENNReal.one_ne_top)
      rw [one_mul] at scaled
      exact le_of_tendsto_of_tendsto' scaled (pair y x)
        fun n => A.proportional laws bounded n own x y d
    exact (half x y).antisymm (half y x)
  have agree {i : ι} (site site' : N.InformationSite i) (own : D.Own i site.1)
      (own' : D.Own i site'.1) (same : D.key i site.1 = D.key i site'.1) :
      part site = part site' := by
    have half {site site' : N.InformationSite i} (own : D.Own i site.1) (own' : D.Own i site'.1)
        (same : D.key i site.1 = D.key i site'.1) (x x' : T.History) (d d' : D.Record) :
        D.placeBelief limit site (some (x, d)) * D.placeBelief limit site' (some (x', d')) ≤
          D.placeBelief limit site' (some (x', d)) * D.placeBelief limit site (some (x, d')) := by
      have pair (site site' : N.InformationSite i) (x x' : T.History) (d d' : D.Record) :=
        ENNReal.Tendsto.mul
          (A.placeBelief_tends site (some (x, d))) (Or.inr (PMF.apply_ne_top _ _))
          (A.placeBelief_tends site' (some (x', d'))) (Or.inr (PMF.apply_ne_top _ _))
      have squared := ENNReal.Tendsto.mul (A.factor_tends horizon) (Or.inl one_ne_zero)
        (A.factor_tends horizon) (Or.inl one_ne_zero)
      have scaled := ENNReal.Tendsto.mul squared (Or.inl (by simp))
        (pair site site' x x' d d') (Or.inr (by simp))
      rw [one_mul, one_mul] at scaled
      exact le_of_tendsto_of_tendsto' scaled (pair site' site x' x d d')
        fun n => A.exchange laws bounded n own own' same x x' d d'
    have entry {i : ι} (site : N.InformationSite i) (own : D.Own i site.1) (x : T.History)
        (d : D.Record) : D.placeBelief limit site (some (x, d)) =
          programBelief source ⟨_, laws.isDecisionInfo own⟩ x * part site d := by
      conv_lhs => rw [product site own]
      rw [PMF.bind_apply, tsum_eq_single x fun other different => by
        rw [PMF.map_apply]
        simp [Ne.symm different]]
      rw [PMF.map_apply, tsum_eq_single d fun other different => by simp [Ne.symm different],
        ite_eq_left rfl]
    refine eq_of_exchange (law := programBelief source ⟨_, laws.isDecisionInfo own⟩)
      (law' := programBelief source ⟨_, laws.isDecisionInfo own'⟩) fun x x' d d' => ?_
    rw [← entry site own, ← entry site' own', ← entry site own, ← entry site' own']
    refine (half own own' same x x' d d').antisymm ?_
    calc _ = D.placeBelief limit site (some (x, d')) * D.placeBelief limit site' (some (x', d)) :=
          mul_comm _ _
      _ ≤ _ := half own own' same x x' d' d
      _ = _ := mul_comm _ _
  have shared (key : D.Key) : ∃ law : PMF D.Record, ∀ i (site : N.InformationSite i),
      D.Own i site.1 → D.key i site.1 = key → part site = law := by
    by_cases found : ∃ (i : ι) (site : N.InformationSite i), D.Own i site.1 ∧ D.key i site.1 = key
    · obtain ⟨i, site, ⟨h, x, d, acts, here⟩, named⟩ := found
      refine ⟨part site, fun j site' own' same => ?_⟩
      obtain ⟨h', x', d', acts', here'⟩ := own'
      obtain rfl : j = i := laws.owner acts acts' (by
        rw [← laws.key_eq acts, ← laws.key_eq acts', here, here', same, named])
      exact agree site' site ⟨h', x', d', acts', here'⟩ ⟨h, x, d, acts, here⟩
        (same.trans named.symm)
    · exact ⟨PMF.pure start, fun i site own same => (found ⟨i, site, own, same⟩).elim⟩
  choose hidden agrees using shared
  refine ⟨hidden, fun i site own => ?_⟩
  rw [← agrees _ i site own rfl]
  exact product site own

end Approach

end GameTheory.Protocol.InformationModel.Delivery
