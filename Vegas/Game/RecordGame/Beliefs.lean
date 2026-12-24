module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Play
public import GameTheory.Analysis.Protocol.SequentialOneShot

@[expose] public section

/-! # Beliefs in a record game

By Bayes' rule, a player's belief about the others' records is a product with
one factor for each other player. The value of a deviation at one information
set is then an average of `score` over the player's own actions.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable {G : RecordGame}

/-- Bayes' rule weighs the records of the others independently. -/
theorem expect_belief {assessment : G.model.BehavioralAssessment} {table : G.Table}
    (agrees : Agrees assessment.strategy table) (full : G.Full table)
    (mixed : assessment.IsFullyMixed)
    (bayes : InformationModel.BehavioralAssessment.IsBayesConsistent _ assessment G.antichain)
    {who : G.Player} (site : G.model.InformationSite who) (f : (G.Player → G.Record) → ℝ) :
    expect (assessment.belief who site) (fun history => f history.1.state.2) =
      mean (focus (fun other => G.share table other site.1.1) who site.1.2) f := by
  have met := met_of_site full site
  obtain ⟨-, acts⟩ := site_acts site
  let scale : ℝ := ∏ other, Function.update (fun other => G.mass table other site.1.1) who
    (G.weight table who site.1.1 site.1.2) other
  let norm : ℝ := (G.model.informationMass assessment.strategy who site).toReal⁻¹
  have weighs (records : G.Player → G.Record) :
      (∏ other, focus (fun other => G.share table other site.1.1) who site.1.2 other
        (records other)) * scale =
          if records who = site.1.2 then G.path table (site.1.1, records) else 0 := by
    simp only [scale]
    rw [← Finset.prod_mul_distrib]
    split_ifs with own
    · refine Finset.prod_congr rfl fun other _ => ?_
      by_cases same : other = who
      · subst same
        simp [focus, own]
      · rw [focus_of_ne same, Function.update_of_ne same, share,
          div_mul_cancel₀ _ (met.2 other).ne']
    · refine Finset.prod_eq_zero (Finset.mem_univ who) ?_
      simp [focus, Pi.single_eq_of_ne own]
  have sums (g : (G.Player → G.Record) → ℝ) :
      expect (assessment.belief who site) (fun history => g history.1.state.2) =
        norm * scale *
          mean (focus (fun other => G.share table other site.1.1) who site.1.2) g := by
    have := Fintype.ofFinite (G.model.InformationHistory who site.1)
    have injective : Function.Injective
        fun history : G.model.InformationHistory who site.1 => history.1.state.2 := by
      intro first second same
      refine Subtype.ext (G.state_injective (Prod.ext ?_ same))
      exact (congrArg Prod.fst (view_of_member first)).trans
        (congrArg Prod.fst (view_of_member second)).symm
    rw [expect_eq_sum, mean, Finset.mul_sum]
    refine Fintype.sum_of_injective _ injective _ _ (fun records absent => ?_) fun history => ?_
    · have zero : (if records who = site.1.2 then G.path table (site.1.1, records) else 0) = 0 := by
        refine ite_eq_right_iff.mpr fun own => ?_
        by_contra positive
        refine absent ?_
        obtain ⟨history, same⟩ := (reached_iff full (site.1.1, records)).mpr fun other =>
          lt_of_le_of_ne (weight_nonneg _ _ _ _)
            (Finset.prod_ne_zero_iff.mp positive other (Finset.mem_univ other)).symm
        refine ⟨⟨history, ?_⟩, congrArg (fun state : G.State => state.2) same⟩
        rw [G.infoOf_eq, same]
        exact Prod.ext rfl own
      calc _ = norm * ((∏ other, focus (fun other => G.share table other site.1.1) who
            site.1.2 other (records other)) * scale) * g records := by ring
        _ = 0 := by rw [weighs, zero, mul_zero, zero_mul]
    · have node : history.1.state.1 = site.1.1 := congrArg Prod.fst (view_of_member history)
      have own : history.1.state.2 who = site.1.2 := congrArg Prod.snd (view_of_member history)
      have positive := G.model.informationMass_pos_of_fullSupport assessment.strategy mixed who site
      rw [bayes who site positive, ENNReal.toReal_div]
      have reach := reachWeight agrees full.legal history.1.trace
      change (G.model.historyReachWeight assessment.strategy history.1).toReal = _ at reach
      rw [reach]
      calc _ = norm * (if history.1.state.2 who = site.1.2 then
              G.path table (site.1.1, history.1.state.2) else 0) * g history.1.state.2 := by
            rw [ite_eq_left own, ← node]
            simp only [norm]
            ring
        _ = _ := by
            rw [← weighs]
            ring
  have one := sums fun _ => 1
  rw [expect_constant, mean_const (focus_total (fun other _ => sum_share table (met.2 other)) _),
    mul_one] at one
  rw [sums, ← one, one_mul]

/-- Changing the choice at one information set changes one entry of the table. -/
theorem Agrees.withLaw {profile : G.Profiles} {table : G.Table} (agrees : Agrees profile table)
    {who : G.Player} (site : G.model.InformationSite who)
    (law : PMF (G.model.Choice who site.1)) :
    Agrees (Profile.update (sig := G.model.behavioralSignature) profile who
        ((profile who).withLaw site.1 law))
      fun node record => if (node, record) = site.1 then law.map act else table node record := by
  intro other place
  by_cases same : other = who
  · subst same
    rw [Profile.update_same]
    by_cases here : place.1 = site.1
    · obtain ⟨info, decision⟩ := place
      obtain rfl : info = site.1 := here
      simp
    · rw [InformationModel.BehavioralPolicy.withLaw_of_ne _ _ _ here]
      exact (agrees other place).trans (ite_eq_right here).symm
  · rw [Profile.update_of_ne _ _ same]
    refine (agrees other place).trans (ite_eq_right fun here => same ?_).symm
    exact (site_acts place).2.symm.trans ((congrArg (fun info => G.mover info.1) here).trans
      (site_acts site).2)

theorem act_mem_menu {who : G.Player} {info : G.Node × G.Record} (acts : G.Acts who info.1)
    (choice : G.model.Choice who info) : act choice ∈ G.menu info.1 info.2 := by
  obtain ⟨choice, legal⟩ := choice
  cases choice with
  | none => exact absurd acts legal
  | some action => exact legal.2

/-- The value of changing the choice at one information set. -/
theorem continuation_value {assessment : G.model.BehavioralAssessment} {table : G.Table}
    (agrees : Agrees assessment.strategy table) (legal : G.Legal table) {who : G.Player}
    (site : G.model.InformationSite who) {belief : G.Law}
    (weighs : ∀ f : (G.Player → G.Record) → ℝ,
      expect (assessment.belief who site) (fun history => f history.1.state.2) =
        mean (focus belief who site.1.2) f)
    (f : G.State → ℝ) (law : PMF (G.model.Choice who site.1)) :
    (assessment.continuationContext G.terminates site fun history => f history.state).value
        ((assessment.strategy who).withLaw site.1 law) =
      expect (law.map act) (G.score table belief f site.1.1 site.1.2) := by
  obtain ⟨running, acts⟩ := site_acts site
  let changed : G.Table := fun node record =>
    if (node, record) = site.1 then law.map act else table node record
  have changedLegal : G.Legal changed := by
    intro node record action chosen
    by_cases here : (node, record) = site.1
    · simp only [changed, here, ite_true] at chosen
      obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
      have node_eq : node = site.1.1 := congrArg Prod.fst here
      have record_eq : record = site.1.2 := congrArg Prod.snd here
      rw [node_eq, record_eq]
      exact act_mem_menu ⟨running, acts⟩ choice
    · simp only [changed, here, ite_false] at chosen
      exact legal _ _ _ chosen
  have later (child : G.Node) (deeper : G.rank site.1.1 < G.rank child)
      (records : G.Player → G.Record) :
      G.value changed f (child, records) = G.value table f (child, records) := by
    refine value_congr changedLegal legal f child (fun node below => ?_) records
    funext record
    refine ite_eq_right fun here => ?_
    have : G.rank node = G.rank site.1.1 := congrArg (fun info => G.rank info.1) here
    omega
  rw [InformationModel.BehavioralAssessment.continuationContext_value, expect_bind_of_finite]
  have run (history : G.model.InformationHistory who site.1) :
      expect (G.model.runBehavioralTerminalFrom G.terminates
          (Profile.update (sig := G.model.behavioralSignature) assessment.strategy who
            ((assessment.strategy who).withLaw site.1 law)) history.1)
        (fun final => f final.state) = G.value changed f (site.1.1, history.1.state.2) := by
    rw [expect_terminal (agrees.withLaw site law)]
    have node : history.1.state.1 = site.1.1 := congrArg Prod.fst (view_of_member history)
    exact congrArg (G.value changed f) (Prod.ext node rfl)
  simp only [run]
  rw [weighs fun records => G.value changed f (site.1.1, records)]
  change _ = expect (law.map act) fun action => mean (focus belief (G.mover site.1.1) site.1.2) _
  rw [← mean_expect, acts]
  refine mean_congr fun records positive => ?_
  have own := focus_self positive
  rw [value_step changedLegal f (state := (site.1.1, records)) running]
  simp only [acts, own]
  have here : changed site.1.1 site.1.2 = law.map act := ite_eq_left rfl
  rw [here]
  refine expect_congr_on_support fun action chosen => expect_congr_on_support
    fun child reached => ?_
  obtain ⟨choice, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
  have deeper := rank_child running (act_mem_menu ⟨running, acts⟩ choice) reached
  exact later child.1 (by omega) _

end RecordGame

end Vegas
