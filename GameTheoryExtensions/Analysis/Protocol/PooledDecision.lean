module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.ExtensiveFormPerfection
public import GameTheory.Analysis.Protocol.RestrictionIncentives
public import GameTheoryExtensions.Analysis.SimultaneousComparison

@[expose] public section

/-! # A common randomized decision across information sites

Each site can interpret a shared option as a different legal response law.
The comparison uses the actual beliefs and continuation strategies of a
fixed assessment. The site need not have positive root probability.
-/

noncomputable section
namespace GameTheory.Protocol.InformationModel

open Math.Probability

variable {Player Site OptionId : Type} [Finite Player] [DecidableEq Player]
  {E : ExecutionProtocol.{0, 0, 0} Player} [Finite E.History]
  {M : InformationModel.{0, 0, 0, 0, 0, 0} E} [∀ i, DecidableEq (M.InfoState i)]
  [Finite Site] [Finite OptionId] [Nonempty OptionId]

/-- A common lottery is within the allowed loss of every legal pure response
at every listed site iff each lottery of site-specific challenges admits
one shared option meeting the same bound on average. The continuation
outside the chosen site stays fixed throughout the comparison. -/
theorem exists_pooled_decision_iff (ends : E.WellFoundedHistories)
    (once : M.ActsOnceWhereItMatters) (payoff : E.History → ℝ) (a : M.BehavioralAssessment)
    {who : Player} (site : Site → M.InformationSite who)
    (response : ∀ s, OptionId → PMF (M.Choice who (site s).1)) (error : ℝ) :
    let value (s : Site) (law : PMF (M.Choice who (site s).1)) : ℝ :=
      (a.continuationContext ends (site s) payoff).value ((a.strategy who).withLaw (site s).1 law)
    (∃ weights : PMF OptionId, ∀ s choice,
      value s (PMF.pure choice) ≤ value s (weights.bind (response s)) + error) ↔
    ∀ challenge : PMF ((s : Site) × M.Choice who (site s).1), ∃ option,
      -error ≤ expect challenge (fun d =>
        value d.1 (response d.1 option) - value d.1 (PMF.pure d.2)) := by
  intro value
  let margin (option : OptionId) (d : (s : Site) × M.Choice who (site s).1) :=
    value d.1 (response d.1 option) - value d.1 (PMF.pure d.2)
  refine Iff.trans ?_ (exists_common_lottery_iff margin (-error))
  refine exists_congr fun weights => ?_
  rw [Sigma.forall]
  refine forall_congr' fun s => forall_congr' fun c => ?_
  have affine : value s (weights.bind (response s)) =
      expect weights fun option => value s (response s option) := by
    let := Fintype.ofFinite E.History
    have : Finite (M.Choice who (site s).1) :=
      M.finite_choice_of_played (M.site_mem_playedInformation (site s))
    simp only [value, BehavioralAssessment.continuationContext_withLaw_eq_expect once]
    exact expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)
  dsimp only [margin]
  rw [affine, expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..),
    expect_constant]
  constructor <;> intro h <;> linarith

end GameTheory.Protocol.InformationModel
