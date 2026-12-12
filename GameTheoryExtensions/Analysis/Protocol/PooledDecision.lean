module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.SimultaneousComparison
public import GameTheoryExtensions.Analysis.Protocol.SuccessRanking

@[expose] public section

/-! # A common randomized decision across information sites

Each site can interpret a shared option as a different legal response law.
The comparison uses the actual beliefs and continuation strategies of a
fixed assessment. The site need not have positive root probability.
-/

noncomputable section
namespace GameTheory.Protocol.InformationModel

open Math.Probability

variable {Player Site OptionId Outcome : Type} [Fintype Player] [DecidableEq Player]
  {E : ExecutionProtocol.{0, 0, 0} Player} [Finite E.History]
  {M : InformationModel.{0, 0, 0, 0, 0, 0} E} [∀ i, DecidableEq (M.InfoState i)]
  [Finite Site] [Finite OptionId] [Nonempty OptionId]

/-- A common lottery is within the allowed loss of every legal pure response
at every listed site iff each lottery of site-specific challenges admits
one shared option meeting the same bound on average. The continuation
outside the chosen site stays fixed throughout the comparison. -/
theorem exists_pooled_decision_iff {fuel : ℕ} (bounded : E.BoundedHorizon fuel)
    (once : M.ActsOnceWhereItMatters) (observe : E.History → Outcome)
    (payoff : Outcome → Player → ℝ) (a : M.BehavioralAssessment) {who : Player}
    (site : Site → M.InformationSite who)
    (response : ∀ s, OptionId → PMF (M.Choice who (site s).1)) (error : ℝ) :
    (∃ weights : PMF OptionId, ∀ s choice,
      localValue fuel observe payoff a (site s) (PMF.pure choice) ≤
        localValue fuel observe payoff a (site s) (weights.bind (response s)) + error) ↔
    ∀ challenge : PMF ((s : Site) × M.Choice who (site s).1), ∃ option,
      -error ≤ expect challenge (fun d =>
        localValue fuel observe payoff a (site d.1) (response d.1 option) -
          localValue fuel observe payoff a (site d.1) (PMF.pure d.2)) := by
  let margin (option : OptionId) (d : (s : Site) × M.Choice who (site s).1) :=
    localValue fuel observe payoff a (site d.1) (response d.1 option) -
      localValue fuel observe payoff a (site d.1) (PMF.pure d.2)
  refine Iff.trans ?_ (exists_common_lottery_iff margin (-error))
  refine exists_congr fun weights => ?_
  rw [Sigma.forall]
  refine forall_congr' fun s => forall_congr' fun c => ?_
  dsimp only [margin]
  rw [localValue_bind fuel observe payoff a (site s) bounded once,
    expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..), expect_constant]
  constructor <;> intro h <;> linarith

end GameTheory.Protocol.InformationModel
