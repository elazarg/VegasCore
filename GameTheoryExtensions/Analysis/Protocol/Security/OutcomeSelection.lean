module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Transfer.EquilibriumPayoffLimit
public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialFromNash
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Selecting equilibrium outcomes with two security strategies -/

noncomputable section
namespace GameTheory.Protocol.InformationModel
open Filter GameTheory.Math.Probability
open scoped Topology

variable {E : ExecutionProtocol Bool} (M : InformationModel E) [Finite E.History]

/-- Suppose each player can secure its share of the entire available surplus while
ensuring its own terminal condition. Then some sequential equilibrium satisfies both
conditions on every supported path. Each condition may depend on the whole history. -/
theorem exists_sequentialEquilibrium_of_secure_conditions
    (memory : M.DecisionRecall) (fallback : (i : Bool) → M.Policy i)
    {fuel : Nat} (bounded : E.BoundedHorizon fuel)
    (u : E.History → Bool → ℝ) (v : Bool → ℝ) (condition : Bool → E.History → Prop)
    (ceiling : ∀ h, u h false + u h true ≤ v false + v true)
    (secure : ∀ (profile : Profile M.behavioralSignature) (i : Bool),
      ∃ alternative : M.BehavioralPolicy i,
        let law := M.runBehavioral (Profile.update (sig := M.behavioralSignature)
          profile i alternative) fuel
        v i ≤ expect law (u · i) ∧ ∀ h ∈ law.support, condition i h) :
    ∃ assessment : M.BehavioralAssessment,
      assessment.IsSequentialEquilibrium memory.decisionInformationAntichain
        bounded.wellFoundedHistories (fun i h => u h i) ∧
      ∀ h ∈ (M.runBehavioral assessment.strategy fuel).support, ∀ i, condition i h := by
  classical
  let fee (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have positive (n : ℕ) : 0 < fee n := by dsimp [fee]; positivity
  have vanishes : Tendsto fee atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let value (n : ℕ) (h : E.History) (i : Bool) := u h i - if condition i h then 0 else fee n
  let ends := bounded.wellFoundedHistories
  choose seq equilibria using fun n => M.exists_sequentialEquilibrium memory fallback
    (fun i h => value n h i) ends
  have kept (n : ℕ) (h) (member : h ∈ (M.runBehavioral (seq n).strategy fuel).support)
      (i : Bool) : condition i h := by
    let law := M.runBehavioral (seq n).strategy fuel
    let game := M.toBehavioralGameForm fuel
    have : Finite game.sig.Outcome := inferInstanceAs (Finite E.History)
    have truncated := ((seq n).isSequentialEquilibrium_iff_truncated_of_bounded M
      memory.decisionInformationAntichain ends bounded (fun i h => value n h i)).mp (equilibria n)
    have nash := (((seq n).isSequentialEquilibriumFor_iff_nash_and_unreached M memory bounded
      (value n)).mp truncated).2.1
    have root := (isεNash_iff_expect_le_of_finite (form := game) (value n)).1
      ((isNash_iff_isεNash_zero game (value n)).mp nash)
    have lower (p : Bool) : v p ≤ expect law (value n · p) := by
      obtain ⟨alt, guarantee, ok⟩ := secure (seq n).strategy p
      have same := expect_congr_on_support (μ := M.runBehavioral
        (Profile.update (sig := M.behavioralSignature) (seq n).strategy p alt) fuel)
        (f := (u · p)) (g := (value n · p)) (fun h hm => by simp [value, ok h hm])
      have best := root p alt
      rw [add_zero] at best
      exact (guarantee.trans_eq same).trans best
    let pot := fun t => value n t false + value n t true
    have below (t : E.History) : pot t ≤ v false + v true := by
      have cap := ceiling t
      dsimp [pot, value]
      split_ifs <;> linarith [positive n]
    have total := expect_add (μ := law) (f := (value n · false)) (g := (value n · true))
      (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
    have exactPot : expect law pot = v false + v true := le_antisymm
      (expect_le_const _ _ (payoffIntegrable_of_finite ..) _ fun t _ => below t)
      (total.symm ▸ add_le_add (lower false) (lower true))
    have full := expect_eq_const_of_le_on_support law pot _ (payoffIntegrable_of_finite ..)
      (fun t _ => below t) exactPot h member
    by_contra violated
    have cap := ceiling h
    dsimp [pot, value] at full
    cases i <;> split_ifs at full <;> first | contradiction | linarith [positive n]
  obtain ⟨a, subseq, grows, conv⟩ :=
    exists_subseq_behavioralAssessmentConvergesPointwise_atSites_of_uniformlyTight seq
      (fun _ _ => uniformlyTight_of_finite _) (fun _ _ => uniformlyTight_of_finite _)
  refine ⟨a, conv.equilibrium_payoff_limit M memory.decisionInformationAntichain ends
    (fun i h => u h i) (fun k i h => value (subseq k) h i) (fun k => fee (subseq k))
    (vanishes.comp grows.tendsto_atTop) (fun k i h => ?_) (fun k => equilibria (subseq k)), ?_⟩
  · dsimp [value]
    split_ifs <;> simp [abs_of_nonneg (positive _).le, (positive _).le]
  · intro h member i
    have runs := M.runBehavioralTerminalFrom_convergesPointwise ends conv.1 E.initHistory h
    simp only [M.runBehavioralTerminalFrom_initHistory ends _ bounded] at runs
    by_contra violated
    have zero (n : Nat) : M.runBehavioral (seq (subseq n)).strategy fuel h = 0 := by
      by_contra possible
      exact violated (kept _ h ((PMF.mem_support_iff ..).2 possible) i)
    simp only [zero] at runs
    exact (PMF.mem_support_iff ..).1 member (tendsto_nhds_unique runs tendsto_const_nhds)

end GameTheory.Protocol.InformationModel
