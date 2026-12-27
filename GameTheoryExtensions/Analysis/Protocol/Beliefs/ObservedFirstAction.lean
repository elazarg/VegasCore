module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Beliefs.CrossSiteBeliefs
public import GameTheoryExtensions.Analysis.Protocol.Beliefs.OwnPlayReach
public import GameTheory.Analysis.Protocol.SequentialOneShot

@[expose] public section

/-! # Consistent beliefs after another player's observed initial action -/

noncomputable section
namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability ExecutionProtocol Filter
open scoped ENNReal

variable {ι : Type} [DecidableEq ι] {E : ExecutionProtocol ι} [E.FiniteMovers]
  (M : InformationModel E) {sender : ι} [DecidableEq (M.InfoState sender)]

omit [DecidableEq ι] [E.FiniteMovers] in
private theorem ownPlay_first_action (policy : M.BehavioralPolicy sender)
    (info : M.InfoState sender) (choice : M.Choice sender info) (act : E.Action sender)
    (acts : choice.1 = some act) (later : List (M.InfoState sender × E.Action sender))
    (once : ∀ entry ∈ later, entry.1 ≠ info) :
    M.ownPlayReachProbability policy (later ++ [(info, act)]) =
      (((policy info).map Subtype.val) (some act)).toReal *
      M.ownPlayReachProbability (policy.commit info choice) (later ++ [(info, act)]) := by
  induction later with
  | nil =>
    simp only [List.nil_append, ownPlayReachProbability, BehavioralPolicy.commit_self,
      PMF.pure_map, acts, PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  | cons entry rest ih =>
    rcases entry with ⟨other, next⟩
    have ne := once (other, next) List.mem_cons_self
    simp only [List.cons_append, ownPlayReachProbability, BehavioralPolicy.commit_of_ne _ _ _ ne]
    rw [ih (fun pair h => once pair (List.mem_cons_of_mem _ h))]
    ring

/-- At histories exhibiting the same first action, forcing it removes a
single common factor from the ledger reach probability. -/
theorem reachWeight_of_observed_first_action
    (p : Profile M.behavioralSignature) (info : M.InfoState sender)
    (choice : M.Choice sender info) (act : E.Action sender) (acts : choice.1 = some act)
    (h : E.History) (later : List (M.InfoState sender × E.Action sender))
    (record : M.ownPlay sender h.trace = later ++ [(info, act)])
    (once : ∀ entry ∈ later, entry.1 ≠ info) :
    (M.historyReachWeight p h).toReal =
      (((p sender info).map Subtype.val) (some act)).toReal *
        (M.historyReachWeight (Profile.update (sig := M.behavioralSignature) p sender
          ((p sender).commit info choice)) h).toReal := by
  let forced := Profile.update (sig := M.behavioralSignature) p sender
    ((p sender).commit info choice)
  have same := M.counterfactualReachProbability_eq_of_eq_off (first := forced) (second := p)
    (fun other ne => Profile.update_of_ne _ _ ne) h.trace
  rw [M.historyReachProbability_eq_player_mul_counterfactual p sender h.trace,
    M.historyReachProbability_eq_player_mul_counterfactual forced sender h.trace, same,
    M.playerReachProbability_eq_ownPlayReachProbability,
    M.playerReachProbability_eq_ownPlayReachProbability, record]
  simp only [forced, Profile.update_same]
  rw [M.ownPlay_first_action _ info choice act acts later once]
  ring

variable [Finite ι] [∀ who (site : M.InformationSite who), Finite (M.Choice who site.1)]

open Classical in
/-- If the receiver's information reveals the sender's first action at a
fixed site, any history reached after forcing that action has positive assessed
belief. Its original equilibrium probability may be zero. -/
theorem belief_support_of_observed_first_action (transitions : E.FiniteTransitions)
    (a : M.BehavioralAssessment) (antichain : M.DecisionInformationAntichain)
    (consistent : a.IsSequentiallyConsistent antichain) (who : ι) (site : M.InformationSite who)
    (info : M.InfoState sender) (choice : M.Choice sender info) (act : E.Action sender)
    (acts : choice.1 = some act)
    (observed : ∀ h : M.InformationHistory who site.1, ∃ later,
      M.ownPlay sender h.1.trace = later ++ [(info, act)] ∧ ∀ entry ∈ later, entry.1 ≠ info)
    (h : M.InformationHistory who site.1)
    (possible : 0 < (M.historyReachWeight (Profile.update (sig := M.behavioralSignature)
      a.strategy sender ((a.strategy sender).commit info choice)) h.1).toReal) :
    h ∈ (a.belief who site).support := by
  classical
  let force (b : M.BehavioralAssessment) := Profile.update (sig := M.behavioralSignature)
    b.strategy sender ((b.strategy sender).commit info choice)
  let w (b : M.BehavioralAssessment) (j : M.InformationHistory who site.1) :=
    (M.historyReachWeight (force b) j.1).toReal
  obtain ⟨k, positive⟩ := (a.belief who site).support_nonempty
  obtain ⟨seq, approx, conv⟩ := consistent
  have factor (n : Nat) (j : M.InformationHistory who site.1) :
      (M.historyReachWeight (seq n).strategy j.1).toReal =
        ((((seq n).strategy sender info).map Subtype.val) (some act)).toReal * w (seq n) j := by
    obtain ⟨l, rec, once⟩ := observed j
    exact M.reachWeight_of_observed_first_action (seq n).strategy info choice act acts
      j.1 l rec once
  have proportional (n : Nat) : ((seq n).belief who site k).toReal * w (seq n) h =
      ((seq n).belief who site h).toReal * w (seq n) k := by
    obtain ⟨mixed, bayes⟩ := approx n
    have pos := M.informationMass_pos_of_fullSupport (seq n).strategy mixed who site
    rw [bayes who site pos, bayes who site pos, ENNReal.toReal_div, ENNReal.toReal_div,
      factor n k, factor n h]
    unfold w force
    ring
  have varying (i : ι) (s : M.InformationSite i) :
      PMFConvergesPointwise (fun n => force (seq n) i s.1) (force a i s.1) := by
    by_cases eq : i = sender
    · subst i
      by_cases same : s.1 = info
      · subst info
        simp only [force, Profile.update_same, BehavioralPolicy.commit_self]
        exact fun _ => tendsto_const_nhds
      · simpa only [force, Profile.update_same, BehavioralPolicy.commit_of_ne _ _ _ same] using
          conv.strategy sender s
    · simpa only [force, Profile.update_of_ne _ _ eq] using conv.strategy i s
  have weight (j : M.InformationHistory who site.1) : Tendsto (fun n => w (seq n) j) atTop
      (nhds (w a j)) := by
    have lim := M.runBehavioralFrom_expect_tendsto transitions (fun n => force (seq n))
      (force a) varying (fun leaf => if j.1 = leaf then 1 else 0) j.1.trace.length E.initHistory
    simpa only [w, historyReachWeight, runBehavioral, expect_ite_eq, mul_one] using lim
  have left := ((conv.belief who site).toReal k).mul (weight h)
  have right := ((conv.belief who site).toReal h).mul (weight k)
  have equal := tendsto_nhds_unique (left.congr proportional) right
  by_contra excluded
  rw [(PMF.apply_eq_zero_iff ..).mpr excluded, ENNReal.toReal_zero, zero_mul] at equal
  exact (mul_pos (ENNReal.toReal_pos ((PMF.mem_support_iff ..).mp positive)
    (PMF.apply_ne_top _ _)) possible).ne' equal

end GameTheory.Protocol.InformationModel
