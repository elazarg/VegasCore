module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerLimits
public import VegasExperiments.TickLedgerRefinement

@[expose] public section

/-! # Publication loss under full tick-ledger policies -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

/-- An extra publication failure is sampled after the builder has selected
its proposal. Subsequent slots still use their actual history and observations. -/
def Service.omissionPolicies (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) : Policies Player Builder Watcher Input Body :=
  { service.toPolicies with
    publishes := fun who clock chain proposal =>
      mix loss.val loss.property.1 loss.property.2 (PMF.pure false)
        (service.publishes who clock chain proposal) }

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] in
theorem Service.omissionPolicies_canDrop (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) (positive : 0 < loss.val) :
    (service.withPolicies (service.omissionPolicies loss)).CanDrop := by
  intro who clock chain proposal
  apply pmf_toReal_pos_iff.mp
  change 0 < (mix loss.val loss.property.1 loss.property.2 (PMF.pure false)
    (service.publishes who clock chain proposal)
    false).toReal
  rw [mix_apply_toReal]
  simp only [PMF.pure_apply_self, ENNReal.toReal_one, mul_one]
  exact add_pos_of_pos_of_nonneg positive (mul_nonneg (sub_nonneg.mpr loss.property.2)
    ENNReal.toReal_nonneg)

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)
  (loss : Set.Icc (0 : ℝ) 1) (retains : loss.val < 1)

include retains in
theorem omissionPolicies_retainsTransitions :
    RetainsTransitions service contract (service.omissionPolicies loss)
      ⟨1 - loss.val, sub_pos.mpr retains, by linarith [loss.property.1]⟩ := by
  intro state next joint
  unfold tick
  apply prob_bind_ge_mul
  intro closed
  unfold resolveSlot
  apply bind_same_initial_domination
  intro submitted _
  apply bind_same_initial_domination
  intro batch _
  apply bind_same_initial_domination
  intro who _
  apply bind_same_initial_domination
  intro nominations _
  apply map_prob_domination
  intro published
  apply mix_retains_right

/-- Omission at every slot is a reference policy with the same delivery and view laws. -/
def Service.withoutPublication (service : Service Player Builder Watcher Input Body) :
    Service Player Builder Watcher Input Body :=
  service.withPolicies { service.toPolicies with publishes := fun _ _ _ _ => PMF.pure false }

variable (rate : Set.Ioc (0 : ℝ) 1)

omit loss in
private theorem withoutPublication_retained
    (lower : ∀ builder slot chain proposal,
      rate.val ≤ (service.publishes builder slot chain proposal false).toReal) :
    RetainsTransitions service.withoutPublication contract service.toPolicies rate := by
  intro state next joint
  unfold tick
  apply prob_bind_ge_mul
  unfold resolveSlot
  apply bind_same_initial_domination
  intro submitted _
  apply bind_same_initial_domination
  intro arrivals _
  apply bind_same_initial_domination
  intro builder _
  apply bind_same_initial_domination
  intro nominations _
  apply map_prob_domination
  intro published
  cases published with
  | true =>
      change rate.val * ((PMF.pure false) true).toReal ≤ _
      simp [PMF.pure_apply]
  | false =>
      simpa only [Service.withoutPublication, Service.withPolicies, PMF.pure_apply_self,
        ENNReal.toReal_one, mul_one] using lower builder _ _
        ((arrivals.foldl State.deliver submitted).proposal builder service.capacity nominations)

local notation "noBlocks" => protocol service.withoutPublication contract

omit loss in
private theorem withoutPublication_trace {state : (noBlocks).State}
    (trace : (noBlocks).Trace state) : chainAt service.withoutPublication contract state = [] := by
  induction trace with
  | start => rfl
  | @extend before after prior joint legal reached induction =>
      cases before with
      | none =>
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          rfl
      | some before =>
          obtain ⟨next, supported, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          obtain ⟨closed, resolved, updated⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp updated
          obtain ⟨submitted, sent, routed⟩ := (PMF.mem_support_bind_iff _ _ _).mp resolved
          obtain ⟨arrivals, _, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp routed
          obtain ⟨builder, _, selected⟩ := (PMF.mem_support_bind_iff _ _ _).mp chosen
          obtain ⟨nominations, _, publication⟩ := (PMF.mem_support_bind_iff _ _ _).mp selected
          obtain ⟨didPublish, draw, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp publication
          have dropped : didPublish = false := (PMF.mem_support_pure_iff _ _).mp draw
          subst didPublish
          change (arrivals.foldl State.deliver submitted).chain = []
          rw [fold_arrivals_chain,
            (service.withoutPublication.submit_clock_chain contract before _ submitted sent).2]
          exact induction

omit loss in
/-- A lower omission bound at each actual proposal yields a positive
probability of no blocks under every adaptive client profile. -/
theorem no_publication_probability
    (lower : ∀ builder slot chain proposal,
      rate.val ≤ (service.publishes builder slot chain proposal false).toReal)
    {Public Private : Type} (publicState : App → Public) (privateState : App → Player → Private)
    (profile : Profile (information service contract publicState privateState).behavioralSignature)
    (fuel : Nat) :
    let law := (information service contract publicState privateState).runBehavioral profile fuel
    rate.val ^ fuel ≤
      (law.toOuterMeasure {history | chainAt service contract history.state = []}).toReal :=
  revision_event_probability service.withoutPublication contract service.toPolicies rate
    (withoutPublication_retained service contract rate lower) publicState privateState
    (fun state => chainAt service.withoutPublication contract state = [])
    (fun history => withoutPublication_trace service contract history.trace) profile fuel

omit loss in
/-- Every outcome law requiring a canonical block is separated from realized
play by at least the probability lower bound for an empty chain. -/
theorem readout_error_of_omission_bound
    (lower : ∀ builder slot chain proposal,
      rate.val ≤ (service.publishes builder slot chain proposal false).toReal)
    {Public Private Outcome : Type} (publicState : App → Public)
    (privateState : App → Player → Private)
    (profile : Profile (information service contract publicState privateState).behavioralSignature)
    (fuel : Nat) (readout : (protocol service contract).History → Outcome)
    (intended : PMF Outcome)
    (requiresBlock : ∀ history, readout history ∈ intended.support →
      chainAt service contract history.state ≠ [])
    {error : ℝ} (close : PMF.WithinTV error
      (((information service contract publicState privateState).runBehavioral profile fuel).map
        readout) intended) :
    rate.val ^ fuel ≤ error := by
  let law := (information service contract publicState privateState).runBehavioral profile fuel
  let missing : Set Outcome := intended.supportᶜ
  have excluded : intended.toOuterMeasure missing = 0 :=
    (intended.toOuterMeasure_apply_eq_zero_iff missing).mpr disjoint_compl_right
  have separation := close missing
  rw [excluded, ENNReal.toReal_zero, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg] at separation
  apply (no_publication_probability service contract rate lower publicState privateState
    profile fuel).trans
  apply le_trans _ separation
  rw [PMF.toOuterMeasure_map_apply]
  apply outerMeasure_toReal_mono law
  intro history absent realized
  exact requiresBlock history realized absent

end VegasExperiments.TickLedger
