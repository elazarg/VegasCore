module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerLimits
public import GameTheoryExtensions.Math.Probability.TotalVariation
public import GameTheory.Analysis.Protocol.RestrictionDomination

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
def Service.withPublicationLoss (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) : Service Player Builder Watcher Input Body :=
  { service with
    publishes := fun who clock chain proposal =>
      mix loss.val loss.property.1 loss.property.2 (PMF.pure false)
        (service.publishes who clock chain proposal) }

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] in
theorem Service.withPublicationLoss_canDrop (service : Service Player Builder Watcher Input Body)
    (loss : Set.Icc (0 : ℝ) 1) (positive : 0 < loss.val) :
    (service.withPublicationLoss loss).CanDrop := by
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
  (contract : Contract Player Watcher Input Body App) (loss : Set.Icc (0 : ℝ) 1)

local notation "base" => protocol service contract
local notation "lossy" => protocol (service.withPublicationLoss loss) contract
local notation "World" => State Player Builder Watcher Body App
local notation "Action" => Request Player Watcher Input
local notation "kept" => (1 - loss.val)

theorem tick_publication_domination (s next : World) (joint : Player → Action) :
    kept * ((tick service contract s joint) next).toReal ≤
      ((tick (service.withPublicationLoss loss) contract s joint) next).toReal := by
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

theorem step_publication_domination (s next : (base).State)
    (draw : {joint // (base).Legal s joint}) :
    kept * (((base).step s draw) next).toReal ≤ (((lossy).step s draw) next).toReal := by
  cases s with
  | none => exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith [loss.property.1])
  | some world =>
      exact map_prob_domination _ _ kept
        (fun reached => tick_publication_domination service contract loss world reached
          (fun who => (draw.1 who).getD .wait)) some next

variable (retention : loss.val < 1)

include retention in
theorem step_publication_support (s : (base).State) (draw : {joint // (base).Legal s joint})
    {next : (base).State} (reached : next ∈ ((base).step s draw).support) :
    next ∈ ((lossy).step s draw).support :=
  pmf_toReal_pos_iff.mp ((mul_pos (sub_pos.mpr retention) (pmf_toReal_pos_iff.mpr reached)).trans_le
    (step_publication_domination service contract loss s next draw))

/-- A trace before introducing extra publication failures is still legal
after they are introduced. Its states and actions stay the same. -/
def publicationTrace {s : (base).State} : (base).Trace s → (lossy).Trace s
  | .start => .start
  | .extend previous joint legal reached =>
      .extend (publicationTrace previous) joint legal
        (step_publication_support service contract loss retention _ ⟨joint, legal⟩ reached)

def publicationHistory (history : (base).History) : (lossy).History :=
  ⟨history.state, publicationTrace service contract loss retention history.trace⟩

variable {Public Private : Type} (publicState : App → Public)
  (privateState : App → Player → Private)

local notation "M" => information service contract publicState privateState
local notation "N" =>
  information (service.withPublicationLoss loss) contract publicState privateState
local notation "embed" => publicationHistory service contract loss retention

theorem publication_info (who : Player) {s : (base).State} (trace : (base).Trace s) :
    (N).infoOf who (publicationTrace service contract loss retention trace) =
      (M).infoOf who trace := by
  induction trace with
  | start => rfl
  | @extend before after past joint legal reached ih =>
      let move : Option Action := joint who
      let lifted := (N).infoOf who (publicationTrace service contract loss retention past)
      let original := (M).infoOf who past
      change (localView service contract publicState privateState who after,
        lifted.2 ++ [(lifted.1, move)]) =
        (localView service contract publicState privateState who after,
          original.2 ++ [(original.1, move)])
      change lifted = original at ih
      rw [ih]

def publicationChoice (history : (base).History) (who : Player)
    (choice : (M).Choice who ((M).infoOf who history.trace)) :
    (N).Choice who ((N).infoOf who (embed history).trace) :=
  ⟨choice.1, by
    change choice.1 ∈ (M).menu who ((N).infoOf who
      (publicationTrace service contract loss retention history.trace))
    rw [publication_info service contract loss retention publicState privateState]
    exact choice.2⟩

open Classical in
private theorem localStep_publication_domination (history : (base).History)
    (choices : ∀ who, (M).Choice who ((M).infoOf who history.trace)) (next : (lossy).History) :
    kept * ((((M).localStep history choices).map embed) next).toReal ≤
      (((N).localStep (embed history) (fun who =>
        publicationChoice service contract loss retention publicState privateState
          history who (choices who))) next).toReal := by
  by_cases stopped : (base).terminal history.state
  · have stopped' : (lossy).terminal (embed history).state := stopped
    rw [InformationModel.localStep, InformationModel.localStep, dite_eq_left stopped,
      dite_eq_left stopped', PMF.pure_map]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg (by linarith [loss.property.1])
  · have stopped' : ¬ (lossy).terminal (embed history).state := stopped
    have legal : (base).Legal history.state (fun who => (choices who).1) :=
      (base).legal_of_legalOption stopped fun who =>
        ((M).menu_adequate who history.trace (choices who).1).mp (choices who).2
    let draw := (⟨fun who => (choices who).1, legal⟩ : {joint // (base).Legal history.state joint})
    let sourceStep := (base).step history.state draw
    let targetStep := (lossy).step history.state draw
    let extend : (base).State → PMF (lossy).History := fun state =>
      if arrived : state ∈ targetStep.support then
        PMF.pure ((embed history).extend draw.2 arrived)
      else PMF.pure (embed history)
    have lifted : ((M).localStep history choices).map embed = sourceStep.bind extend := by
      unfold InformationModel.localStep
      rw [dite_eq_right stopped, map_bindOnSupport]
      apply bindOnSupport_eq_bind_of_eq_on_support
      intro state arrived
      have arrived' := step_publication_support service contract loss retention _ draw arrived
      rw [PMF.pure_map, show extend state = PMF.pure ((embed history).extend draw.2 arrived') by
        exact dite_eq_left arrived']
      rfl
    have targetLaw : (N).localStep (embed history) (fun who =>
        publicationChoice service contract loss retention publicState privateState
          history who (choices who)) = targetStep.bind extend := by
      unfold InformationModel.localStep
      rw [dite_eq_right stopped']
      change (targetStep.bindOnSupport fun _ arrived =>
        PMF.pure ((embed history).extend draw.2 arrived)) = _
      exact bindOnSupport_eq_bind_of_eq_on_support _ fun state arrived =>
        (show extend state = _ from dite_eq_left arrived).symm
    rw [lifted, targetLaw]
    exact prob_bind_ge_mul sourceStep targetStep kept
      (fun state => step_publication_domination service contract loss history.state state draw)
      extend next

private theorem behavioralStep_publication_domination
    (profile : Profile (M).behavioralSignature) (history : (base).History)
    (next : (lossy).History) :
    kept * ((((M).runBehavioralFrom profile 1 history).map embed) next).toReal ≤
      (((N).runBehavioralFrom profile 1 (embed history)) next).toReal := by
  rw [InformationModel.runBehavioralFrom_one_localStep,
    InformationModel.runBehavioralFrom_one_localStep, PMF.map_bind]
  let original who := profile who ((M).infoOf who history.trace)
  let observed who := profile who ((N).infoOf who (embed history).trace)
  let copy who := publicationChoice service contract loss retention publicState privateState
    history who
  have coordinate (who : Player) (priorInfo nextInfo : (M).InfoState who)
      (same : nextInfo = priorInfo)
      (f : (M).Choice who priorInfo → (M).Choice who nextInfo)
      (sameValue : ∀ c, (f c).1 = c.1) :
      profile who nextInfo = (profile who priorInfo).map f := by
    subst nextInfo
    have identity : f = id := funext fun c => Subtype.ext (sameValue c)
    rw [identity, PMF.map_id]
  have law : independentProduct observed =
      (independentProduct original).map (fun choices who => copy who (choices who)) := by
    calc
      _ = independentProduct (fun who => (original who).map (copy who)) :=
        congrArg independentProduct (funext fun who =>
          coordinate who _ _ (publication_info service contract loss retention
            publicState privateState who history.trace) (copy who) (fun _ => rfl))
      _ = _ := (independentProduct_map original copy).symm
  change kept * (((independentProduct original).bind
    (fun choices => ((M).localStep history choices).map embed)) next).toReal ≤
      ((independentProduct observed).bind ((N).localStep (embed history)) next).toReal
  rw [law, PMF.bind_map]
  exact bind_same_initial_domination _ _ _ _ (fun choices _ =>
    localStep_publication_domination service contract loss retention publicState privateState
      history choices) next

/-- The bound is uniform over full policies, including fee choices,
reactive relays, and all unilateral strategy replacements. -/
theorem run_publication_domination
    (profile : Profile (M).behavioralSignature) (fuel : Nat) (next : (lossy).History) :
    kept ^ fuel * ((((M).runBehavioral profile fuel).map embed) next).toReal ≤
      (((N).runBehavioral profile fuel) next).toReal := by
  have bound := iterate_prob_domination (PMF.pure (base).initHistory) embed
    ((M).runBehavioralFrom profile 1) ((N).runBehavioralFrom profile 1)
    kept (sub_nonneg.mpr loss.property.2)
    (behavioralStep_publication_domination service contract loss retention publicState privateState
      profile) fuel next
  simpa only [PMF.pure_map, show embed (base).initHistory = (lossy).initHistory from rfl,
    ← InformationModel.runBehavioralFrom_eq_iterate, InformationModel.runBehavioral] using bound

include retention in
/-- The readout may use canonical outcomes and final application state.
The target may evolve arbitrarily after its first extra publication failure. -/
theorem publication_readout_withinTV {Outcome : Type} (observe : (base).State → Outcome)
    (profile : Profile (M).behavioralSignature) (fuel : Nat) :
    PMF.WithinTV (1 - kept ^ fuel)
      (((N).runBehavioral profile fuel).map (fun history => observe history.state))
      (((M).runBehavioral profile fuel).map (fun history => observe history.state)) := by
  apply PMF.WithinTV.symm
  apply PMF.WithinTV.of_domination _ _ (kept ^ fuel)
    (pow_le_one₀ (sub_nonneg.mpr loss.property.2) (by linarith [loss.property.1]))
  intro outcome
  have compared := map_prob_domination _ _ (kept ^ fuel)
    (run_publication_domination service contract loss retention publicState privateState
      profile fuel)
    (fun (history : (lossy).History) => observe history.state) outcome
  rw [PMF.map_comp] at compared
  exact compared

end VegasExperiments.TickLedger
