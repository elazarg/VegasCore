module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerGame
public import GameTheoryExtensions.Math.Probability.TotalVariation
public import GameTheory.Analysis.Protocol.RestrictionDomination

@[expose] public section

/-! # Tick-service refinement by retained transitions -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}
  [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)
  (policies : Policies Player Builder Watcher Input Body) (retention : Set.Ioc (0 : ℝ) 1)

local notation "base" => protocol service contract
local notation "revised" => protocol (service.withPolicies policies) contract
local notation "World" => State Player Builder Watcher Body App
local notation "Action" => Request Player Watcher Input

/-- All retained mass is checked against the actual joint requests at a
common world. Revised policies may depend on everything they can observe. -/
def RetainsTransitions : Prop :=
  ∀ (state next : World) (joint : Player → Action),
    retention.val * ((tick service contract state joint) next).toReal ≤
      ((tick (service.withPolicies policies) contract state joint) next).toReal

/-- Changes proved separately can be combined. Each rate is conditioned on
the same actual world and requests, so their retained fractions multiply. -/
theorem RetainsTransitions.trans
    (first : RetainsTransitions service contract policies retention)
    (revisions : Policies Player Builder Watcher Input Body) (rate : Set.Ioc (0 : ℝ) 1)
    (second : RetainsTransitions (service.withPolicies policies) contract revisions rate) :
    RetainsTransitions service contract revisions
      ⟨rate.val * retention.val, mul_pos rate.property.1 retention.property.1,
        (mul_le_of_le_one_left retention.property.1.le rate.property.2).trans
          retention.property.2⟩ := by
  intro state next joint
  change (rate.val * retention.val) * ((tick service contract state joint) next).toReal ≤ _
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (first state next joint) rate.property.1.le).trans
    (second state next joint)

variable (retained : RetainsTransitions service contract policies retention)

include retained in
theorem step_revision_domination (s next : (base).State)
    (draw : {joint // (base).Legal s joint}) :
    retention.val * (((base).step s draw) next).toReal ≤ (((revised).step s draw) next).toReal := by
  cases s with
  | none => exact mul_le_of_le_one_left ENNReal.toReal_nonneg retention.property.2
  | some world =>
      exact map_prob_domination _ _ retention.val
        (fun reached => retained world reached (fun who => (draw.1 who).getD .wait)) some next

include retained in
theorem step_revision_support (s : (base).State) (draw : {joint // (base).Legal s joint})
    {next : (base).State} (reached : next ∈ ((base).step s draw).support) :
    next ∈ ((revised).step s draw).support :=
  pmf_toReal_pos_iff.mp ((mul_pos retention.property.1 (pmf_toReal_pos_iff.mpr reached)).trans_le
    (step_revision_domination service contract policies retention retained s next draw))

/-- A retained trace is legal under the revised policies. Its states
and actions are preserved. -/
def revisionTrace {s : (base).State} : (base).Trace s → (revised).Trace s
  | .start => .start
  | .extend previous joint legal reached =>
      .extend (revisionTrace previous) joint legal
        (step_revision_support service contract policies retention retained _
          ⟨joint, legal⟩ reached)

def revisionHistory (history : (base).History) : (revised).History :=
  ⟨history.state, revisionTrace service contract policies retention retained history.trace⟩

variable {Public Private : Type} (publicState : App → Public)
  (privateState : App → Player → Private)

local notation "M" => information service contract publicState privateState
local notation "N" =>
  information (service.withPolicies policies) contract publicState privateState
local notation "embed" => revisionHistory service contract policies retention retained

theorem revision_info (who : Player) {s : (base).State} (trace : (base).Trace s) :
    (N).infoOf who (revisionTrace service contract policies retention retained trace) =
      (M).infoOf who trace := by
  induction trace with
  | start => rfl
  | @extend before after past joint legal reached ih =>
      let move : Option Action := joint who
      let lifted := (N).infoOf who (revisionTrace service contract policies retention retained past)
      let original := (M).infoOf who past
      change (localView service contract publicState privateState who after,
        lifted.2 ++ [(lifted.1, move)]) =
        (localView service contract publicState privateState who after,
          original.2 ++ [(original.1, move)])
      change lifted = original at ih
      rw [ih]

def revisionChoice (history : (base).History) (who : Player)
    (choice : (M).Choice who ((M).infoOf who history.trace)) :
    (N).Choice who ((N).infoOf who (embed history).trace) :=
  ⟨choice.1, by
    change choice.1 ∈ (M).menu who ((N).infoOf who
      (revisionTrace service contract policies retention retained history.trace))
    rw [revision_info service contract policies retention retained publicState privateState]
    exact choice.2⟩

open Classical in
private theorem localStep_revision_domination (history : (base).History)
    (choices : ∀ who, (M).Choice who ((M).infoOf who history.trace)) (next : (revised).History) :
    retention.val * ((((M).localStep history choices).map embed) next).toReal ≤
      (((N).localStep (embed history) (fun who =>
        revisionChoice service contract policies retention retained publicState privateState
          history who (choices who))) next).toReal := by
  by_cases stopped : (base).terminal history.state
  · have stopped' : (revised).terminal (embed history).state := stopped
    rw [InformationModel.localStep, InformationModel.localStep, dite_eq_left stopped,
      dite_eq_left stopped', PMF.pure_map]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg retention.property.2
  · have stopped' : ¬ (revised).terminal (embed history).state := stopped
    have legal : (base).Legal history.state (fun who => (choices who).1) :=
      (base).legal_of_legalOption stopped fun who =>
        ((M).menu_adequate who history.trace (choices who).1).mp (choices who).2
    let draw := (⟨fun who => (choices who).1, legal⟩ : {joint // (base).Legal history.state joint})
    let sourceStep := (base).step history.state draw
    let targetStep := (revised).step history.state draw
    let extend : (base).State → PMF (revised).History := fun state =>
      if arrived : state ∈ targetStep.support then
        PMF.pure ((embed history).extend draw.2 arrived)
      else PMF.pure (embed history)
    have lifted : ((M).localStep history choices).map embed = sourceStep.bind extend := by
      unfold InformationModel.localStep
      rw [dite_eq_right stopped, map_bindOnSupport]
      apply bindOnSupport_eq_bind_of_eq_on_support
      intro state arrived
      have arrived' :=
        step_revision_support service contract policies retention retained _ draw arrived
      rw [PMF.pure_map, show extend state = PMF.pure ((embed history).extend draw.2 arrived') by
        exact dite_eq_left arrived']
      rfl
    have targetLaw : (N).localStep (embed history) (fun who =>
        revisionChoice service contract policies retention retained publicState privateState
          history who (choices who)) = targetStep.bind extend := by
      unfold InformationModel.localStep
      rw [dite_eq_right stopped']
      change (targetStep.bindOnSupport fun _ arrived =>
        PMF.pure ((embed history).extend draw.2 arrived)) = _
      exact bindOnSupport_eq_bind_of_eq_on_support _ fun state arrived =>
        (show extend state = _ from dite_eq_left arrived).symm
    rw [lifted, targetLaw]
    exact prob_bind_ge_mul sourceStep targetStep retention.val
      (fun state =>
        step_revision_domination service contract policies retention retained
          history.state state draw)
      extend next

private theorem behavioralStep_revision_domination
    (profile : Profile (M).behavioralSignature) (history : (base).History)
    (next : (revised).History) :
    retention.val * ((((M).runBehavioralFrom profile 1 history).map embed) next).toReal ≤
      (((N).runBehavioralFrom profile 1 (embed history)) next).toReal := by
  rw [InformationModel.runBehavioralFrom_one_localStep,
    InformationModel.runBehavioralFrom_one_localStep, PMF.map_bind]
  let original who := profile who ((M).infoOf who history.trace)
  let observed who := profile who ((N).infoOf who (embed history).trace)
  let copy who := revisionChoice service contract policies retention retained
    publicState privateState history who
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
          coordinate who _ _ (revision_info service contract policies retention retained
            publicState privateState who history.trace) (copy who) (fun _ => rfl))
      _ = _ := (independentProduct_map original copy).symm
  change retention.val * (((independentProduct original).bind
    (fun choices => ((M).localStep history choices).map embed)) next).toReal ≤
      ((independentProduct observed).bind ((N).localStep (embed history)) next).toReal
  rw [law, PMF.bind_map]
  exact bind_same_initial_domination _ _ _ _ (fun choices _ =>
    localStep_revision_domination service contract policies retention retained
      publicState privateState history choices) next

/-- The bound is uniform over full policies and starts from any legal
history. It applies after any past fees, retries, or relays. -/
theorem runFrom_revision_domination
    (profile : Profile (M).behavioralSignature) (fuel : Nat)
    (start : (base).History) (next : (revised).History) :
    retention.val ^ fuel * ((((M).runBehavioralFrom profile fuel start).map embed) next).toReal ≤
      (((N).runBehavioralFrom profile fuel (embed start)) next).toReal := by
  have bound := iterate_prob_domination (PMF.pure start) embed
    ((M).runBehavioralFrom profile 1) ((N).runBehavioralFrom profile 1)
    retention.val retention.property.1.le
    (behavioralStep_revision_domination service contract policies retention retained
      publicState privateState profile) fuel next
  simpa only [PMF.pure_map, ← InformationModel.runBehavioralFrom_eq_iterate] using bound

include retained in
/-- Readout error follows from retained mass on complete histories. The
revised policies can change later observations and relay opportunities. -/
theorem revision_readoutFrom_withinTV {Outcome : Type} (observe : (base).State → Outcome)
    (profile : Profile (M).behavioralSignature) (fuel : Nat) (start : (base).History) :
    PMF.WithinTV (1 - retention.val ^ fuel)
      (((N).runBehavioralFrom profile fuel (embed start)).map
        (fun history => observe history.state))
      (((M).runBehavioralFrom profile fuel start).map (fun history => observe history.state)) := by
  apply PMF.WithinTV.symm
  apply PMF.WithinTV.of_domination _ _ (retention.val ^ fuel)
    (pow_le_one₀ retention.property.1.le retention.property.2)
  intro outcome
  have compared := map_prob_domination _ _ (retention.val ^ fuel)
    (runFrom_revision_domination service contract policies retention retained
      publicState privateState profile fuel start)
    (fun (history : (revised).History) => observe history.state) outcome
  rw [PMF.map_comp] at compared
  exact compared

include retained in
theorem revision_readout_withinTV {Outcome : Type} (observe : (base).State → Outcome)
    (profile : Profile (M).behavioralSignature) (fuel : Nat) :
    PMF.WithinTV (1 - retention.val ^ fuel)
      (((N).runBehavioral profile fuel).map (fun history => observe history.state))
      (((M).runBehavioral profile fuel).map (fun history => observe history.state)) :=
  revision_readoutFrom_withinTV service contract policies retention retained publicState
    privateState observe profile fuel (base).initHistory

include retained in
/-- An event certain under the reference service retains this much probability
under every revised policy, even when the revision changes its later views. -/
theorem revision_event_probability (event : (base).State → Prop)
    (certain : ∀ history : (base).History, event history.state)
    (profile : Profile (M).behavioralSignature) (fuel : Nat) :
    retention.val ^ fuel ≤
      (((N).runBehavioral profile fuel).toOuterMeasure {history | event history.state}).toReal := by
  classical
  let observe (state : (base).State) := decide (event state)
  have reference : (((M).runBehavioral profile fuel).map (fun h => observe h.state)) =
      PMF.pure true := by
    rw [← PMF.map_const ((M).runBehavioral profile fuel) true]
    exact map_congr_on_support _ (fun history _ => decide_eq_true (certain history))
  have bound := (revision_readout_withinTV service contract policies retention retained
    publicState privateState observe profile fuel).apply true
  rw [reference, PMF.pure_apply_self, ENNReal.toReal_one] at bound
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at bound
  have eventOfTrue : (fun history : (revised).History => observe history.state) ⁻¹' {true} =
      {history | event history.state} := by
    ext history
    simp [observe]
  rw [eventOfTrue] at bound
  exact (by linarith [(abs_le.mp bound).1])

include retained in
/-- For a continuation starting from player beliefs, the operational error
adds to the error of comparing the two posterior laws. -/
theorem revision_continuation_withinTV {Outcome : Type} (observe : (base).State → Outcome)
    (profile : Profile (M).behavioralSignature) (fuel : Nat)
    (belief : PMF (base).History) (updated : PMF (revised).History) {beliefError : ℝ}
    (posterior : PMF.WithinTV beliefError updated (belief.map embed)) :
    PMF.WithinTV (beliefError + (1 - retention.val ^ fuel))
      ((updated.bind ((N).runBehavioralFrom profile fuel)).map (fun h => observe h.state))
      ((belief.bind ((M).runBehavioralFrom profile fuel)).map (fun h => observe h.state)) := by
  let reference : (base).History → PMF Outcome := fun history =>
    ((M).runBehavioralFrom profile fuel history).map (fun final => observe final.state)
  let revisedKernel : (revised).History → PMF Outcome := fun history =>
    ((N).runBehavioralFrom profile fuel history).map (fun final => observe final.state)
  have starting := posterior.bind_left revisedKernel
  rw [PMF.bind_map] at starting
  have matched : PMF.WithinTV (1 - retention.val ^ fuel)
      (belief.bind (revisedKernel ∘ embed)) (belief.bind reference) :=
    PMF.WithinTV.bind_right belief fun history _ =>
      revision_readoutFrom_withinTV service contract policies retention retained
        publicState privateState observe profile fuel history
  rw [PMF.map_bind, PMF.map_bind]
  exact starting.trans matched

end VegasExperiments.TickLedger
