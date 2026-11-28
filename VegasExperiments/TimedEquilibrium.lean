module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedInformation
public import VegasExperiments.TimedStepAgreement
public import Interaction.ReactiveFiniteAssessment
public import GameTheory.Analysis.Protocol.RestrictionExtension
public import GameTheoryExtensions.Protocol.ContinuationHorizon

@[expose] public section

/-! # Exact equilibrium transport under reachable step agreement -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] [Finite Player] (app : ReactiveApplication Player)
  (delivery : Delivery app) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler) (menu : app.ResponseMenu)
  [app.FiniteNature initial scheduler]
  (agrees : ∀ {state : app.ProtocolState},
    (app.protocol initial horizon scheduler).Trace state →
    ∀ joint : Player → Option app.Action, app.transition initial horizon scheduler state joint =
      transition app delivery initial horizon scheduler state joint)

local notation "base" => menu.protocol initial horizon scheduler
local notation "baseModel" => menu.information initial horizon scheduler
local notation "timed" => menuProtocol app delivery initial horizon scheduler menu
local notation "timedModel" => information app delivery initial horizon scheduler menu
local notation "fuel" => (2 * horizon + 1)

include agrees

omit [Finite Player] [app.FiniteNature initial scheduler] in
theorem bounded_of_step_agreement : (timed).BoundedHorizon fuel := by
  intro state trace enough
  let recovered := recoverTrace app delivery initial horizon scheduler agrees menu trace
  have length := transport_length app delivery initial horizon scheduler agrees menu recovered
  rw [transport_recover] at length
  apply menu.bounded initial horizon scheduler state recovered
  exact length ▸ enough

omit [Finite Player] [app.FiniteNature initial scheduler] in
private theorem support_of_agreement {state : app.ProtocolState}
    (trace : (base).Trace state) (joint : Player → Option app.Action) :
    (transition app delivery initial horizon scheduler state joint).support ⊆
      (app.transition initial horizon scheduler state joint).support := by
  rw [← agrees (menu.toRawTrace initial horizon scheduler trace) joint]

omit [Finite Player] [app.FiniteNature initial scheduler] in
theorem decisionRecall_of_step_agreement : (timedModel).DecisionRecall :=
  decisionRecall app delivery initial horizon scheduler menu
    (support_of_agreement app delivery initial horizon scheduler menu agrees)

theorem finiteHistory_of_step_agreement : Finite (timed).History :=
  finiteHistory app delivery initial horizon scheduler menu
    (support_of_agreement app delivery initial horizon scheduler menu agrees)

/-- A supplied reference SE transports to the timed game with the exact
terminal state law. The structural restriction adds no actions; the
generic extension theorem supplies the target belief system. -/
theorem sequentialEquilibrium_of_step_agreement (payoff : app.ProtocolState → Player → ℝ)
    (source : (baseModel).BehavioralAssessment)
    (sourceEquilibrium : source.IsSequentialEquilibrium
      (menu.decisionInformationAntichain initial horizon scheduler)
      (menu.bounded initial horizon scheduler).wellFoundedHistories
      (fun who history => payoff history.state who)) :
    ∃ target : (timedModel).BehavioralAssessment,
      target.IsSequentialEquilibrium
        (decisionRecall_of_step_agreement app delivery initial horizon scheduler menu
          agrees).decisionInformationAntichain
        (bounded_of_step_agreement app delivery initial horizon scheduler menu
          agrees).wellFoundedHistories
        (fun who history => payoff history.state who) ∧
      ((timedModel).runBehavioral target.strategy fuel).map History.state =
        ((baseModel).runBehavioral source.strategy fuel).map History.state := by
  classical
  let embedding := exactRestriction app delivery initial horizon scheduler agrees menu
  let : Fintype Player := Fintype.ofFinite Player
  let : Finite (timed).History := finiteHistory app delivery initial horizon scheduler menu
    (support_of_agreement app delivery initial horizon scheduler menu agrees)
  let targetRecall := decisionRecall_of_step_agreement app delivery initial horizon scheduler
    menu agrees
  let baseBounded := menu.bounded initial horizon scheduler
  let targetBounded := bounded_of_step_agreement app delivery initial horizon scheduler menu agrees
  let uniform : ∀ who, (timedModel).BehavioralPolicy who :=
    menu.uniformPolicy initial horizon scheduler
  have mixed : ∀ who (site : (timedModel).InformationSite who) choice,
      choice ∈ (uniform who site.1).support := by
    intro who site choice
    let : Fintype ((timedModel).Choice who site.1) :=
      Fintype.ofFinite ((baseModel).Choice who site.1)
    exact mem_support_uniformLaw choice
  let reference := (timedModel).bayesAssessment uniform mixed
    targetRecall.decisionInformationAntichain
  obtain ⟨target, equilibrium, _, _, law, _⟩ :=
    embedding.sequentialEquilibrium_extends_of_indifference
      (menu.decisionInformationAntichain initial horizon scheduler)
      baseBounded.wellFoundedHistories targetBounded.wellFoundedHistories
      reference mixed targetRecall
      (fun who history => payoff history.state who)
      (fun who history => payoff history.state who)
      (fun _ _ => rfl)
      (fun _ => Or.inl fun _ choice => ⟨choice, rfl⟩) source sourceEquilibrium
  refine ⟨target, equilibrium, ?_⟩
  have stateLaw := congrArg (fun (law : PMF (timed).History) => law.map History.state) law
  rw [PMF.map_comp, (baseModel).runBehavioralTerminalFrom_initHistory _
    _ baseBounded, (timedModel).runBehavioralTerminalFrom_initHistory _
    _ targetBounded] at stateLaw
  exact stateLaw.symm

end VegasExperiments.TimedRuntime
