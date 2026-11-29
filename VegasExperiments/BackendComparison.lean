module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.RetainedQueueBackend
public import Vegas.Game.PaymentPreservation

@[expose] public section

/-! # Comparing independently certified raw backends

Both executions use the same source and wire catalogue. Each supplies
its own latency, completion, information and enforcement hypotheses.
The certificate compares the two compiled artifacts at the typed source
readout and verifies Nash for each actual raw deviation space.
-/

noncomputable section

namespace VegasExperiments.BackendComparison

open Vegas Vegas.Examples Vegas.EventGraphRuntime Vegas.SourceProgram Interaction
  GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability GameTheory.Enforcement

section Generic

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {bounds : MessageBounds setup.informationGraph}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}

/-- A compiled artifact is Nash on its own bounded raw menu, with its
initialized readout and payoff law attached to the same strategy. -/
theorem raw_nash
    {timeouts : EventTimeouts setup.informationGraph}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility
      excludedPayoff} {intended : setup.intendedModel.BehavioralAssessment}
    (implementation : ClientCompilation spec intended) :
    IsNash (((bounds.rawMenu timeouts leaks).information (initialDistribution setup)
      horizon scheduler).toBehavioralGameForm (2 * horizon + 1))
      (euPreference (fun h who => spec.payoff who h.state)) implementation.assessment.strategy := by
  classical
  let _ := spec.finiteNature
  let raw := bounds.rawMenu timeouts leaks
  let initial := initialDistribution setup
  let model := raw.information initial horizon scheduler
  let stop := raw.bounded initial horizon scheduler
  let actorRecall := raw.decisionRecall initial horizon scheduler
  have truncated := (implementation.assessment.isSequentialEquilibrium_iff_truncated_of_bounded
    model actorRecall.decisionInformationAntichain stop.wellFoundedHistories stop
    (fun who h => spec.payoff who h.state)).mp implementation.equilibrium
  exact ((implementation.assessment.isSequentialEquilibriumFor_iff_nash_and_unreached
    model actorRecall stop (fun h who => spec.payoff who h.state)).mp truncated).2.1

variable {firstTimeouts secondTimeouts : EventTimeouts setup.informationGraph}
  {firstObservation secondObservation :
    MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {firstHorizon secondHorizon : Nat}
  {firstScheduler : (application setup firstTimeouts firstObservation).Scheduler}
  {secondScheduler : (application setup secondTimeouts secondObservation).Scheduler}

local notation "initial" => initialDistribution setup
local notation "firstMenu" => bounds.rawMenu firstTimeouts firstObservation
local notation "secondMenu" => bounds.rawMenu secondTimeouts secondObservation

/-- Two backends can serve different histories, expose different information
and enforce through different audit laws. Each backend retains its proof
obligations and the two artifacts have exactly the same implemented law. -/
theorem compile_both
    (first : ClientSpec setup firstTimeouts firstObservation bounds firstHorizon firstScheduler
      parameter utility excludedPayoff)
    (second : ClientSpec setup secondTimeouts secondObservation bounds secondHorizon secondScheduler
      parameter utility excludedPayoff)
    (intended : setup.intendedModel.BehavioralAssessment)
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ left : ClientCompilation first intended, ∃ right : ClientCompilation second intended,
      (((firstMenu).run initial firstHorizon firstScheduler left.assessment.strategy).bind
          (fun h => first.observation h.state)) =
        (((secondMenu).run initial secondHorizon secondScheduler right.assessment.strategy).bind
          (fun h => second.observation h.state)) := by
  obtain ⟨left⟩ := intended_raw_sequentialEquilibrium_preserved first intended equilibrium
  obtain ⟨right⟩ := intended_raw_sequentialEquilibrium_preserved second intended equilibrium
  exact ⟨left, right, left.outcomeDistribution_eq.trans right.outcomeDistribution_eq.symm⟩

local notation "firstApp" => application setup firstTimeouts firstObservation
local notation "secondApp" => application setup secondTimeouts secondObservation

/-- The comparison also applies to physical clients decoded from the raw
assessments, with the same law of executable program payments. -/
theorem decoded_payments_eq
    {first : ClientSpec setup firstTimeouts firstObservation bounds firstHorizon firstScheduler
      parameter utility excludedPayoff}
    {second : ClientSpec setup secondTimeouts secondObservation bounds secondHorizon secondScheduler
      parameter utility excludedPayoff}
    {intended : setup.intendedModel.BehavioralAssessment}
    (left : ClientCompilation first intended) (right : ClientCompilation second intended) :
    ((firstApp).finish initial firstHorizon firstScheduler left.clients none).bind
        first.programPaymentObservation =
      ((secondApp).finish initial secondHorizon secondScheduler right.clients none).bind
        second.programPaymentObservation := by
  have leftLaw := ClientCompilation.clients_programPayments_preserved setup firstTimeouts
    firstObservation bounds firstHorizon firstScheduler parameter utility excludedPayoff
    first intended left
  have rightLaw := ClientCompilation.clients_programPayments_preserved setup secondTimeouts
    secondObservation bounds secondHorizon secondScheduler parameter utility excludedPayoff
    second intended right
  exact leftLaw.trans rightLaw.symm

end Generic

open RetainedQueueBackend (peerGossip)

local notation "firstSpec" => OddsEvensRaw.specification
local notation "secondSpec" => RetainedQueueBackend.specification peerGossip
local notation "firstMenu" =>
  OddsEvens.bounds.rawMenu OddsEvensService.timeouts OddsEvensService.leaks
local notation "secondMenu" => RetainedQueueBackend.menu peerGossip

/-- The periodic compiler and the retained queue with directed player gossip
serve every common intended assessment. The second artifact also settles
with delivered evidence and reserved capacity. -/
theorem periodic_and_retained
    (window : LocalCountSettlement.Window OddsEvens.compiled)
    (intended : OddsEvens.setup.intendedModel.BehavioralAssessment)
    (equilibrium : OddsEvens.setup.IntendedSequentialEquilibrium (fun _ => ())
      OddsEvens.sourceUtility intended) :
    ∃ left : ClientCompilation firstSpec intended,
      ∃ right : ClientCompilation (RetainedQueueBackend.certain peerGossip) intended,
        IsNash (((firstMenu).information OddsEvensService.initial OddsEvensService.horizon
          OddsEvensService.scheduler).toBehavioralGameForm (2 * OddsEvensService.horizon + 1))
          (euPreference (fun h who => (firstSpec).payoff who h.state))
          left.assessment.strategy ∧
        right.assessment.IsSequentialEquilibrium
          ((secondMenu).decisionInformationAntichain RetainedQueueBackend.initial
            RetainedQueueBackend.horizon (RetainedQueueBackend.scheduler peerGossip))
          ((secondMenu).bounded RetainedQueueBackend.initial
            RetainedQueueBackend.horizon
            (RetainedQueueBackend.scheduler peerGossip)).wellFoundedHistories
          (fun who h => AuditedTimedCompilation.payoff secondSpec window who h.state) ∧
        IsNash (((secondMenu).information RetainedQueueBackend.initial
          RetainedQueueBackend.horizon (RetainedQueueBackend.scheduler peerGossip)
            ).toBehavioralGameForm (2 * RetainedQueueBackend.horizon + 1))
          (euPreference (fun h who => AuditedTimedCompilation.payoff secondSpec window
            who h.state)) right.assessment.strategy ∧
        (((firstMenu).run OddsEvensService.initial OddsEvensService.horizon
          OddsEvensService.scheduler left.assessment.strategy).bind
            (fun h => (firstSpec).observation h.state)) =
          (((secondMenu).run RetainedQueueBackend.initial RetainedQueueBackend.horizon
            (RetainedQueueBackend.scheduler peerGossip) right.assessment.strategy).bind
              (fun h => AuditedTimedCompilation.observation secondSpec window h.state)) ∧
        (OddsEvensService.app.finish OddsEvensService.initial OddsEvensService.horizon
          OddsEvensService.scheduler left.clients none).bind (firstSpec).programPaymentObservation =
          ((RetainedQueueBackend.app peerGossip).finish RetainedQueueBackend.initial
            RetainedQueueBackend.horizon (RetainedQueueBackend.scheduler peerGossip)
            right.clients none).bind
            (RetainedQueueBackend.certain peerGossip).programPaymentObservation := by
  obtain ⟨left⟩ := intended_raw_sequentialEquilibrium_preserved firstSpec intended equilibrium
  obtain ⟨right, sequential, nash, same⟩ :=
    RetainedQueueBackend.preserves peerGossip window intended equilibrium
  exact ⟨left, right, raw_nash left, sequential, nash,
    left.outcomeDistribution_eq.trans same.symm, decoded_payments_eq left right⟩

end VegasExperiments.BackendComparison
