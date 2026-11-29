module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.OddsEvensBlockService
public import VegasExperiments.TimedEquilibrium
public import VegasExperiments.BlockPendingAge
public import Vegas.Examples.OddsEvensTimedDelivery
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Odds–Evens with delivered player, builder and watcher views -/

noncomputable section

namespace VegasExperiments.OddsEvensTimed

open Vegas Vegas.Examples Vegas.EventGraphRuntime
  Interaction GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

open OddsEvensBlockService (timeouts initial horizon)

abbrev Packet := Message OddsEvens.Player (WitnessedPacket OddsEvens.compiled)
abbrev PlayerDelay := OddsEvens.Player → Packet → Nat

/-- The reference prediction for the samples at a callback in the fixed
block calendar. The timed kernel itself uses the complete emission clock. -/
def referenceSamples (delay : PlayerDelay) : OddsEvensBlockService.Observation :=
  fun who view => PMF.pure
    ((view.pending.filter fun packet => delay who packet == 0).map Message.id).toFinset

instance (delay : PlayerDelay) : (referenceSamples delay).FiniteSupport where
  support_finite _ _ := by simp [referenceSamples]

abbrev app (delay : PlayerDelay) := OddsEvensBlockService.app (referenceSamples delay)
abbrev scheduler (delay : PlayerDelay) := OddsEvensBlockService.scheduler (referenceSamples delay)

/-- Real transit times can vary by emission clock and envelope. The block
calendar reads only whether an arrival is within its emission block. -/
def routedDelivery (delay : PlayerDelay)
    (route : OddsEvens.Player → (app delay).TrafficRecord → Nat) :
    TimedRuntime.Delivery (app delay) :=
  ⟨PublicView.clock, route, fun _ _ _ => some 0⟩

def delivery (delay : PlayerDelay) : TimedRuntime.Delivery (app delay) :=
  routedDelivery delay (fun who record => delay who record.envelope)

abbrev routedDriver (delay : PlayerDelay)
    (route : OddsEvens.Player → (app delay).TrafficRecord → Nat) :=
  TimedRuntime.drive (app delay) (scheduler delay)
    (TimedRuntime.environmentStep (app delay) (routedDelivery delay route))

abbrev driver (delay : PlayerDelay) :=
  TimedRuntime.drive (app delay) (scheduler delay)
    (TimedRuntime.environmentStep (app delay) (delivery delay))

abbrev protocol (delay : PlayerDelay) :=
  TimedRuntime.protocol (app delay) (driver delay) initial horizon (scheduler delay)

abbrev menu (delay : PlayerDelay) := OddsEvens.bounds.rawMenu timeouts (referenceSamples delay)

abbrev game (delay : PlayerDelay) :=
  TimedRuntime.information (app delay) (driver delay) initial horizon (scheduler delay)
    (menu delay)

/-- The clocked player observation and the predicted sample induce equal
transition laws on every legal reference prefix, under arbitrary responses. -/
theorem routed_step_agreement (delay : PlayerDelay)
    (route : OddsEvens.Player → (app delay).TrafficRecord → Nat)
    (sameBlock : ∀ who record, route who record = 0 ↔ delay who record.envelope = 0)
    {state : (app delay).ProtocolState}
    (trace : ((app delay).protocol initial horizon (scheduler delay)).Trace state)
    (joint : OddsEvens.Player → Option (app delay).Action) :
    (app delay).transition initial horizon (scheduler delay) state joint =
      TimedRuntime.transition (app delay) (routedDriver delay route)
        initial horizon (scheduler delay) state joint := by
  apply TimedRuntime.transition_eq_of_activation_agreement (app delay)
    initial horizon (scheduler delay) (routedDelivery delay route) _ trace joint
  intro control prior who chosen
  have initialEq : initial = PeriodicService.initial OddsEvens.compiled (referenceSamples delay)
      (OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := OddsEvens.setup.informationDependencies)
      OddsEvens.setup
  rw [initialEq] at prior
  have delivered := BlockPendingAge.deliveredPendingIds_at_callback
    (roster := Equiv.refl Bool) route delay sameBlock control prior who chosen
  change PMF.pure
      ((control.execution.network.pending.filter fun packet => delay who packet == 0).map
        Message.id).toFinset =
    PMF.pure ((routedDelivery delay route).sample (app delay) control.execution who)
  exact congrArg PMF.pure delivered.symm

/-- The fixed recipient/envelope delays are one choice of route. -/
theorem step_agreement (delay : PlayerDelay) {state : (app delay).ProtocolState}
    (trace : ((app delay).protocol initial horizon (scheduler delay)).Trace state)
    (joint : OddsEvens.Player → Option (app delay).Action) :
    (app delay).transition initial horizon (scheduler delay) state joint =
      TimedRuntime.transition (app delay) (driver delay) initial horizon (scheduler delay)
        state joint :=
  routed_step_agreement delay _ (fun _ _ => Iff.rfl) trace joint

private def referenceTrace (delay : PlayerDelay) {state}
    (trace : (protocol delay).Trace state) :
    ((app delay).protocol initial horizon (scheduler delay)).Trace state :=
  TimedRuntime.recoverRawTrace (app delay) (driver delay) initial horizon (scheduler delay)
    (step_agreement delay) trace

/-- These service guarantees hold on the actual clocked histories. -/
theorem protected_service (delay : PlayerDelay)
    (control : (app delay).Control) (trace : (protocol delay).Trace (some control)) :
    OpportunityAt timeouts (referenceSamples delay) control.execution (fun _ => 3) ∧
      ProtectedInclusionAt timeouts (referenceSamples delay) control.execution (fun _ => 2) ∧
      (control.remaining = 0 → control.actor = none →
        control.execution.application.config.cut.Terminal) := by
  let reference := referenceTrace delay trace
  let contract := OddsEvensBlockService.contract (referenceSamples delay)
  exact ⟨contract.opportunity _ reference, contract.inclusion _ reference,
    fun remaining idle => contract.completes _ reference ⟨remaining, idle⟩⟩

/-- Clocked delivery on an actual history obeys the source opening barrier,
including packets that arrive before block inclusion. -/
theorem opening_barrier (delay : PlayerDelay)
    (control : (app delay).Control) (trace : (protocol delay).Trace (some control))
    (unfinished : (⟨1, by decide⟩ : OddsEvens.compiled.EventId) ∉
      control.execution.application.config.cut.completed)
    (who : OddsEvens.Player) (message : Packet)
    (seen : message ∈ control.execution.deliveredArchive (app delay) PublicView.clock delay who)
    (valid : message.payload.tokenValid = true) :
    ¬ OddsEvens.IsOpeningEnvelope message :=
  OddsEvens.no_valid_delivered_opening_before_odd_binding timeouts (referenceSamples delay)
    horizon (scheduler delay) control (referenceTrace delay trace) delay who unfinished message
    seen valid

/-- A watcher computes from its own delivered archive. The sender's complete
arrival condition suffices to detect exactly that sender's violation. -/
theorem watcher_reports {Watcher : Type} (delay : PlayerDelay)
    (control : (app delay).Control) (trace : (protocol delay).Trace (some control))
    (watcherDelay : Watcher → Packet → Nat) (watcher : Watcher) (sender : OddsEvens.Player)
    (arrived : ∀ record ∈ (app delay).executionTraffic control.execution,
      record.envelope.sender = sender →
      record.observation.clock + watcherDelay watcher record.envelope ≤
        control.execution.application.clock) :
    let seen := control.execution.deliveredArchive (app delay) PublicView.clock watcherDelay watcher
    ((observedCountReports seen).find? (fun message => message.sender == sender)).isSome ↔
      ∃ message ∈ control.execution.network.inputs, message.sender = sender ∧
        countPermits control.execution.network.inputs message = false :=
  deliveredArchive_reports_sender timeouts (referenceSamples delay) initial horizon
    (scheduler delay) control (referenceTrace delay trace) watcherDelay watcher sender arrived

abbrev specification (delay : PlayerDelay) :=
  OddsEvensBlockService.specification (referenceSamples delay)

theorem bounded (delay : PlayerDelay) :
    (TimedRuntime.menuProtocol (app delay) (driver delay) initial horizon (scheduler delay)
      (menu delay)).BoundedHorizon (2 * horizon + 1) :=
  TimedRuntime.bounded_of_step_agreement (app delay) (driver delay) initial horizon
    (scheduler delay) (menu delay) (step_agreement delay)

theorem decisionRecall (delay : PlayerDelay) : (game delay).DecisionRecall :=
  TimedRuntime.decisionRecall_of_step_agreement (app delay) (driver delay)
    initial horizon (scheduler delay) (menu delay) (step_agreement delay)

/-- In the actual timed game, the intended fair assessment has a sequential
equilibrium implementation with the exact typed and settled-payoff law.
The audit settlement is the supplied count-collection model. -/
theorem fair_equilibrium (delay : PlayerDelay) :
    ∃ target : (game delay).BehavioralAssessment,
      target.IsSequentialEquilibrium (decisionRecall delay).decisionInformationAntichain
        (bounded delay).wellFoundedHistories
        (fun who history => (specification delay).payoff who history.state) ∧
      IsNash ((game delay).toBehavioralGameForm (2 * horizon + 1))
        (euPreference (fun history who => (specification delay).payoff who history.state))
        target.strategy ∧
      ((game delay).runBehavioral target.strategy (2 * horizon + 1)).bind
        (fun history => (specification delay).observation history.state) =
        OddsEvens.uniformJointDistribution := by
  classical
  obtain ⟨base⟩ := OddsEvensBlockService.fair_compilation (referenceSamples delay)
  obtain ⟨target, equilibrium, stateLaw⟩ :=
    TimedRuntime.sequentialEquilibrium_of_step_agreement (app delay) (driver delay)
      initial horizon (scheduler delay) (menu delay) (step_agreement delay)
      (fun state who => (specification delay).payoff who state) base.assessment base.equilibrium
  let _ := TimedRuntime.finiteHistory_of_step_agreement (app delay) (driver delay)
    initial horizon (scheduler delay) (menu delay) (step_agreement delay)
  let payoff :
      (TimedRuntime.menuProtocol (app delay) (driver delay) initial horizon (scheduler delay)
        (menu delay)).History → OddsEvens.Player → ℝ :=
    fun history who => (specification delay).payoff who history.state
  have truncated := (target.isSequentialEquilibrium_iff_truncated_of_bounded (game delay)
    (decisionRecall delay).decisionInformationAntichain (bounded delay).wellFoundedHistories
    (bounded delay) (fun who history => payoff history who)).mp equilibrium
  have nash := ((target.isSequentialEquilibriumFor_iff_nash_and_unreached (game delay)
    (decisionRecall delay) (bounded delay) payoff).mp truncated).2.1
  refine ⟨target, equilibrium, nash, ?_⟩
  calc
    _ = (((game delay).runBehavioral target.strategy (2 * horizon + 1)).map
          History.state).bind (specification delay).observation :=
      (PMF.bind_map _ _ _).symm
    _ = OddsEvens.uniformJointDistribution := by
      rw [stateLaw, PMF.bind_map]
      exact base.outcomeDistribution_eq.trans OddsEvens.uniform_source_joint_distribution

end VegasExperiments.OddsEvensTimed
