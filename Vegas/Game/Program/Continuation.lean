module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.SetupBehavioral
public import Vegas.Source.Language.InitialState
public import GameTheory.Protocol.SingleMover
public import GameTheory.Protocol.StateKernel
public import GameTheory.Protocol.BehavioralAssessment
public import Vegas.Source.Protocol.StateKernel

@[expose] public section

/-! # Source continuation values depend on the source state

The existing source state contains its private inputs and original action
memory. Every legal behavioral policy has an equivalent syntactic policy.
Consequently the standard sequential-equilibrium continuation evaluator factors
through that state, including for whole-policy deviations. Preserving its belief
marginal suffices for utilities of the terminal typed store; full histories need
not be identified across an implementation's different step counts.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (admission : AdmissionRules setup.program)

/-- A payoff spread bound on terminal legal histories. Values on impossible
records of disqualifications and unsupported initial parameters are unrestricted. -/
def TerminalPayoffSpread {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (bound : ℝ) : Prop :=
  ∀ high low : (setup.disqualificationProtocol admission).History,
    (setup.disqualificationProtocol admission).terminal high.state →
    (setup.disqualificationProtocol admission).terminal low.state →
    ∀ who,
      (setup.terminalConfig? high.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who) -
        (setup.terminalConfig? low.state).elim 0
          (fun terminal => utility (setup.parameterOutcome parameter terminal) who) ≤ bound

/-- Decode arbitrary legal behavioral policies, uniformly over the setup draw. -/
def decodeBehavioralProfile
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature) :
    BehavioralProfile setup.program :=
  fun who => ((setup.behavioralPolicyEquiv admission who).symm (profile who)).1

/-- Decoding a unilateral deviation decodes the deviating coordinate alone. -/
theorem decodeBehavioralProfile_update
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature) (who : Player)
    (policy : BehavioralPolicy who setup.program)
    (allowed : policy.Admitted setup.program admission) :
    setup.decodeBehavioralProfile admission
        (Profile.update profile who ((setup.behavioralPolicyEquiv admission who)
          ⟨policy, allowed⟩)) =
      Function.update (setup.decodeBehavioralProfile admission profile) who policy := by
  funext player
  by_cases same : player = who
  · subst player
    simp only [decodeBehavioralProfile, Profile.update, Function.update_self,
      Equiv.symm_apply_apply]
  · simp only [decodeBehavioralProfile, Profile.update, Function.update_of_ne same]

open Classical in
/-- The state law of one actual protocol step, with its ordinary terminal
absorption. It uses the protocol's existing observations and transition. -/
def behavioralStateStep [Fintype Player]
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature)
    (state : setup.ProtocolState) : PMF setup.ProtocolState :=
  if state.elim False (SourceProgram.ProtocolState.terminal setup.program) then
    PMF.pure state
  else
    (independentProduct fun who => profile who (setup.protocolObserve who state)).bind
      fun choices => setup.protocolStep state (fun who => (choices who).1)

/-- Forgetting history commutes with ordinary iteration of the actual source
step law. The history runner remains the defining execution semantics. -/
theorem runBehavioralFrom_state [Fintype Player]
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature)
    (fuel : Nat) (history : (setup.disqualificationProtocol admission).History) :
    ((setup.disqualificationModel admission).runBehavioralFrom profile fuel history).map
      History.state = (fun law => law.bind (setup.behavioralStateStep admission profile))^[fuel]
        (PMF.pure history.state) := by
  apply ExecutionProtocol.runRandomizedFor_map_state
  · intro state stopped
    exact ite_eq_left stopped
  · intro current running
    change ((setup.disqualificationModel admission).behavioralJoint profile current.trace
      running).bind ((setup.disqualificationProtocol admission).step current.state) = _
    rw [InformationModel.behavioralJoint_eq_independentProduct, PMF.bind_map]
    unfold behavioralStateStep
    have active : ¬ current.state.elim False
        (SourceProgram.ProtocolState.terminal setup.program) := running
    rw [ite_eq_right active]
    change (independentProduct fun who => profile who
      ((setup.disqualificationModel admission).infoOf who current.trace)).bind
        (fun choices => setup.protocolStep current.state (fun who => (choices who).1)) = _
    have observed (who : Player) : (setup.disqualificationModel admission).infoOf who current.trace
        = setup.protocolObserve who current.state := setup.protocol_info admission who current.trace
    have infos : (fun who => (setup.disqualificationModel admission).infoOf who current.trace) =
        (fun who => setup.protocolObserve who current.state) := funext observed
    exact congrArg (fun infos =>
      (independentProduct fun who => profile who (infos who)).bind fun choices =>
        setup.protocolStep current.state (fun who => (choices who).1)) infos

theorem runBehavioralFrom_terminalConfig [Finite Player]
    (profile : Profile (setup.disqualificationModel admission).behavioralSignature)
    (fuel : Nat) (history : (setup.disqualificationProtocol admission).History)
    (enough : setup.protocolRemaining history.state ≤ fuel) :
    ((setup.disqualificationModel admission).runBehavioralFrom profile fuel history).map
        (fun final => setup.terminalConfig? final.state) =
      (setup.continuationDistribution (setup.decodeBehavioralProfile admission profile)
        history.state).map
        some := by
  have permitted (who : Player) :
      (setup.decodeBehavioralProfile admission profile who).Admitted setup.program admission :=
    ((setup.behavioralPolicyEquiv admission who).symm (profile who)).2
  have same : (fun who => setup.toProtocolBehavioralPolicy admission who
      (setup.decodeBehavioralProfile admission profile who) (permitted who)) = profile :=
    funext fun who => (setup.behavioralPolicyEquiv admission who).apply_symm_apply (profile who)
  have law := setup.protocol_runBehavioralFrom_eq admission
    (setup.decodeBehavioralProfile admission profile) permitted fuel history enough
  rw [(setup.disqualificationModel admission).runSingleMoverBehavioralFrom_eq_runBehavioralFrom,
    same] at law
  exact law

end Vegas.SourceProgram.Setup

namespace Vegas.SourceProgram

/-! ## State kernel for the initialized source protocol -/

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]

namespace Setup

variable (setup : Setup (Player := Player) (L := L))
  (admission : AdmissionRules setup.program)

/-- Encoding the syntactic policies gives exactly their action-marginal
kernel after setup, with only the existing `some` state embedding. -/
theorem behavioralStateStep_encoded_some
    (profile : BehavioralProfile setup.program)
    (permitted : ∀ who, (profile who).Admitted setup.program admission)
    (state : SourceProgram.ProtocolState setup.program) :
    setup.behavioralStateStep admission
        (fun who => setup.toProtocolBehavioralPolicy admission who (profile who) (permitted who))
        (some state) =
      (ProtocolState.behavioralStateStep setup.program profile state).map some := by
  classical
  by_cases stopped : ProtocolState.terminal setup.program state
  · simp [behavioralStateStep, ProtocolState.behavioralStateStep, stopped, PMF.pure_map]
  · simp only [behavioralStateStep, Option.elim_some, stopped, ite_false, protocolStep,
      ProtocolState.behavioralStateStep, PMF.map_bind]
    let choices who := setup.toProtocolBehavioralPolicy admission who
      (profile who) (permitted who) (setup.protocolObserve who (some state))
    have factors :
        independentProduct (fun who => (profile who).protocolAction setup.program
          (ProtocolState.observe who setup.program state)) =
        (independentProduct choices).map (fun selected who => (selected who).1) := by
      rw [independentProduct_map]
      congr 1
      funext who
      exact (setup.toProtocolBehavioralPolicy_map_val admission who (profile who)
        (permitted who) (some (ProtocolState.observe who setup.program state))).symm
    rw [factors, PMF.bind_map]
    rfl

end Setup

end Vegas.SourceProgram
