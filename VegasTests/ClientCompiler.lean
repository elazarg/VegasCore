module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Client.Payouts
public import VegasExamples.OddsEvens.RawEquilibrium

@[expose] public section

/-! # The uniform semantic compiler under a checked two-player ledger

The instance supplies the certificates for the builder and the audit. All player
strategies come from the generic compiler; there is no game-specific client
construction. The fair assessment specializes the same compiler and preserves
the exact joint source-configuration and settled-payoff law.
-/

noncomputable section

namespace VegasTests.ClientCompiler

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.OddsEvensLedger
open Vegas.Examples.OddsEvensRaw

def compiled (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract) :=
  specification.compile abstract equilibrium

example (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract) (who : Bool) :
    ReactiveApplication.Policy.IgnoresLeakedFields app
      ((compiled abstract equilibrium).ledgerClients who) :=
  (compiled abstract equilibrium).ledgerClients_ignoreLeakedFields who

example (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract)
    (who : Bool) (past : List app.PlayerEntry) (view : app.PlayerView) :
    ((compiled abstract equilibrium).ledgerClients who past view).support.Finite :=
  (compiled abstract equilibrium).ledgerClients_support_finite who past view

example (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract)
    (state : app.ProtocolState)
    (supported : state ∈ (app.finish initial horizon builder
      (compiled abstract equilibrium).clients none).support)
    (control : app.Control) (current : state = some control) :
    control.execution.application.config.disqualified = ∅ := by
  unfold initial at supported
  with_reducible
    exact (compiled abstract equilibrium).clients_noneDisqualified state supported control current

example (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract)
    (state : app.ProtocolState)
    (supported : state ∈ (app.finish initial horizon builder
      (compiled abstract equilibrium).clients none).support) (who : Bool) :
    GameTheory.Enforcement.TerminalAudit.charge app.stateTraffic
      (countAudit deadlines leaks specification.game.evidenceCollector.sample) state who = 0 := by
  unfold initial at supported
  with_reducible exact (compiled abstract equilibrium).clients_noCharges state supported who

example (abstract : Vegas.Examples.OddsEvens.setup.abstractModel.BehavioralAssessment)
    (equilibrium : Vegas.Examples.OddsEvens.setup.AbstractSequentialEquilibrium
      (fun _ => ()) Vegas.Examples.OddsEvens.sourceUtility abstract) :
    (app.finish initial horizon builder (compiled abstract equilibrium).ledgerClients none).bind
      (specification.game.observation) =
    (Vegas.Examples.OddsEvens.setup.abstractModel.runBehavioral abstract.strategy
      (instructionCount Vegas.Examples.OddsEvens.setup.program + 1)).map
      (Vegas.programReadoutDisqualification Vegas.Examples.OddsEvens.setup (fun _ => ())
        Vegas.Examples.OddsEvens.sourceUtility (fun _ => 0)) :=
  (compiled abstract equilibrium).ledgerClients_outcomeDistribution (by intro _ _; rfl)

def fairCompilation := compiled Vegas.Examples.OddsEvens.uniformAssessment
  Vegas.Examples.OddsEvens.uniformAssessment_equilibrium

example : (app.finish initial horizon builder fairCompilation.ledgerClients none).bind
    (specification.game.observation) =
      Vegas.Examples.OddsEvens.uniformJointDistribution := by
  exact (fairCompilation.ledgerClients_outcomeDistribution (by intro _ _; rfl)).trans
    Vegas.Examples.OddsEvens.uniform_source_joint_distribution


section MonetaryCompilation

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
  (disqualifiedValuation : Player → ℝ)
  (spec : ClientSpec setup deadlines leaks bounds horizon builder parameter
    (setup.parameterPayoutUtility valuation)
    (fun who => disqualifiedValuation who + (setup.disqualificationTransfers who : ℝ)))
  (abstract : setup.abstractModel.BehavioralAssessment)
  (equilibrium : setup.AbstractSequentialEquilibrium parameter
    (setup.parameterPayoutUtility valuation) abstract)

example :
    ((application setup deadlines leaks).finish (initialDistribution setup) horizon builder
        (spec.compile abstract equilibrium).clients none).bind spec.programPayoutObservation =
      setup.abstractPayoutDistribution abstract :=
  (spec.compile abstract equilibrium).clients_programPayouts_preserved setup deadlines leaks bounds
    horizon builder parameter (setup.parameterPayoutUtility valuation)
      (fun who => disqualifiedValuation who + (setup.disqualificationTransfers who : ℝ))
        spec abstract

end MonetaryCompilation

end VegasTests.ClientCompiler
