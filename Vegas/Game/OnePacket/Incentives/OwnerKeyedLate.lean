module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.OwnerKeyed
public import Vegas.Game.OnePacket.Incentives.OwnerInfoSite

@[expose] public section

/-! # Agreeing base laws at two late sites with one key

At two late-delivery sites of `who` with the same late-delivery key, at neither
of which `who` owes a failure, the owner swap between their views sends the
first site's information state to the second's (`Vegas.ownerSwap_info`), so in
a well-formed setup with hidden initial cells independent given an observed
public initial signal their base laws agree
on every payoff of the operational record (`Vegas.ownerSwap_BaseExpectationAgrees_late`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph} [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **Agreeing base laws at two late sites with one key.** -/
theorem ownerSwap_BaseExpectationAgrees_late
    {Public : Type*} (signal : State L setup.context → Public)
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (wellFormed : setup.WellFormed) (independent : setup.PrivateInputsIndependentGiven signal)
    (observable : setup.PublicInitialSignal signal)
    (covers : bounds.CoversInputValues)
    (assessment : setup.intendedModel.BehavioralAssessment)
    (weight : List (Option (OperationalState setup timeouts leaks)) → ℝ) {who : Player}
    {site₁ site₂ : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who}
    {past₁ past₂ : List (application setup timeouts leaks).PlayerEntry}
    {view₁ view₂ : (application setup timeouts leaks).PlayerView}
    (firstSite : site₁.1 = some (past₁, view₁)) (secondSite : site₂.1 = some (past₂, view₂))
    (sameKey : lateKey setup timeouts leaks who site₁.1 = lateKey setup timeouts leaks who site₂.1)
    (firstDebtFree : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site₁.1, ∀ point,
      nativeDecodedState setup timeouts leaks history.1.state = some point →
        ¬ ProtocolState.OwesFailure who setup.program point)
    (secondDebtFree : ∀ history : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who site₂.1, ∀ point,
      nativeDecodedState setup timeouts leaks history.1.state = some point →
        ¬ ProtocolState.OwesFailure who setup.program point)
    (firstLate : LateDelivery setup timeouts leaks who site₁.1)
    (secondLate : LateDelivery setup timeouts leaks who site₂.1)
    (payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ) :
    BaseExpectationAgrees (timeouts := timeouts)
      (fun history => othersSourceWeight setup timeouts leaks bounds horizon scheduler
        assessment who
        history.trace * weight (operationalRecord setup timeouts leaks bounds horizon scheduler
          history.trace))
      (fun history => RegularTrace setup timeouts leaks bounds horizon scheduler assessment who
        history.trace) site₁ site₂ payoff :=
  ownerSwap_BaseExpectationAgrees (timeouts := timeouts) signal wellFormed independent observable
    covers
    assessment
    weight firstSite secondSite sameKey firstDebtFree secondDebtFree
    (ownerSwap_info (timeouts := timeouts) firstSite secondSite sameKey firstDebtFree secondDebtFree
      firstLate
      secondLate) payoff

end Vegas
