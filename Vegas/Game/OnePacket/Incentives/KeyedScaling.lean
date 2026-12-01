module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.KeyedRecords
public import Vegas.Game.OnePacket.History.SwapRecord

@[expose] public section

/-! # Record fibers from a correspondence scaling the base weight

A bijection between the histories of two sites that keeps regularity and the
operational record, and multiplies the base weight by a common nonzero factor,
makes every record fiber of the second site that multiple of the first's
(`Vegas.fiber_of_equiv_scaled`), so the sites' normalized base laws agree
(`Vegas.BaseExpectationAgrees_of_equiv_scaled`). An exchange of the owner's hidden
initial values scales the prior by such a common factor when hidden initial
cells are independent, so a hidden swap scaling the base weight by a common
factor gives agreeing base laws (`Vegas.BaseExpectationAgrees_of_swap_scaled`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  [Fintype Player] {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

open Classical in
/-- **Scaled fibers from a correspondence.** A bijection between the histories
of two sites keeping regularity and the operational record, and multiplying the
base weight by `factor`, multiplies each record's regular base weight by
`factor`. -/
theorem fiber_of_equiv_scaled {who : Player}
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (base : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → ℝ)
    (regular : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → Prop)
    (first second : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who)
    (swap : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
      who
        first.1 ≃
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory who
        second.1)
    (regularEq : ∀ history, regular (swap history).1 ↔ regular history.1)
    (recordEq : ∀ history, operationalRecord setup timeouts leaks bounds horizon scheduler
      (swap history).1.trace = operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace)
    (factor : ℝ) (baseEq : ∀ history, base (swap history).1 = factor * base history.1)
    (record : List (Option (OperationalState setup timeouts leaks))) :
    ∑' b : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
      who
        second.1, (if regular b.1 ∧
          operationalRecord setup timeouts leaks bounds horizon scheduler b.1.trace = record then
        base b.1 else 0) =
      factor * ∑' a : (onePacketInformation setup timeouts leaks bounds horizon
        scheduler).InformationHistory who first.1, (if regular a.1 ∧
          operationalRecord setup timeouts leaks bounds horizon scheduler a.1.trace = record then
        base a.1 else 0) := by
  rw [← swap.tsum_eq, ← tsum_mul_left]
  apply tsum_congr
  intro history
  simp only [regularEq, recordEq, baseEq, mul_ite, mul_zero]

open Classical in
/-- **Base agreement from a scaling correspondence.** -/
theorem BaseExpectationAgrees_of_equiv_scaled {who : Player}
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (base : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → ℝ)
    (regular : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → Prop)
    (first second : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who)
    (swap : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory
      who
        first.1 ≃
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationHistory who
        second.1)
    (regularEq : ∀ history, regular (swap history).1 ↔ regular history.1)
    (recordEq : ∀ history, operationalRecord setup timeouts leaks bounds horizon scheduler
      (swap history).1.trace = operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace)
    (factor : ℝ) (factor_ne : factor ≠ 0)
    (baseEq : ∀ history, base (swap history).1 = factor * base history.1)
    (payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ) :
    BaseExpectationAgrees (timeouts := timeouts) base regular first second payoff :=
  BaseExpectationAgrees_of_fibers (timeouts := timeouts) base regular first second factor factor_ne
    (fiber_of_equiv_scaled (timeouts := timeouts) base regular first second swap regularEq recordEq
      factor baseEq)
    payoff

/-- **Base agreement from a scaling hidden swap.** For an involutive hidden swap
that guards the histories of two sites and exchanges them, the swap keeps every
operational record, so if it also keeps regularity and multiplies the base
weight of the first site's histories by a common nonzero factor, the two sites'
base laws agree on every payoff of the record. -/
theorem BaseExpectationAgrees_of_swap_scaled {who : Player}
    [Finite (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History]
    (base : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → ℝ)
    (regular : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History → Prop)
    (first second : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationSite who)
    (swap : HiddenSwap setup.informationGraph) (allowed : Set setup.informationGraph.Inputs)
    (initialClosed : ∀ state ∈ (initialDistribution setup).support, state.config.inputs ∈ allowed →
      state.swap swap ∈ (initialDistribution setup).support)
    (bounded : ∀ handle raw, raw ∈ bounds.values → swap.raw handle raw ∈ bounds.values)
    (failures : ∀ event, swap.values.ExpiryFixed event)
    (allowedClosed : ∀ inputs ∈ allowed,
      (fun input => swap.values.value (.inl input) (inputs input)) ∈ allowed)
    (guardedFirst : ∀ history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace =
        first.1 → SwapGuardState setup timeouts swap allowed history.state)
    (guardedSecond : ∀ history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History,
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace =
        second.1 → SwapGuardState setup timeouts swap allowed history.state)
    (toSecond : ∀ (history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
      (member : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace = first.1),
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        ((onePacketSwapSymmetry (timeouts := timeouts) bounds
          (initialDistribution setup) horizon scheduler
          swap initialClosed
          bounded failures).mapHistory history (guardedFirst history member)).trace = second.1)
    (toFirst : ∀ (history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
      (member : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace = second.1),
      (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        ((onePacketSwapSymmetry (timeouts := timeouts) bounds
          (initialDistribution setup) horizon scheduler
          swap initialClosed
          bounded failures).mapHistory history (guardedSecond history member)).trace = first.1)
    (regularEq : ∀ (history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
      (member : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace = first.1),
      regular ((onePacketSwapSymmetry (timeouts := timeouts) bounds
        (initialDistribution setup) horizon
        scheduler swap
        initialClosed bounded failures).mapHistory history (guardedFirst history member)) ↔
        regular history)
    (factor : ℝ) (factor_ne : factor ≠ 0)
    (baseEq : ∀ (history : (onePacketProtocol setup timeouts leaks bounds horizon
      scheduler).History)
      (member : (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf who
        history.trace = first.1),
      base ((onePacketSwapSymmetry (timeouts := timeouts) bounds (initialDistribution setup) horizon
        scheduler swap
        initialClosed bounded failures).mapHistory history (guardedFirst history member)) =
        factor * base history)
    (payoff : List (Option (OperationalState setup timeouts leaks)) → ℝ) :
    BaseExpectationAgrees (timeouts := timeouts) base regular first second payoff :=
  BaseExpectationAgrees_of_equiv_scaled (timeouts := timeouts) base regular first second
    (StateSymmetry.exchange (onePacketSwapSymmetry_involutive (timeouts := timeouts) bounds
      (initialDistribution setup) horizon
      scheduler swap initialClosed bounded failures allowedClosed) _ _ guardedFirst guardedSecond
      toSecond toFirst)
    (fun history => regularEq history.1 history.2)
    (fun history => operationalRecord_mapTrace (timeouts := timeouts) swap initialClosed bounded
      failures
      history.1.trace
      (guardedFirst history.1 history.2))
    factor factor_ne (fun history => baseEq history.1 history.2) payoff

end Vegas
