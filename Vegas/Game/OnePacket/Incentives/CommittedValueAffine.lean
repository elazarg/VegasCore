module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.CommittedContinuationValue
public import Vegas.Game.OnePacket.Incentives.CommitDecisionFailure
public import Vegas.Game.OnePacket.Incentives.CompletionPotential
public import Vegas.Game.OnePacket.Incentives.CertificateLumping
public import GameTheoryExtensions.Math.Probability.AffineDecorrelation

@[expose] public section

/-! # Commitment values under the supplied native posterior -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "N" => onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
  scheduler
local notation "NP" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler
local notation "Menu" => bounds.onePacketMenu timeouts leaks
local notation "Clear" => ReactiveApplication.stateInvariant
  (app := application setup timeouts leaks)
    (fun native : EventGraphRuntime.State setup.informationGraph =>
      EventGraph.Config.defaulted (EventGraphRuntime.State.config native) = ∅)

open Classical in
/-- The original common posterior factors an arbitrary intended commitment
and its source continuation value under counted clear service. -/
theorem assembled_committed_value_sub_le
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((N).InfoState who)]
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (positive : ∀ n, 0 < scale n) (le_one : ∀ n, scale n ≤ 1)
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler bounds.candidateCount p))
    (targetSequence : ℕ → (N).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      positive le_one weights targetSequence) (n : ℕ)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      OpportunityAt timeouts leaks control.execution delay)
    (inclusion : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      ProtectedInclusionAt timeouts leaks control.execution bound)
    (timely : (AsyncTimely timeouts) delay bound)
    (completes : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some
        control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    {who : Player} (site : (N).InformationSite who)
    (late : LateDelivery setup timeouts leaks who site.1)
    (debtFree : SiteDebtFree setup timeouts leaks bounds horizon scheduler site)
    {key : LateKey setup timeouts leaks} (siteKey : lateKey setup timeouts leaks who site.1 = some
      key)
    {event : setup.informationGraph.EventId} (pending : pendingEvent setup timeouts leaks who
      site.1 = some
      event)
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
    {unforced gamma : ℝ}
    (unforcedMass : expect ((targetSequence n).belief who site) (fun history =>
        if ForcedState setup timeouts leaks who history.1.state then (0 : ℝ) else 1) ≤ unforced)
    (decorrelated : BeliefDecorrelated ((targetSequence n).belief who site)
      (fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace)
      (fun history => nativeDecodedState setup timeouts leaks history.1.state) gamma)
    (choice : (N).Choice who site.1) (response : (application setup timeouts leaks).Action)
    (selected : choice.1 = some response) {material : (application setup timeouts leaks).Submission}
    (sends : response.transmission = some material) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial))
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    {storedValue : L.Val payload}
    (after : material.call.candidateAfter who view.application.candidates (.prepared serial) =
      .openable ⟨payload, storedValue⟩)
    (offered : sourceOfValue setup event outputEq storedValue ∈
      setup.intendedMenu who (projectView setup timeouts leaks who site.1))
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) {payoffBound : ℝ} (boundNonneg : 0 ≤ payoffBound)
    (readoutBounded : ∀ readout,
      |exclusionReadoutUtility setup parameter utility excludedPayoff readout who| ≤ payoffBound)
    (excludedBounded : |excludedPayoff who| ≤ payoffBound) :
    let target := targetSequence n
    let common := target.strategy
    let certificate := ((Menu).bounded (initialDistribution setup) horizon
      scheduler).wellFoundedHistories
    let law := PMF.pure choice
    let installed := Profile.update (sig := (N).behavioralSignature) common who
      ((common who).withLaw site.1 law)
    let stopped := fun final : (NP).History => ¬ Clear final.state ∨
      DecodedState setup timeouts leaks (failureProfile setup.program)
        (ProtocolState.OwesFailure who setup.program) final.state
    let payoff := fun final : (NP).History => if stopped final then excludedPayoff who else
      exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who
    let error := (2 * payoffBound * (1 - slotRetention (scale n))) *
      (2 * horizon + 1)
    |expect (target.belief who site) (fun history =>
        expect ((N).runBehavioralUntil certificate installed stopped history.1) payoff) -
      (excludedPayoff who +
        (1 - localFailure (2 * horizon + 1) target site
          {final | DecisionFailed (timeouts := timeouts) key final.state} law) *
          (siteCommitValue setup timeouts leaks bounds horizon scheduler parameter utility
            excludedPayoff target (setup.intendedOpeningProfile (sequence n).strategy) site
              (sourceOfValue setup event outputEq storedValue) - excludedPayoff who))| ≤
      error + 2 * payoffBound * unforced +
      4 * payoffBound * ((2 * horizon + 1 : ℕ) * (scale n ^ 3 + scale n ^ 3) + unforced) +
      4 * payoffBound * gamma := by
  intro target common certificate law installed stopped payoff error
  let belief := target.belief who site
  let failure := fun history : (N).InformationHistory who site.1 =>
    expect (localHistoryRun (2 * horizon + 1) target site law history)
      (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0)
  let value := fun history : (N).InformationHistory who site.1 =>
    decodedCommitValue setup timeouts leaks bounds horizon scheduler parameter utility
      excludedPayoff (setup.intendedOpeningProfile (sequence n).strategy) who (siteRank (timeouts
        := timeouts) site.1)
        (sourceOfValue setup event outputEq storedValue) history.1
  let valueOf : setup.ProtocolState → ℝ := fun found => match found with
    | none => excludedPayoff who
    | some point => if IntendedReached setup point then
        expect (ProtocolState.step setup.program point
            (fun _ => sourceOfValue setup event outputEq storedValue))
          (sourcePointValue setup parameter utility excludedPayoff
            (setup.intendedOpeningProfile (sequence n).strategy) who) else excludedPayoff who
  let result := fun history : (N).InformationHistory who site.1 =>
    expect ((N).runBehavioralUntil certificate installed stopped history.1) payoff
  let lumping := certificateLumping setup timeouts leaks bounds horizon scheduler sequence scale
    positive le_one covers (by have := capacity who; omega) (le_refl _) weights
    targetSequence assembled n who
  let lumped := fun record : List (Option (OperationalState setup timeouts leaks)) =>
    expect ((fun law => law.bind (lumping.kernel key (none : LateOption
      bounds.candidateCount)))^[
        2 * horizon + 1]
      (PMF.pure (Sum.inr (committedImage (timeouts := timeouts) event who (who, .prepared serial)
        (record.headD (operationalState setup timeouts leaks none)))))) (lumping.failure key)
  let pathError : ℝ := (2 * horizon + 1 : ℕ) * (scale n ^ 3 + scale n ^ 3)
  have pathNonneg : 0 ≤ pathError := by
    have := (positive n).le
    dsimp only [pathError]
    positivity
  have errorNonneg : 0 ≤ error := by
    have retained := slotRetention_le_one (positive n).le (le_one n)
    have := (positive n).le
    dsimp only [error]
    positivity
  have failureUnit : ∀ history, 0 ≤ failure history ∧ failure history ≤ 1 := by
    intro history
    exact expect_mem_unit _ _ fun _ => by split <;> norm_num
  have lumpedUnit : ∀ record, 0 ≤ lumped record ∧ lumped record ≤ 1 := by
    intro record
    exact expect_mem_unit _ _ (lumping.failure_unit key)
  have valueBounded : ∀ found, |valueOf found| ≤ payoffBound := by
    intro found
    cases found with
    | none => exact excludedBounded
    | some point =>
        simp only [valueOf]
        split
        · exact expect_abs_le_of_bounded boundNonneg
            (fun _ => expect_abs_le_of_bounded boundNonneg readoutBounded)
        · exact excludedBounded
  have valueEq : ∀ history : (N).InformationHistory who site.1,
      value history = valueOf (nativeDecodedState setup timeouts leaks history.1.state) := by
    intro history
    obtain ⟨remaining, execution, current, _, _, ordered⟩ :=
      ordered_of_site setup timeouts leaks bounds horizon scheduler atSite history
    unfold value decodedCommitValue
    rw [current]
    change _ = valueOf (decodedPoint setup execution.application.config)
    rw [decodedPoint_eq_of_isPrefix ordered]
    rfl
  have failureNear : expect belief (fun history => |failure history - lumped
      (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)|) ≤
      pathError + unforced := by
    have pointwise : ∀ history ∈ belief.support,
        |failure history - lumped (operationalRecord setup timeouts leaks bounds horizon
          scheduler
          history.1.trace)| ≤ pathError +
          if ForcedState setup timeouts leaks who history.1.state then (0 : ℝ) else 1 := by
      intro history supported
      by_cases forced : ForcedState setup timeouts leaks who history.1.state
      · simp only [forced, ↓reduceIte, add_zero]
        have near := certificate_lateCommit_historyDecisionFailure setup timeouts leaks bounds
          horizon
          scheduler sequence scale positive le_one weights targetSequence assembled n covers (by
              have := capacity who
              omega) (le_refl _) site late debtFree siteKey pending node atSite choice response
          selected sends packet after history forced
        have lumpedEq : lumped (operationalRecord setup timeouts leaks bounds horizon
          scheduler
            history.1.trace) =
            certificateCommitFailure setup timeouts leaks bounds horizon scheduler sequence
              scale
              positive le_one covers (by have := capacity who; omega) (le_refl _)
              weights targetSequence assembled n who key event serial history.1.state := by
          obtain ⟨rest, recordEq⟩ := operationalRecord_head (timeouts := timeouts) history.1.trace
          simp only [lumped, recordEq, List.headD_cons]
          rfl
        rw [lumpedEq]
        exact near
      · simp only [forced, ↓reduceIte]
        have := failureUnit history
        have := lumpedUnit (operationalRecord setup timeouts leaks bounds horizon scheduler
          history.1.trace)
        rw [abs_le]
        constructor <;> linarith
    have averaged := expect_mono pointwise (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)
    rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _),
      expect_constant] at averaged
    exact averaged.trans (by dsimp only [belief]; linarith [unforcedMass])
  have payoffNear : expect belief (fun history =>
      |result history - (excludedPayoff who +
        (1 - failure history) * (value history - excludedPayoff who))|) ≤
      error + 2 * payoffBound * unforced := by
    have payoffBounded : ∀ final, |payoff final| ≤ payoffBound := by
      intro final
      dsimp only [payoff]
      split
      · exact excludedBounded
      · cases state : final.state with
        | none => simpa only [state, exclusionBase, abs_zero] using boundNonneg
        | some control =>
            by_cases defaulted : who ∈ control.execution.application.config.defaulted
            · simpa only [state, exclusionBase, defaulted, ite_true] using excludedBounded
            · simpa only [state, exclusionBase, defaulted, ite_false] using
                readoutBounded (sourceReadout setup timeouts leaks (some control))
    have pointwise : ∀ history ∈ belief.support,
        |result history - (excludedPayoff who +
          (1 - failure history) * (value history - excludedPayoff who))| ≤
        error + 2 * payoffBound *
          if ForcedState setup timeouts leaks who history.1.state then (0 : ℝ) else 1 := by
      intro history _supported
      by_cases forced : ForcedState setup timeouts leaks who history.1.state
      · simp only [forced, ↓reduceIte, mul_zero, add_zero]
        obtain ⟨remaining, execution, current, recallEq, observeEq, ordered⟩ :=
          ordered_of_site setup timeouts leaks bounds horizon scheduler atSite history
        have actualAt : site.1 = some (execution.logs who,
            execution.observe (application setup timeouts leaks) who) := by
          simpa only [recallEq, observeEq] using atSite
        obtain ⟨point, decoded, intendedPoint, reachedPoint⟩ :=
          intendedReached_of_forced_debtFree (timeouts := timeouts) wellFormed site debtFree history
            current ordered forced
        have member : response ∈ bounds.onePacketActions timeouts leaks who
            (execution.logs who) (execution.observe (application setup timeouts leaks) who) := by
          obtain ⟨other, chosen, member⟩ := choice_response setup timeouts leaks bounds horizon
            scheduler site actualAt choice
          cases Option.some.inj (selected.symm.trans chosen)
          exact member
        have pendingAt := pending
        rw [actualAt] at pendingAt
        have rawTrace := ((Menu).toRawTrace (initialDistribution setup) horizon scheduler
          (current ▸ history.1.trace))
        have decided := decidedEvent_eq_of_pending setup timeouts leaks horizon scheduler
          pendingAt
          rawTrace rfl (by simpa only [recallEq, observeEq, atSite] using siteKey)
        have near := assembled_commitment_value_affine setup timeouts leaks
          bounds horizon scheduler
          wellFormed covers capacity sequence scale positive le_one weights targetSequence assembled
          n opportunity inclusion
          timely completes site choice response selected history current actualAt member material
          sends event packet pending key decided outputEq codeEq
          (by simpa only [observeEq] using after) ordered decoded intendedPoint offered parameter
          utility excludedPayoff boundNonneg readoutBounded excludedBounded
        have valueHere : value history = expect (ProtocolState.step setup.program point
            (fun _ => sourceOfValue setup event outputEq storedValue))
            (sourcePointValue setup parameter utility excludedPayoff
              (setup.intendedOpeningProfile (sequence n).strategy) who) := by
          dsimp only [value, decodedCommitValue]
          rw [current]
          simp only [decoded, reachedPoint, ↓reduceIte]
        rw [← valueHere] at near
        exact near
      · simp only [forced, ↓reduceIte, mul_one]
        have resultBound := expect_abs_le_of_bounded boundNonneg payoffBounded
          (μ := ((N).runBehavioralUntil certificate installed stopped history.1))
        have sourceBound : |value history| ≤ payoffBound := by rw [valueEq]; exact valueBounded _
        have failedUnit := failureUnit history
        have mixtureBound : |excludedPayoff who +
            (1 - failure history) * (value history - excludedPayoff who)| ≤ payoffBound := by
          rw [abs_le] at excludedBounded sourceBound ⊢
          constructor <;> nlinarith
        exact (abs_sub _ _).trans (by linarith)
    have averaged := expect_mono pointwise (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)
    rw [expect_add (payoffIntegrable_constant _ _) (payoffIntegrable_of_finite _ _),
      expect_constant, expect_const_mul] at averaged
    have nonneg : 0 ≤ 2 * payoffBound := by linarith
    have scaled := mul_nonneg nonneg (sub_nonneg.mpr unforcedMass)
    dsimp only [belief] at averaged
    nlinarith
  have affine := abs_expect_affine_sub_le_of_decorrelated belief
    (fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
      history.1.trace)
    (fun history => nativeDecodedState setup timeouts leaks history.1.state) decorrelated failure
      result
      value
    lumped valueOf (excludedPayoff who)
    (fun history => by have := failureUnit history; rw [abs_le]; constructor <;> linarith)
    (fun record => by have := lumpedUnit record; rw [abs_le]; constructor <;> linarith)
    valueBounded valueEq excludedBounded (payoffIntegrable_of_finite _ _) failureNear payoffNear
  have failureEq : localFailure (2 * horizon + 1) target site
      {final | DecisionFailed (timeouts := timeouts) key final.state} law = expect belief failure :=
        by
    unfold localFailure
    rw [expect_localRun]
    rfl
  rw [failureEq]
  exact affine


end Vegas
