module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.UnintendedCommitment
public import Vegas.Game.OnePacket.Incentives.SilentShape
public import Vegas.Game.OnePacket.Incentives.PhasePotential
public import Vegas.Game.OnePacket.Incentives.ValueTransport
public import Vegas.Game.OnePacket.Incentives.CommitmentCompletion

@[expose] public section

/-! # Local native binding completion and source potentials -/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (MessageBounds.onePacketMenu timeouts leaks bounds) (initialDistribution setup) horizon scheduler

open Classical in
/-- At completed events, nonfailure mass splits into genuine source completion
and unfailed outcomes without a completion point. No readiness or prefix guard
is needed for this probability identity. -/
theorem completion_probability_split_of_completed [Finite (E).History]
    (law : PMF (E).History) (rank : Nat)
    (key : LateKey setup timeouts leaks) (event : setup.informationGraph.EventId)
    (decided : decidedEvent (timeouts := timeouts) key = some event)
    (fresh : (application setup timeouts leaks).Control → Prop)
    (freshSafe : ∀ next, fresh next →
      ¬ StoreEventFailed next.execution.application.config.store event)
    (completed : ∀ final ∈ law.support,
      ∃ control : (application setup timeouts leaks).Control, final.state = some control ∧
        event ∈ control.execution.application.config.cut.completed) :
    1 - expect law (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 :
      ℝ) else 0) =
      expect law (completionIndicator setup timeouts leaks bounds horizon scheduler rank fresh) +
      expect law (lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh event) := by
  have pointwise : ∀ final ∈ law.support,
      1 - (if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0) =
        completionIndicator setup timeouts leaks bounds horizon scheduler rank fresh final +
          lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh event final := by
    intro final supported
    obtain ⟨anchor, state, eventCompleted⟩ := completed final supported
    have failure : DecisionFailed (timeouts := timeouts) key final.state ↔
        StoreEventFailed anchor.execution.application.config.store event := by
      simp only [DecisionFailed, state, decided, eventCompleted, true_and]
    have bad : lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh event final =
        if ¬ StoreEventFailed anchor.execution.application.config.store event ∧
          completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none
        then 1 else 0 := by
      have predicate : ((∃ control, final.state = some control ∧
          event ∈ control.execution.application.config.cut.completed ∧
          ¬ StoreEventFailed control.execution.application.config.store event) ∧
          completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none) ↔
          (¬ StoreEventFailed anchor.execution.application.config.store event ∧
          completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none) :=
            by
        constructor
        · rintro ⟨⟨control, controlState, _done, notFailed⟩, noPoint⟩
          rw [state] at controlState
          cases Option.some.inj controlState
          exact ⟨notFailed, noPoint⟩
        · rintro ⟨notFailed, noPoint⟩
          exact ⟨⟨_, state, eventCompleted, notFailed⟩, noPoint⟩
      simp only [lateBadStop, predicate]
    by_cases failed : StoreEventFailed anchor.execution.application.config.store event
    · have absent := completionPoint_eq_none_of_not_fresh (timeouts := timeouts) (rank := rank)
        (fresh := fresh) state
        (fun present => freshSafe _ present failed)
      simp only [failure.mpr failed, ↓reduceIte, completionIndicator, absent, Option.elim_none,
        bad, failed, not_true_eq_false, false_and]
      norm_num
    · rw [ite_eq_right (mt failure.mp failed), bad]
      cases pointEq : completionPoint setup timeouts leaks bounds horizon scheduler rank fresh
        final with
      | none => simp only [completionIndicator, pointEq, Option.elim_none, failed,
          not_false_eq_true, and_self, ↓reduceIte]; norm_num
      | some point => simp only [completionIndicator, pointEq, Option.elim_some, reduceCtorEq,
          and_false, ↓reduceIte]; norm_num
  have averaged := expect_congr_on_support pointwise
  rw [expect_sub (payoffIntegrable_constant law 1) (payoffIntegrable_of_finite _ _),
    expect_constant, expect_add (payoffIntegrable_of_finite _ _)
      (payoffIntegrable_of_finite _ _)] at averaged
  exact averaged

end Vegas

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (MessageBounds.onePacketMenu timeouts leaks bounds) (initialDistribution setup) horizon scheduler

open Classical in
/-- A near source-step completion kernel gives an affine continuation value.
Only actual completed support and its bad mass enter the error estimate. -/
theorem completionValue_expect_affine_bound_of_completed [Finite (E).History]
    (law : PMF (E).History) (rank : Nat)
    (key : LateKey setup timeouts leaks) (event : setup.informationGraph.EventId)
    (decided : decidedEvent (timeouts := timeouts) key = some event)
    (fresh : (application setup timeouts leaks).Control → Prop)
    (freshSafe : ∀ next, fresh next →
      ¬ StoreEventFailed next.execution.application.config.store event)
    (completed : ∀ final ∈ law.support,
      ∃ control : (application setup timeouts leaks).Control, final.state = some control ∧
        event ∈ control.execution.application.config.cut.completed)
    (profile : BehavioralProfile setup.program) (point : ProtocolState setup.program)
    (kernelError badMass : ℝ)
    (kernel : ∀ (value : ProtocolState setup.program → ℝ) (bound : ℝ),
      (∀ target, |value target| ≤ bound) →
        |expect law (fun final =>
            (completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final).elim 0
              value) -
          expect law (completionIndicator setup timeouts leaks bounds horizon scheduler rank
            fresh) *
            expect (ProtocolState.behavioralStateStep setup.program profile point) value| ≤
          kernelError * bound)
    (badBound : expect law (lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh
      event) ≤
      badMass)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) (who : Player) {bound : ℝ}
    (readoutBounded : ∀ readout,
      |exclusionReadoutUtility setup parameter utility excludedPayoff readout who| ≤ bound)
    (excludedBounded : |excludedPayoff who| ≤ bound) :
    |expect law (completionValue setup timeouts leaks bounds horizon scheduler parameter utility
        excludedPayoff profile rank fresh who (fun _ => excludedPayoff who)) -
      ((1 - expect law (fun final => if DecisionFailed (timeouts := timeouts) key final.state then
        (1 : ℝ) else 0)) *
          sourcePointValue setup parameter utility excludedPayoff profile who point +
        expect law (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 :
          ℝ) else 0) *
          excludedPayoff who)| ≤ (kernelError + badMass) * (2 * bound) := by
  let value := sourcePointValue setup parameter utility excludedPayoff profile who
  let center := excludedPayoff who
  let centered := fun target => value target - center
  let indicator := completionIndicator setup timeouts leaks bounds horizon scheduler rank fresh
  let bad := lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh event
  let failure := fun final : (E).History =>
    if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0
  have boundNonneg : 0 ≤ bound := (abs_nonneg _).trans excludedBounded
  have valueBounded : ∀ target, |value target| ≤ bound := fun target =>
    expect_abs_le_of_bounded boundNonneg readoutBounded
  have centeredBounded : ∀ target, |centered target| ≤ 2 * bound := fun target => by
    calc |value target - center| ≤ |value target| + |center| := abs_sub _ _
      _ ≤ 2 * bound := by linarith [valueBounded target, excludedBounded]
  have near := kernel centered (2 * bound) centeredBounded
  have centeredMean : expect (ProtocolState.behavioralStateStep setup.program profile point)
      centered = value point - center := by
    rw [show centered = fun target => value target - center from rfl,
      expect_sub (payoffIntegrable_of_bounded _ _ valueBounded) (payoffIntegrable_constant _
        center), expect_constant,
      expect_sourcePointValue_behavioralStateStep setup parameter utility excludedPayoff profile
        who readoutBounded point]
  rw [centeredMean] at near
  have split := completion_probability_split_of_completed setup timeouts leaks bounds horizon
    scheduler
    law rank key event decided fresh freshSafe (fun final supported => by
      obtain ⟨control, state, done⟩ := completed final supported
      exact ⟨control, state, done⟩)
  have rewriteValue : expect law (completionValue setup timeouts leaks bounds horizon scheduler
    parameter
      utility excludedPayoff profile rank fresh who (fun _ => center)) =
      center + expect law (fun stop =>
        (completionPoint setup timeouts leaks bounds horizon scheduler rank fresh stop).elim
          0 centered) := by
    calc
      _ = expect law (fun stop => center +
        (completionPoint setup timeouts leaks bounds horizon scheduler rank fresh stop).elim
          0 centered) := by
          apply expect_congr_on_support
          intro stop _supported
          rw [completionValue_eq_elim setup timeouts leaks bounds horizon scheduler parameter
            utility
            excludedPayoff profile rank fresh who (fun _ => center) stop]
          cases completionPoint setup timeouts leaks bounds horizon scheduler rank fresh stop <;>
            simp only [Option.elim_none, Option.elim_some, centered] <;> ring
      _ = _ := by
        rw [expect_add (payoffIntegrable_constant _ center) (payoffIntegrable_of_finite _ _),
          expect_constant]
  have centeredNear : |expect law (completionValue setup timeouts leaks bounds horizon scheduler
    parameter
      utility excludedPayoff profile rank fresh who (fun _ => center)) -
        (center + expect law indicator * (value point - center))| ≤ kernelError * (2 * bound) := by
    rw [rewriteValue]
    simpa only [add_sub_add_left_eq_sub] using near
  have badNonneg : 0 ≤ expect law bad := expect_nonneg _ _ fun stop _ => by
    simp only [bad, lateBadStop]
    split <;> norm_num
  have badMassNonneg : 0 ≤ badMass := badNonneg.trans badBound
  have badGap : |expect law bad * (value point - center)| ≤ badMass * (2 * bound) := by
    rw [abs_mul, abs_of_nonneg badNonneg]
    exact mul_le_mul badBound (centeredBounded point) (abs_nonneg _) badMassNonneg
  have target : (1 - expect law failure) * value point + expect law failure * center =
      center + expect law indicator * (value point - center) +
        expect law bad * (value point - center) := by
    have mass : 1 - expect law failure = expect law indicator + expect law bad := split
    calc (1 - expect law failure) * value point + expect law failure * center =
        (1 - expect law failure) * (value point - center) + center := by ring
      _ = (expect law indicator + expect law bad) * (value point - center) + center := by rw [mass]
      _ = _ := by ring
  change |expect law _ - ((1 - expect law failure) * value point +
    expect law failure * center)| ≤ _
  rw [target]
  calc _ ≤ |expect law (completionValue setup timeouts leaks bounds horizon scheduler parameter
    utility
          excludedPayoff profile rank fresh who (fun _ => center)) -
          (center + expect law indicator * (value point - center))| +
        |expect law bad * (value point - center)| := by
          convert abs_sub (expect law (completionValue setup timeouts leaks bounds horizon scheduler
            parameter utility excludedPayoff profile rank fresh who (fun _ => center)) -
              (center + expect law indicator * (value point - center)))
            (expect law bad * (value point - center)) using 1
          · congr 1
            ring
    _ ≤ _ := (add_le_add centeredNear badGap).trans (le_of_eq (by ring))

end Vegas

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- A genuine counted terminal at an intended unchanged source prefix has
completed every source event. -/
theorem terminal_completed_of_decodedIntended
    (terminalCompletes : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    {rank : Nat} {sent : setup.informationGraph.Config} (ordered : sent.cut.IsPrefix rank)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup rank sent = some point)
    (intended : ProtocolState.Intended setup.program point)
    (event : setup.informationGraph.EventId) (final : (application setup timeouts leaks).Control)
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some final))
    (ended : (application setup timeouts leaks).terminal (some final))
    (same : final.execution.application.config = sent) :
    event ∈ final.execution.application.config.cut.completed := by
  have finalDecoded : decodedPoint setup final.execution.application.config = some point := by
    rw [decodedPoint_eq_of_isPrefix (show
      final.execution.application.config.cut.IsPrefix rank by rw [same]; exact ordered), same]
    exact decoded
  have clear := defaulted_eq_empty_of_decodedIntended finalDecoded intended
  rw [terminalCompletes final trace clear ended]
  exact Finset.mem_univ _

section

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

theorem pendingBinding_sourceKernel
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler).InfoState who)] (sequence : ℕ →
  setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence) (n : ℕ)
    (covers : bounds.CoversOutputValues) (capacity : 1 ≤ bounds.candidateCount)
    (slotsLe : slots ≤ bounds.candidateCount) {who : Player}
    (site : (onePacketN).InformationSite who)
    (pendingSite : LateDelivery setup timeouts leaks who site.1 ∨ FirstActivation setup timeouts
      leaks who site.1)
    (debtFree : SiteDebtFree setup timeouts leaks bounds horizon scheduler site)
    {key : LateKey setup timeouts leaks} (siteKey : lateKey setup timeouts leaks who site.1 = some
      key)
    {event : setup.informationGraph.EventId} (pending : pendingEvent setup timeouts leaks who
      site.1 = some
      event)
    (law : PMF ((onePacketN).Choice who site.1))
    (history : (onePacketN).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (forced : ForcedState setup timeouts leaks who history.1.state)
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    (ordered : execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1))
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
      execution.application.config =
      some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (terminalCompleted : ∀ (final : (application setup timeouts leaks).Control),
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some final) →
      (application setup timeouts leaks).terminal (some final) →
      final.execution.application.config = execution.application.config →
      event ∈ final.execution.application.config.cut.completed)
    (lawShape : (∃ option : LateOption slots, law = onePacketLate setup timeouts leaks bounds
      horizon
        scheduler sequence scale scale_pos scale_le_one n ((onePacketN).agentAt site) option) ∨
      law = PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
        scheduler who
        site.1)) :
    let installed := Profile.update (sig := (onePacketN).behavioralSignature)
      (targetSequence n).strategy who (((targetSequence n).strategy who).withLaw site.1 law)
    let phase := (onePacketN).runBehavioralUntil
      ((bounds.onePacketMenu timeouts leaks).bounded (initialDistribution setup) horizon
        scheduler).wellFoundedHistories installed
      (LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts := timeouts)
        site.1)) history.1
    CompletionPointApproximation setup timeouts leaks bounds horizon scheduler installed (siteRank
      (timeouts
      := timeouts) site.1)
      (siteFresh (timeouts := timeouts) who site.1) history.1
      (expect phase (completionIndicator setup timeouts leaks bounds horizon scheduler (siteRank
        (timeouts := timeouts) site.1)
        (siteFresh (timeouts := timeouts) who site.1)))
      (ProtocolState.behavioralStateStep setup.program
        (setup.intendedOpeningProfile (sequence n).strategy) point)
      (2 * (scale n ^ 3 + (2 * horizon + 1 : ℕ) * (scale n ^ 3 + scale n ^ 3)) *
        (2 * horizon + 1)) ∧
    expect phase (lateBadStop setup timeouts leaks bounds horizon scheduler (siteRank (timeouts :=
      timeouts) site.1)
      (siteFresh (timeouts := timeouts) who site.1) event) ≤ scale n ^ 3 * (2 * horizon + 1) := by
  intro installed phase
  have shape := certificate_firstActivation_lateOwnerShapeFrom setup timeouts leaks bounds horizon
    scheduler
    sequence scale scale_pos scale_le_one weights targetSequence assembled n site pending law
      lawShape
    history current atSite forced
  have freshIff : ∀ control, siteFresh (timeouts := timeouts) who site.1 control ↔
      ¬ StoreEventFailed control.execution.application.config.store event := by
    intro control
    simp only [siteFresh, pending]
  have pendingHere := pending
  rw [atSite] at pendingHere
  obtain ⟨turn, _, _, unrecorded⟩ := pendingEvent_spec (timeouts := timeouts) pendingHere
  have factor := certificate_lateSuccessFree setup timeouts leaks bounds horizon scheduler sequence
    scale
    scale_pos scale_le_one weights targetSequence assembled n covers capacity slotsLe site
    pendingSite debtFree siteKey pending law history current atSite forced node ordered decoded
    terminalCompleted intendedPoint
  constructor
  · exact lateBinding_CompletionPointApproximation (timeouts := timeouts) covers capacity
      (sequence n)
      (scale_pos n)
      (scale_le_one n) slotsLe installed history.1 current node turn unrecorded ordered decoded
      terminalCompleted intendedPoint (fun control failed fresh => (freshIff control).mp fresh
        failed)
      shape (by have := (scale_pos n).le; positivity) factor
  · exact lateBinding_badMass (timeouts := timeouts) covers capacity (sequence n) (scale_pos n)
      (scale_le_one n) slotsLe installed history.1 current node turn unrecorded ordered decoded
      terminalCompleted intendedPoint freshIff shape

open Classical in
/-- The binding source potential follows from completion of actual clear counted terminals. -/
theorem pendingBinding_sourceValue
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler).InfoState who)]
    (terminalCompletes : ∀ (final : (application setup timeouts leaks).Control),
      ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup) horizon
        scheduler).Trace (some final) →
      final.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some final) →
      final.execution.application.config.cut.Terminal)
    (sequence : ℕ →
  setup.intendedModel.BehavioralAssessment)
    (scale : ℕ → ℝ) (scale_pos : ∀ n, 0 < scale n) (scale_le_one : ∀ n, scale n ≤ 1)
    {slots : Nat}
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence) (n : ℕ)
    (covers : bounds.CoversOutputValues) (capacity : 1 ≤ bounds.candidateCount)
    (slotsLe : slots ≤ bounds.candidateCount) {who : Player}
    (site : (onePacketN).InformationSite who)
    (pendingSite : LateDelivery setup timeouts leaks who site.1 ∨ FirstActivation setup timeouts
      leaks who site.1)
    (debtFree : SiteDebtFree setup timeouts leaks bounds horizon scheduler site)
    {key : LateKey setup timeouts leaks} (siteKey : lateKey setup timeouts leaks who site.1 = some
      key)
    {event : setup.informationGraph.EventId} (pending : pendingEvent setup timeouts leaks who
      site.1 = some
      event)
    (law : PMF ((onePacketN).Choice who site.1))
    (history : (onePacketN).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (forced : ForcedState setup timeouts leaks who history.1.state)
    {payload : L.Ty} {outputEq : setup.informationGraph.outputLayout event = .binding who payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload}
    (node : nodeView setup.informationGraph event = .bind who payload outputEq codeEq)
    (ordered : execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1))
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
      execution.application.config =
      some point)
    (intendedPoint : ProtocolState.Intended setup.program point)
    (lawShape : (∃ option : LateOption slots, law = onePacketLate setup timeouts leaks bounds
      horizon
        scheduler sequence scale scale_pos scale_le_one n ((onePacketN).agentAt site) option) ∨
      law = PMF.pure (silenceChoice setup timeouts leaks bounds (initialDistribution setup) horizon
        scheduler who
        site.1))
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) {bound : ℝ}
    (readoutBounded : ∀ readout,
      |exclusionReadoutUtility setup parameter utility excludedPayoff readout who| ≤ bound)
    (excludedBounded : |excludedPayoff who| ≤ bound) :
    let profile := setup.intendedOpeningProfile (sequence n).strategy
    let installed := Profile.update (sig := (onePacketN).behavioralSignature)
      (targetSequence n).strategy who (((targetSequence n).strategy who).withLaw site.1 law)
    let phase := (onePacketN).runBehavioralUntil
      ((bounds.onePacketMenu timeouts leaks).bounded (initialDistribution setup) horizon
        scheduler).wellFoundedHistories installed
      (LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts := timeouts)
        site.1)) history.1
    |expect phase (completionValue setup timeouts leaks bounds horizon scheduler parameter utility
        excludedPayoff profile (siteRank (timeouts := timeouts) site.1) (siteFresh (timeouts :=
          timeouts) who site.1) who
        (fun _ => excludedPayoff who)) -
      ((1 - expect phase (fun final => if DecisionFailed (timeouts := timeouts) key final.state then
        (1 : ℝ) else 0)) *
          sourcePointValue setup parameter utility excludedPayoff profile who point +
        expect phase (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1
          : ℝ) else 0) *
          excludedPayoff who)| ≤
      (2 * (scale n ^ 3 + (2 * horizon + 1 : ℕ) * (scale n ^ 3 + scale n ^ 3)) *
        (2 * horizon + 1) + scale n ^ 3 * (2 * horizon + 1)) * (2 * bound) := by
  intro profile installed phase
  let menu := bounds.onePacketMenu timeouts leaks
  let certificate := (menu.bounded (initialDistribution setup) horizon
    scheduler).wellFoundedHistories
  obtain ⟨kernel, badBound⟩ := pendingBinding_sourceKernel (timeouts := timeouts)
    sequence scale scale_pos scale_le_one weights targetSequence assembled n covers capacity slotsLe
    site pendingSite debtFree siteKey pending law history current atSite forced node ordered decoded
    intendedPoint
    (fun final trace ended same => by
      have finalDecoded : decodedPoint setup final.execution.application.config = some point := by
        rw [decodedPoint_eq_of_isPrefix (show
          final.execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts)
            site.1) by
            rw [same]; exact ordered), same]
        exact decoded
      have clear := defaulted_eq_empty_of_decodedIntended finalDecoded intendedPoint
      rw [terminalCompletes final trace clear ended]
      exact Finset.mem_univ _) lawShape
  have rawTrace := menu.toRawTrace (initialDistribution setup) horizon scheduler
    (current ▸ history.1.trace)
  have pendingHere := pending
  rw [atSite] at pendingHere
  obtain ⟨turn, readyView, _, unrecorded⟩ := pendingEvent_spec (timeouts := timeouts) pendingHere
  have ready := (execution.application.publicView_eventReady event).mp readyView
  obtain ⟨_, _, _, decided⟩ := lateKey_decides_binding setup timeouts leaks horizon scheduler
    rawTrace rfl (by simpa only [atSite] using siteKey) turn unrecorded node
  have freshIff : ∀ control, siteFresh (timeouts := timeouts) who site.1 control ↔
      ¬ StoreEventFailed control.execution.application.config.store event := by
    intro control
    simp only [siteFresh, pending]
  apply completionValue_expect_affine_bound_of_completed setup timeouts leaks bounds horizon
    scheduler phase
    (siteRank (timeouts := timeouts) site.1) key event decided (siteFresh (timeouts := timeouts) who
      site.1) (fun next => (freshIff next).mp)
    ?_ profile point _ _ kernel badBound parameter utility excludedPayoff who readoutBounded
    excludedBounded
  intro final supported
  obtain ⟨anchor, state, action, primary, primaryStep, drained⟩ :=
    lateStop_primary_drain certificate installed ordered ready
      (terminal_completed_of_decodedIntended terminalCompletes ordered decoded intendedPoint event)
      history.1 current rfl final supported
  have primaryDone : event ∈ primary.config.cut.completed := by
    rw [execution.application.config.step_cut event ready action _ primaryStep,
      EventOrder.Cut.mem_complete]
    exact Or.inl rfl
  refine ⟨anchor, state, ?_⟩
  rw [drained]
  exact EventGraph.Config.Step.path_completed_mono primary.drain_graph_steps primaryDone


theorem committed_sourceKernel
    (terminalCompletes : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler).InfoState who)] [Finite ((bounds.onePacketMenu timeouts
  leaks).protocol
      (initialDistribution setup) horizon scheduler).History]
    (assessment : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).BehavioralAssessment) {who : Player}
    (site : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).InformationSite who)
    {key : LateKey setup timeouts leaks}
    {event : setup.informationGraph.EventId} (_decided : decidedEvent (timeouts := timeouts) key =
      some
      event)
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice who site.1) (response : (application setup timeouts leaks).Action)
    (selected : choice.1 = some response)
    (history : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (execution.logs who) (execution.observe (application setup timeouts leaks) who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial))
    (turn : execution.application.publicView.ownTurn? who = some event)
    (ordered : execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1))
    {payload : L.Ty} (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload)
    {value : L.Val payload}
    (after : material.call.candidateAfter who
      (execution.observe (application setup timeouts leaks) who).application.candidates
      (.prepared serial) = .openable ⟨payload, value⟩)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
      execution.application.config =
      some point)
    (pointIntended : ProtocolState.Intended setup.program point)
    (targetIntended : ∀ target ∈ (ProtocolState.step setup.program point
      (fun _ => sourceOfValue setup event outputEq value)).support,
      ProtocolState.Intended setup.program target) :
    let installed := Profile.update (sig := (onePacketN).behavioralSignature)
      assessment.strategy who
      ((assessment.strategy who).withLaw site.1 (PMF.pure choice))
    let phase := (onePacketN).runBehavioralUntil
      ((bounds.onePacketMenu timeouts leaks).bounded (initialDistribution setup) horizon
        scheduler).wellFoundedHistories installed
      (LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts := timeouts)
        site.1)) history.1
    ∃ target, ProtocolState.step setup.program point
        (fun _ => sourceOfValue setup event outputEq value) = PMF.pure target ∧
      ProtocolState.Intended setup.program target ∧
      ∀ stop ∈ phase.support, ∃ final, stop.state = some final ∧
        (completionPoint setup timeouts leaks bounds horizon scheduler (siteRank (timeouts :=
          timeouts) site.1)
            (siteFresh (timeouts := timeouts) who site.1) stop = some target ∨
          (completionPoint setup timeouts leaks bounds horizon scheduler (siteRank (timeouts :=
            timeouts) site.1)
              (siteFresh (timeouts := timeouts) who site.1) stop = none ∧
            StoreEventFailed final.execution.application.config.store event)) := by
  intro installed phase
  classical
  let menu := bounds.onePacketMenu timeouts leaks
  let model := onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
    scheduler
  have horizonBound := menu.bounded (initialDistribution setup) horizon scheduler
  let certificate := horizonBound.wellFoundedHistories
  have freshIff : ∀ control, siteFresh (timeouts := timeouts) who site.1 control ↔
      ¬ StoreEventFailed control.execution.application.config.store event := by
    intro control
    simp only [siteFresh, pending]
  have ready : execution.application.config.cut.Ready event :=
    (execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ who event turn).1
  have traceHere : (menu.protocol (initialDistribution setup) horizon scheduler).Trace
      (some ⟨remaining, some who, execution⟩) := current ▸ history.1.trace
  -- The committed action and the point it reaches.
  let committed : setup.informationGraph.Action event :=
    cast (congrArg EventGraph.EventField.Action outputEq.symm)
      (some (PublicationResult.success value))
  have successful : (cast (congrArg EventGraph.EventField.Action outputEq) committed :
      Option (PublicationResult (L.Val payload))) = some (.success value) := by
    simp only [committed, cast_cast, cast_eq]
  have owned : setup.informationGraph.actor? event = some who := nodeView_bind_actor outputEq codeEq
  have pointDecoded : decodedPoint setup execution.application.config = some point :=
    (decodedPoint_eq_of_isPrefix ordered).trans decoded
  have clear := defaulted_eq_empty_of_decodedIntended pointDecoded pointIntended
  have acts : ∀ player, ProtocolView.actor player setup.program
      (ProtocolState.observe player setup.program point) = some who := fun player =>
    (decodedPoint_actor player ready pointDecoded).trans (by simp [owned, clear])
  obtain ⟨target, stepEq⟩ := ProtocolState.step_eq_pure_of_actor who who setup.program point
    (fun _ => decodeEventAction setup.program event committed) (acts who)
  have intended := targetIntended target (by
    change target ∈ (ProtocolState.step setup.program point
      (fun _ => decodeEventAction setup.program event committed)).support
    rw [stepEq]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl)
  obtain ⟨found, ⟨residualFound⟩⟩ := protocol_sourceResidual (timeouts := timeouts) (failureProfile
    setup.program)
    menu horizon scheduler traceHere _ rfl
  have foundEq : found = siteRank (timeouts := timeouts) site.1 :=
    EventOrder.Cut.IsPrefix.unique residualFound.checkpoint.ordered ordered
  have residual := foundEq ▸ residualFound
  -- The owner's first step performs the commitment.
  have notStopped : ¬ LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts
    := timeouts) site.1)
      history.1 := by
    rintro ⟨control, state, named, done, rankEq⟩
    rw [current] at state
    cases Option.some.inj state
    have eventRank := (ready_iff_rank setup execution.application.config _ ordered event).mp ready
    have sameEvent : named = event := Fin.ext (rankEq.trans eventRank.symm)
    subst named
    exact ready.1 done
  have running : ¬ (menu.protocol (initialDistribution setup) horizon scheduler).terminal
      history.1.state := by
    rw [current]
    rintro ⟨_, impossible⟩
    cases impossible
  have infoEq : model.infoOf who history.1.trace = site.1 := history.2
  have stepStates := menu.run_one_response (initialDistribution setup) horizon scheduler installed
    history.1 who remaining execution current
  have responseLaw : (installed who (some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))).map
        (fun choice => choice.1.getD ⟨none⟩) = PMF.pure response := by
    rw [← atSite]
    simp only [installed, Profile.update_same, BehavioralPolicy.withLaw_self, PMF.pure_map,
      selected, Option.getD_some]
  rw [decodeProfile_eq_map, responseLaw, PMF.pure_map] at stepStates
  have stops : ∀ stop ∈ (model.runBehavioralUntil certificate installed
      (LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts := timeouts)
        site.1)) history.1).support,
      ∃ final, stop.state = some final ∧
        (completionPoint setup timeouts leaks bounds horizon scheduler (siteRank (timeouts :=
          timeouts) site.1)
            (siteFresh (timeouts := timeouts) who site.1) stop = some target ∨
          (completionPoint setup timeouts leaks bounds horizon scheduler (siteRank (timeouts :=
            timeouts) site.1)
              (siteFresh (timeouts := timeouts) who site.1) stop = none ∧
            StoreEventFailed final.execution.application.config.store event)) := by
    intro stop stopMember
    rw [model.runBehavioralUntil_of_running certificate installed notStopped running,
      PMF.mem_support_bind_iff] at stopMember
    obtain ⟨next, nextMember, reached⟩ := stopMember
    have nextState : next.state = some ⟨remaining, none,
        execution.respond (application setup timeouts leaks) who response⟩ := by
      have inStates : next.state ∈ ((model.runBehavioralFrom installed 1 history.1).map
          History.state).support := (PMF.mem_support_map_iff _ _ _).mpr ⟨next, nextMember, rfl⟩
      rw [stepStates, PMF.mem_support_pure_iff] at inStates
      exact inStates
    have afterTrace : (menu.protocol (initialDistribution setup) horizon scheduler).Trace
        (some ⟨remaining, none, execution.respond (application setup timeouts leaks) who response⟩)
          :=
      nextState ▸ next.trace
    obtain ⟨acceptance, lookup⟩ := acceptanceInvariant_respond_commitment (timeouts := timeouts)
      traceHere event turn
      outputEq response member material sends packet after afterTrace
    obtain ⟨_, records, emitted, _, _, stable, _⟩ := acceptance
    have invariant : OpenableCommitmentInvariant setup timeouts leaks bounds horizon scheduler who
        (respondEntry timeouts leaks execution who response)
        (sentEnvelope timeouts leaks execution who material) event (who, .prepared serial)
          outputEq
        value execution.application.config ready committed next.state := by
      rw [nextState]
      refine ⟨⟨afterTrace⟩, records, emitted, rfl, packet, lookup, stable, fun done => ?_⟩
      exact ((ready.1 (by
        rw [← ((reactive_respond_application timeouts) leaks execution who response).1]
        exact done))).elim
    obtain ⟨final, finalState, stepped⟩ := openableCommitment_stop (timeouts := timeouts) bounds
      horizon scheduler certificate installed codeEq successful ordered
      (fun final trace ended same =>
        terminal_completed_of_decodedIntended (timeouts := timeouts) terminalCompletes ordered
        decoded pointIntended event final trace ended same)
      next invariant stop reached
    refine ⟨final, finalState, ?_⟩
    rcases stepped with failedHere | ⟨primary, primaryStep, drained⟩
    · right
      exact ⟨completionPoint_eq_none_of_not_fresh (timeouts := timeouts) finalState fun freshHere =>
        (freshIff final).mp freshHere failedHere, failedHere⟩
    · have clear := defaulted_eq_empty_of_intended_source_step residual decoded ready stepEq
        intended primary primaryStep
      have same : final.execution.application.config = primary.config := by
        rw [drained, primary.drain_eq_of_empty clear]
      have inStep : final.execution.application.config ∈
          (execution.application.config.step event ready committed).support :=
        same.symm ▸ primaryStep
      have pointEq := completionPoint_of_mem_step (timeouts := timeouts) (fresh := siteFresh
        (timeouts := timeouts) who site.1) residual decoded ready stepEq finalState inStep
      by_cases freshHere : siteFresh (timeouts := timeouts) who site.1 final
      · left
        rw [pointEq, ite_eq_left ⟨intended, freshHere⟩ ..]
      · right
        exact ⟨by rw [pointEq, ite_eq_right (fun good => freshHere good.2) ..],
          not_not.mp ((not_congr (freshIff final)).mp freshHere)⟩
  refine ⟨target, ?_, intended, stops⟩
  exact stepEq

open Classical in
theorem committed_sourceValue
    (terminalCompletes : ∀ control : (application setup timeouts leaks).Control,
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control) →
      control.execution.application.config.defaulted = ∅ →
      (application setup timeouts leaks).terminal (some control) →
      control.execution.application.config.cut.Terminal)
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
      (initialDistribution setup) horizon
      scheduler).InfoState who)] [Finite ((bounds.onePacketMenu timeouts
  leaks).protocol
      (initialDistribution setup) horizon scheduler).History]
    (assessment : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).BehavioralAssessment) {who : Player}
    (site : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).InformationSite who)
    {key : LateKey setup timeouts leaks}
    {event : setup.informationGraph.EventId} (decided : decidedEvent (timeouts := timeouts) key =
      some event)
    (pending : pendingEvent setup timeouts leaks who site.1 = some event)
    (choice : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).Choice who site.1) (response : (application setup timeouts leaks).Action)
    (selected : choice.1 = some response)
    (history : (onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler).InformationHistory who site.1)
    {remaining : Nat} {execution : (application setup timeouts leaks).Execution}
    (current : history.1.state = some ⟨remaining, some who, execution⟩)
    (atSite : site.1 = some (execution.logs who,
      execution.observe (application setup timeouts leaks) who))
    (member : response ∈ bounds.onePacketActions timeouts leaks who
      (execution.logs who) (execution.observe (application setup timeouts leaks) who))
    (material : (application setup timeouts leaks).Submission)
    (sends : response.transmission = some material) {serial : Nat}
    (packet : material.call.packet = .commitment event (who, .prepared serial))
    (turn : execution.application.publicView.ownTurn? who = some event)
    (ordered : execution.application.config.cut.IsPrefix (siteRank (timeouts := timeouts) site.1))
    {payload : L.Ty} (outputEq : setup.informationGraph.outputLayout event = .binding who payload)
    (codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .bind who payload)
    {value : L.Val payload}
    (after : material.call.candidateAfter who
      (execution.observe (application setup timeouts leaks) who).application.candidates
      (.prepared serial) = .openable ⟨payload, value⟩)
    {point : ProtocolState setup.program}
    (decoded : sourceServicePrefix? setup (siteRank (timeouts := timeouts) site.1)
      execution.application.config =
      some point)
    (pointIntended : ProtocolState.Intended setup.program point)
    (targetIntended : ∀ target ∈ (ProtocolState.step setup.program point
      (fun _ => sourceOfValue setup event outputEq value)).support,
      ProtocolState.Intended setup.program target)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) (profile : BehavioralProfile setup.program) :
    let installed := Profile.update (sig := (onePacketN).behavioralSignature)
      assessment.strategy who
      ((assessment.strategy who).withLaw site.1 (PMF.pure choice))
    let phase := (onePacketN).runBehavioralUntil
      ((bounds.onePacketMenu timeouts leaks).bounded (initialDistribution setup) horizon
        scheduler).wellFoundedHistories installed
      (LateStopped setup timeouts leaks bounds horizon scheduler (siteRank (timeouts := timeouts)
        site.1)) history.1
    expect phase (completionValue setup timeouts leaks bounds horizon scheduler parameter utility
      excludedPayoff profile (siteRank (timeouts := timeouts) site.1) (siteFresh (timeouts :=
        timeouts) who site.1) who
      (fun _ => excludedPayoff who)) =
      (1 - expect phase (fun final => if DecisionFailed (timeouts := timeouts) key final.state then
        (1 : ℝ) else 0)) *
        expect (ProtocolState.step setup.program point
          (fun _ => sourceOfValue setup event outputEq value))
          (sourcePointValue setup parameter utility excludedPayoff profile who) +
      expect phase (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 :
        ℝ) else 0) *
        excludedPayoff who := by
  intro installed phase
  obtain ⟨target, stepEq, intended, stops⟩ := committed_sourceKernel (timeouts := timeouts)
    terminalCompletes assessment
    site decided pending choice response selected history current atSite member
    material sends packet turn ordered outputEq codeEq after decoded pointIntended targetIntended
  let menu := bounds.onePacketMenu timeouts leaks
  let certificate := (menu.bounded (initialDistribution setup) horizon
    scheduler).wellFoundedHistories
  let targetValue := sourcePointValue setup parameter utility excludedPayoff profile who target
  let failure := fun final : (menu.protocol (initialDistribution setup) horizon scheduler).History
    =>
    if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0
  have ready : execution.application.config.cut.Ready event :=
    (execution.application.publicView_eventReady event).mp
      (PublicView.ownTurn?_spec _ who event turn).1
  have freshIff : ∀ control, siteFresh (timeouts := timeouts) who site.1 control ↔
      ¬ StoreEventFailed control.execution.application.config.store event := by
    intro control
    simp only [siteFresh, pending]
  have pointwise : ∀ final ∈ phase.support,
      completionValue setup timeouts leaks bounds horizon scheduler parameter utility
        excludedPayoff profile
          (siteRank (timeouts := timeouts) site.1) (siteFresh (timeouts := timeouts) who site.1) who
            (fun _ => excludedPayoff who) final =
        (1 - failure final) * targetValue + failure final * excludedPayoff who := by
    intro final supported
    obtain ⟨anchor, state, action, primary, primaryStep, drained⟩ :=
      lateStop_primary_drain certificate installed ordered ready
        (terminal_completed_of_decodedIntended terminalCompletes ordered decoded pointIntended
          event)
        history.1 current rfl final supported
    have primaryDone : event ∈ primary.config.cut.completed := by
      rw [execution.application.config.step_cut event ready action _ primaryStep,
        EventOrder.Cut.mem_complete]
      exact Or.inl rfl
    have completed : event ∈ anchor.execution.application.config.cut.completed := by
      rw [drained]
      exact EventGraph.Config.Step.path_completed_mono primary.drain_graph_steps primaryDone
    rw [completionValue_eq_elim setup timeouts leaks bounds horizon scheduler parameter utility
      excludedPayoff
      profile (siteRank (timeouts := timeouts) site.1) (siteFresh (timeouts := timeouts) who site.1)
        who (fun _ => excludedPayoff who) final]
    obtain ⟨other, otherState, cases⟩ := stops final supported
    have same : other = anchor :=
      Option.some.inj (otherState.symm.trans state)
    subst other
    rcases cases with pointEq | ⟨pointEq, failed⟩
    · have good : ¬ DecisionFailed (timeouts := timeouts) key final.state := by
        intro failed
        have stored : StoreEventFailed anchor.execution.application.config.store event := by
          simpa only [DecisionFailed, state, decided, completed, true_and] using failed
        have absent := completionPoint_eq_none_of_not_fresh (timeouts := timeouts) (rank := siteRank
          (timeouts := timeouts) site.1)
          (fresh := siteFresh (timeouts := timeouts) who site.1) state
          (fun fresh => (freshIff _).mp fresh stored)
        rw [pointEq] at absent
        cases absent
      simp only [pointEq, Option.elim_some, failure, good, ↓reduceIte, sub_zero, one_mul,
        zero_mul, add_zero, targetValue]
    · have failedHere : DecisionFailed (timeouts := timeouts) key final.state := by
        simpa only [DecisionFailed, state, decided, completed, true_and] using failed
      simp only [pointEq, Option.elim_none, failure, failedHere, ↓reduceIte, sub_self, zero_mul,
        one_mul, zero_add]
  rw [stepEq, expect_pure, expect_congr_on_support pointwise,
    expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _),
    expect_mul_const, expect_mul_const,
    expect_sub (payoffIntegrable_constant _ 1) (payoffIntegrable_of_finite _ _), expect_constant]



end

end Vegas
