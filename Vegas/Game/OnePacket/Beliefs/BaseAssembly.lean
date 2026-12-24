module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.BeliefPartsWiring
public import Vegas.Game.OnePacket.Beliefs.OwnIntended
public import Vegas.Game.OnePacket.Beliefs.IrregularReach
public import Vegas.Game.OnePacket.History.Retention
public import Vegas.Game.OnePacket.Beliefs.SwapFiberSum

@[expose] public section

/-! # Assembling the own and replay inputs of the one-packet certificate

At a forced site where the player owes no failure, all its prior completions
are intended. The hidden-value exchange between any two source histories
therefore gives the common operational fiber required by belief transport.
-/

noncomputable section

namespace Vegas

open SourceProgram
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction
  EventGraphRuntime Filter

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr}
  [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]
  [Finite setup.intendedProtocol.History]

local instance : Fintype ((bounds.onePacketMenu timeouts leaks).protocol
    (initialDistribution setup) horizon scheduler).History :=
  (bounds.onePacketMenu timeouts leaks).historyFintype (initialDistribution setup) horizon scheduler

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

section BaseInputs

variable (setup timeouts leaks bounds horizon scheduler)

open Classical in
/-- **The base inputs of the one-packet certificate** for one source sequence:
the tremble scales and the obligations not yet discharged other than the value
decompositions and late commitments, each a statement along every fully mixed
Bayes sequence of profiles assembled from the certificate's components, at the
forced sites. -/
structure OnePacketBaseInputs (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (slots : Nat) where
  /-- The tremble scale at each index. -/
  scale : ℕ → ℝ
  scale_pos : ∀ n, 0 < scale n
  scale_le_one : ∀ n, scale n ≤ 1
  scale_vanishing : Tendsto scale atTop (nhds 0)
  /-- A bound on the gap between a continuation value and the exclusion payoff. -/
  gapBound : ℝ
  gapBound_nonneg : 0 ≤ gapBound
  /-- Every binding and publication value is a bounded value. -/
  covers : bounds.CoversOutputValues
  /-- Every value of an initial binding input is a bounded value. -/
  coversInputs : bounds.CoversInputValues
  /-- Every player's binding events fit in the prepared slots. -/
  capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount
  /-- The late options use bounded slots. -/
  slotsLe : slots ≤ bounds.candidateCount
  /-- **Rare irregular histories** at every forced decision input at the player's
  own turn at which the player owes no failure, along every fully mixed Bayes
  sequence of assembled profiles. -/
  irregularInputs : ∀ (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds
    (initialDistribution setup) horizon
      scheduler slots p)) (targetSequence : ℕ → (onePacketN).BehavioralAssessment),
    OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale scale_pos
      scale_le_one
      weights targetSequence →
    (∀ n, (targetSequence n).IsFullyMixed) →
    (∀ n, BehavioralAssessment.IsBayesConsistent (onePacketN) (targetSequence n)
      ((bounds.onePacketMenu timeouts leaks).decisionRecall
        (initialDistribution setup) horizon scheduler).decisionInformationAntichain) →
    ∀ who (site : (onePacketN).InformationSite who),
      ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
        horizon scheduler ((onePacketN).agentAt site) →
      ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
        horizon scheduler ((onePacketN).agentAt site) →
      ∀ {past : List (application setup timeouts leaks).PlayerEntry}
        {view : (application setup timeouts leaks).PlayerView}, site.1 = some (past, view) →
      ∀ {event : setup.informationGraph.EventId},
      view.application.publicView.ownTurn? who = some event →
      OnePacketIrregularInputs setup timeouts leaks bounds horizon scheduler sequence
        targetSequence site
  /-- **The own and replay inputs** at every forced decision input at the
  player's own turn at which the player owes no failure, along every fully mixed
  Bayes sequence of assembled profiles. These are the sites with a projected
  decision (`Vegas.projectedDecision_of_forcedAgent`), late deliveries
  included. -/
  ownInputs : ∀ (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds
    (initialDistribution setup) horizon
      scheduler slots p)) (targetSequence : ℕ → (onePacketN).BehavioralAssessment),
    OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale scale_pos
      scale_le_one
      weights targetSequence →
    (∀ n, (targetSequence n).IsFullyMixed) →
    (∀ n, BehavioralAssessment.IsBayesConsistent (onePacketN) (targetSequence n)
      ((bounds.onePacketMenu timeouts leaks).decisionRecall
        (initialDistribution setup) horizon scheduler).decisionInformationAntichain) →
    ∀ who (site : (onePacketN).InformationSite who),
      ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
        horizon scheduler ((onePacketN).agentAt site) →
      ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
        horizon scheduler ((onePacketN).agentAt site) →
      ∀ {past : List (application setup timeouts leaks).PlayerEntry}
        {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
        {event : setup.informationGraph.EventId},
      view.application.publicView.ownTurn? who = some event →
      ∀ decision : setup.intendedModel.IsDecisionInfo who (projectView setup timeouts leaks who
        site.1),
      OnePacketOwnInputs setup timeouts leaks bounds horizon scheduler sequence targetSequence site
        (projectedSite setup timeouts leaks decision) atSite rfl
  /-- Some late option sends at a slot. -/
  slots_pos : 0 < slots

omit [Finite setup.intendedProtocol.History] in
/-- Some prepared slot is bounded, once there is a player. -/
theorem OnePacketBaseInputs.one_le_candidateCount
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment} {slots : Nat}
    (inputs : OnePacketBaseInputs setup timeouts leaks bounds horizon scheduler sequence slots)
    (who : Player) : 1 ≤ bounds.candidateCount :=
  Nat.zero_lt_of_lt (inputs.capacity who)

/-- **The forced-belief inputs** at a forced decision input at the player's own
turn at which the player owes no failure: the bound on irregular histories and
the own and replay inputs there. -/
def OnePacketBaseInputs.beliefInputs {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    {slots : Nat}
    (inputs : OnePacketBaseInputs setup timeouts leaks bounds horizon scheduler sequence slots)
    (weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p))
    (targetSequence : ℕ → (onePacketN).BehavioralAssessment)
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence
      inputs.scale
      inputs.scale_pos inputs.scale_le_one weights
        targetSequence)
    (mixed : ∀ n, (targetSequence n).IsFullyMixed)
    (bayes : ∀ n, BehavioralAssessment.IsBayesConsistent (onePacketN) (targetSequence n)
      ((bounds.onePacketMenu timeouts leaks).decisionRecall
        (initialDistribution setup) horizon scheduler).decisionInformationAntichain)
    (who : Player) (site : (onePacketN).InformationSite who)
    (forced : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler ((onePacketN).agentAt
      site))
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
    {event : setup.informationGraph.EventId} (turn : view.application.publicView.ownTurn? who =
      some event)
    (decision : setup.intendedModel.IsDecisionInfo who (projectView setup timeouts leaks who
      site.1)) :
    OnePacketBeliefInputs setup timeouts leaks bounds horizon scheduler sequence targetSequence site
      (projectedSite setup timeouts leaks decision) atSite rfl where
  toOnePacketIrregularInputs := inputs.irregularInputs weights targetSequence assembled mixed
    bayes who site forced notOwing atSite turn
  toOnePacketOwnInputs := inputs.ownInputs weights
    targetSequence assembled mixed bayes who site
    forced notOwing atSite turn decision

end BaseInputs

omit [Finite setup.intendedProtocol.History] in
/-- The decision site of an agent neither free nor owing, on its own turn, is a
forced turn without debt. -/
theorem ownTurnSite_of_not_owing {who : Player} {site : (onePacketN).InformationSite who}
    (notFree : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler ((onePacketN).agentAt site))
    {sourceSite : setup.intendedModel.InformationSite who}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (atSite : site.1 = some (past, view))
    (projected : sourceSite.1 = projectView setup timeouts leaks who site.1)
    {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event) :
    OwnTurnSite setup timeouts leaks bounds horizon scheduler site sourceSite past view where
  decision := atSite
  forced := forcedAgent_of_not_free setup timeouts leaks bounds (initialDistribution setup) horizon
    scheduler notFree
  projected := projected
  debtFree := siteDebtFree_of_not_owing setup timeouts leaks bounds horizon scheduler notOwing
  turn := ⟨event, turn⟩

open Classical in
/-- Own and replay inputs follow from a debt-free forced site, the assembled
profiles, and coverage of all binding values. No own-completion or common-fiber
hypothesis remains. -/
def OnePacketOwnInputs.ofAssembled (wellFormed : setup.WellFormed)
    {sequence : ℕ → setup.intendedModel.BehavioralAssessment}
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    {scale : ℕ → ℝ} {scale_pos : ∀ n, 0 < scale n} {scale_le_one : ∀ n, scale n ≤ 1}
    (depth : ℕ)
    (scaleEq : ∀ n, scale n = trembleScale
      (combinedFloor setup timeouts leaks bounds horizon scheduler (sequence n)) depth n)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    {slots : Nat}
    {weights : ℕ → ∀ p, PMF (OnePacketPart setup timeouts leaks bounds (initialDistribution setup)
      horizon scheduler slots p)}
    {targetSequence : ℕ → (onePacketN).BehavioralAssessment}
    (assembled : OnePacketAssembled setup timeouts leaks bounds horizon scheduler sequence scale
      scale_pos
      scale_le_one weights targetSequence)
    {who : Player} {site : (onePacketN).InformationSite who}
    (notFree : ¬ FreeAgent setup timeouts leaks bounds (initialDistribution setup) horizon scheduler
      ((onePacketN).agentAt site))
    (notOwing : ¬ OwingAgent setup timeouts leaks bounds (initialDistribution setup) horizon
      scheduler
      ((onePacketN).agentAt site))
    {sourceSite : setup.intendedModel.InformationSite who}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView}
    (atSite : site.1 = some (past, view))
    (projected : sourceSite.1 = projectView setup timeouts leaks who site.1)
    {event : setup.informationGraph.EventId}
    (turn : view.application.publicView.ownTurn? who = some event) :
    OnePacketOwnInputs setup timeouts leaks bounds horizon scheduler sequence targetSequence site
      sourceSite atSite projected := by
  have atTurn := ownTurnSite_of_not_owing notFree notOwing atSite projected turn
  let own : ∀ n (history : (onePacketN).InformationHistory who site.1),
      RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who history.1.trace →
      OwnCompletionsIntended (timeouts := timeouts) (bounds := bounds) (horizon := horizon)
        (scheduler := scheduler)
        who history.1.trace := fun _ history _ =>
    ownCompletionsIntended_of_siteNotOwes (timeouts := timeouts) wellFormed atTurn.debtFree history
  let steps := assembledOperationalSteps (timeouts := timeouts) wellFormed sequence scale scale_pos
    scale_le_one depth
    scaleEq covers capacity weights assembled who
  let fiberMass : ℕ → ℝ := fun n =>
    ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n) who
        history.1.trace ∧
        replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site atSite
          projected
          history = sourceSite.2.choose,
      operationalWeight setup timeouts leaks who (steps.mass n)
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
  refine OnePacketOwnInputs.ofCertificate (timeouts := timeouts) wellFormed depth scaleEq covers
    capacity assembled
    atSite projected own fiberMass ?_
  intro n point
  change _ = ∑ history with RegularTrace setup timeouts leaks bounds horizon scheduler (sequence n)
    who
      history.1.trace ∧
      replayProjection setup timeouts leaks bounds horizon scheduler sourceSite site atSite
        projected
        history = sourceSite.2.choose,
    operationalWeight setup timeouts leaks who (steps.mass n)
      (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
  exact atTurn.fiber_sum_eq wellFormed (sourceMixed n)
    (bindingFieldsCovered_of_covers covers coversInputs) _ point sourceSite.2.choose

section LateBounds

variable (setup timeouts leaks bounds horizon scheduler)

omit [Fintype Player] [(application setup timeouts leaks).FiniteNature
    (initialDistribution setup) scheduler]
  [Finite setup.intendedProtocol.History]
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)] in
/-- A late delivery is a decision input showing the player's own turn. -/
theorem lateDelivery_input {who : Player} {info : (application setup timeouts leaks).Info}
    (late : LateDelivery setup timeouts leaks who info) :
    ∃ input : List (application setup timeouts leaks).PlayerEntry × (application setup timeouts
      leaks).PlayerView,
      info = some input ∧ ∃ event, input.2.application.publicView.ownTurn? who = some event := by
  obtain ⟨past, view, event, atSite, pending, _⟩ := late
  rw [atSite] at pending
  exact ⟨(past, view), atSite, event, (pendingEvent_spec (timeouts := timeouts) (setup := setup)
    pending).1⟩

end LateBounds

section SetupAssembly

variable (setup timeouts leaks bounds horizon scheduler)

open Classical in
/-- Value coverage and enough prepared slots construct all base comparison
inputs at the canonical tremble scale. -/
def OnePacketBaseInputs.ofSetup
    (wellFormed : setup.WellFormed)
    (sequence : ℕ → setup.intendedModel.BehavioralAssessment)
    (sourceMixed : ∀ n, (sequence n).IsFullyMixed)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ who, bindingEventCount setup.informationGraph who < bounds.candidateCount)
    (slots_pos : 0 < bounds.candidateCount) :
    OnePacketBaseInputs setup timeouts leaks bounds horizon scheduler sequence
      bounds.candidateCount where
  scale := combinedFloorScale setup timeouts leaks bounds horizon scheduler sequence
    (2 * horizon + 2)
  scale_pos := combinedFloorScale_pos setup timeouts leaks bounds horizon scheduler sequence _
  scale_le_one :=
    combinedFloorScale_le_one setup timeouts leaks bounds horizon scheduler sequence _
  scale_vanishing :=
    tendsto_combinedFloorScale setup timeouts leaks bounds horizon scheduler sequence _
  gapBound := 0
  gapBound_nonneg := le_rfl
  covers := covers
  coversInputs := coversInputs
  capacity := capacity
  slotsLe := le_rfl
  irregularInputs weights _targetSequence assembled _mixed _bayes _who _site notFree notOwing
      {_past} {_view} atSite {_event} turn :=
    OnePacketIrregularInputs.ofAssembled (timeouts := timeouts) wellFormed sourceMixed
      (combinedFloorScale_pos setup timeouts leaks bounds horizon scheduler sequence _)
      (combinedFloorScale_le_one setup timeouts leaks bounds horizon scheduler sequence _)
      (2 * horizon + 2) (fun _ => rfl) covers capacity weights assembled notFree notOwing atSite
      turn
  ownInputs _weights _targetSequence assembled _mixed _bayes _who _site
    notFree notOwing
      {_past} {_view} atSite {_event} turn _decision :=
    OnePacketOwnInputs.ofAssembled (timeouts := timeouts) wellFormed sourceMixed (2 * horizon + 2)
      (fun _ => rfl) covers coversInputs capacity assembled notFree notOwing atSite rfl turn
  slots_pos := slots_pos

end SetupAssembly

end Vegas
