module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Incentives.CompletionDistribution
public import Vegas.Game.OnePacket.Incentives.LateBadMass
public import Vegas.Game.OnePacket.Incentives.LateLumping
public import Vegas.Game.OnePacket.Incentives.LateCertificate
public import GameTheoryExtensions.Math.Probability.AffineDecorrelation
public import Vegas.Game.OnePacket.Beliefs.LateSuccess

@[expose] public section

/-! # Completion and posterior values under native laws -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L] {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu timeouts leaks) (initialDistribution setup) horizon scheduler

open Classical in
/-- On any actual law supported on completed events, missing intended completion
points without failure have exactly the mass of the physical bad-stop observable. -/
theorem completionPoint_badMass_eq_lateBadStop
    (law : PMF (E).History) (rank : Nat) (key : LateKey setup timeouts leaks)
    (event : setup.informationGraph.EventId)
    (decided : decidedEvent (timeouts := timeouts) key = some event)
    (fresh : (application setup timeouts leaks).Control → Prop)
    (completed : ∀ final ∈ law.support,
      ∃ control : (application setup timeouts leaks).Control, final.state = some control ∧
        event ∈ control.execution.application.config.cut.completed) :
    (law.toOuterMeasure {final |
      completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none ∧
        ¬ DecisionFailed (timeouts := timeouts) key final.state}).toReal =
      expect law (lateBadStop setup timeouts leaks bounds horizon scheduler rank fresh event) := by
  rw [← expect_indicator]
  apply expect_congr_on_support
  intro final member
  obtain ⟨control, state, completed⟩ := completed final member
  have failed : DecisionFailed (timeouts := timeouts) key final.state ↔
      StoreEventFailed control.execution.application.config.store event := by
    simp only [state, DecisionFailed, decided, completed, true_and]
  have successful : (∃ next : (application setup timeouts leaks).Control,
      final.state = some next ∧ event ∈ next.execution.application.config.cut.completed ∧
        ¬ StoreEventFailed next.execution.application.config.store event) ↔
      ¬ DecisionFailed (timeouts := timeouts) key final.state := by
    rw [failed]
    constructor
    · rintro ⟨next, same, _completed, works⟩
      rw [state, Option.some.injEq] at same
      cases same
      exact works
    · intro works
      exact ⟨_, state, completed, works⟩
  unfold lateBadStop
  simp only [Set.mem_ofPred_eq]
  have equivalence :
      (completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none ∧
        ¬ DecisionFailed (timeouts := timeouts) key final.state) ↔
      (∃ next : (application setup timeouts leaks).Control,
        final.state = some next ∧ event ∈ next.execution.application.config.cut.completed ∧
          ¬ StoreEventFailed next.execution.application.config.store event) ∧
        completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final = none :=
    ⟨fun holds => ⟨successful.mpr holds.2, holds.1⟩,
      fun holds => ⟨holds.2, successful.mp holds.1⟩⟩
  by_cases first : completionPoint setup timeouts leaks bounds horizon scheduler rank fresh final =
      none ∧ ¬ DecisionFailed (timeouts := timeouts) key final.state
  · rw [ite_eq_left first, ite_eq_left (equivalence.mp first)]
  · rw [ite_eq_right first, ite_eq_right (fun second => first (equivalence.mpr second))]

section CommitmentValues

variable (setup timeouts leaks bounds horizon scheduler)
  [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
  {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
  (excludedPayoff : Player → ℝ)
  [∀ who, DecidableEq ((onePacketModel setup timeouts leaks bounds
    (initialDistribution setup) horizon
    scheduler).InfoState who)]

local notation "onePacketN" =>
  onePacketModel setup timeouts leaks bounds (initialDistribution setup) horizon scheduler

open Classical in
/-- **The value of committing a choice at a site history.** The expected source
continuation value of `profile` after the source step of `choice` at the point
the history's configuration decodes to after `rank` events, when that point is a
point of the intended game; the exclusion payoff otherwise. -/
def decodedCommitValue (profile : BehavioralProfile setup.program) (who : Player) (rank : Nat)
    (choice : Option (OwnAction Player L))
    (history : ((bounds.onePacketMenu timeouts leaks).protocol (initialDistribution setup)
      horizon scheduler).History) : ℝ :=
  match history.state with
  | none => excludedPayoff who
  | some control =>
      match sourceServicePrefix? setup rank control.execution.application.config with
      | none => excludedPayoff who
      | some point =>
          if IntendedReached setup point then
            expect (ProtocolState.step setup.program point fun _ => choice)
              (sourcePointValue setup parameter utility excludedPayoff profile who)
          else excludedPayoff who

/-- **The value of committing a choice at a site.** The belief average, over the
histories of a site, of the value of committing the choice at their decoded
point of the site's rank. -/
def siteCommitValue (assessment : (onePacketN).BehavioralAssessment)
    (profile : BehavioralProfile setup.program) {who : Player}
    (site : (onePacketN).InformationSite who) (choice : Option (OwnAction Player L)) : ℝ :=
  expect (assessment.belief who site) fun history =>
    decodedCommitValue setup timeouts leaks bounds horizon scheduler parameter utility
      excludedPayoff
      profile who (siteRank (timeouts := timeouts) site.1) choice history.1

end CommitmentValues

section PosteriorValues

variable (setup timeouts leaks bounds horizon scheduler)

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
/-- Read a source value at the intended point of a site's rank, using the
exclusion payoff when a history has no such point. -/
def decodedContinuationValue (excluded : ℝ) (pointValue : ProtocolState setup.program → ℝ)
    (rank : Nat) (history : (NP).History) : ℝ :=
  match history.state with
  | none => excluded
  | some control =>
      match sourceServicePrefix? setup rank control.execution.application.config with
      | none => excluded
      | some point => if IntendedReached setup point then pointValue point else excluded

open Classical in
/-- A common native posterior transfers conditional affine values to an affine
site value. The failure approximation uses the operational record, while the
source value uses the decoded point. -/
theorem posterior_stopped_value_affine
    [(application setup timeouts leaks).FiniteNature (initialDistribution setup) scheduler]
    [∀ who, DecidableEq ((N).InfoState who)]
    {who : Player} (site : (N).InformationSite who)
    (target : (N).BehavioralAssessment) (law : PMF ((N).Choice who site.1))
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (atSite : site.1 = some (past, view))
    (key : LateKey setup timeouts leaks) {unforced gamma : ℝ}
    (unforcedMass : expect (target.belief who site) (fun history =>
        if ForcedState setup timeouts leaks who history.1.state then (0 : ℝ) else 1) ≤ unforced)
    (decorrelated : BeliefDecorrelated (target.belief who site)
      (fun history => operationalRecord setup timeouts leaks bounds horizon scheduler
        history.1.trace)
      (fun history => nativeDecodedState setup timeouts leaks history.1.state) gamma)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (excludedPayoff : Player → ℝ) {payoffBound : ℝ} (boundNonneg : 0 ≤ payoffBound)
    (readoutBounded : ∀ readout,
      |exclusionReadoutUtility setup parameter utility excludedPayoff readout who| ≤ payoffBound)
    (excludedBounded : |excludedPayoff who| ≤ payoffBound)
    (pointValue : ProtocolState setup.program → ℝ)
    (pointBounded : ∀ point, |pointValue point| ≤ payoffBound)
    (lumped : List (Option (OperationalState setup timeouts leaks)) → ℝ)
    (lumpedUnit : ∀ record, 0 ≤ lumped record ∧ lumped record ≤ 1)
    {error pathError : ℝ} (errorNonneg : 0 ≤ error) (pathNonneg : 0 ≤ pathError) :
    let belief := target.belief who site
    let installed := Profile.update (sig := (N).behavioralSignature) target.strategy who
      ((target.strategy who).withLaw site.1 law)
    let certificate := ((Menu).bounded (initialDistribution setup) horizon
      scheduler).wellFoundedHistories
    let stopped := fun final : (NP).History => ¬ Clear final.state ∨
      DecodedState setup timeouts leaks (failureProfile setup.program)
        (ProtocolState.OwesFailure who setup.program) final.state
    let payoff := fun final : (NP).History => if stopped final then excludedPayoff who else
      exclusionBase setup timeouts parameter utility excludedPayoff leaks final.state who
    let failure := fun history : (N).InformationHistory who site.1 =>
      expect (localHistoryRun (2 * horizon + 1) target site law history)
        (fun final => if DecisionFailed (timeouts := timeouts) key final.state then (1 : ℝ) else 0)
    let value := fun history : (N).InformationHistory who site.1 =>
      decodedContinuationValue setup timeouts leaks bounds horizon scheduler (excludedPayoff who)
        pointValue (siteRank (timeouts := timeouts) site.1) history.1
    let result := fun history : (N).InformationHistory who site.1 =>
      expect ((N).runBehavioralUntil certificate installed stopped history.1) payoff
    (∀ history ∈ belief.support, ForcedState setup timeouts leaks who history.1.state →
      |failure history - lumped
        (operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)| ≤
        pathError) →
    (∀ history ∈ belief.support, ForcedState setup timeouts leaks who history.1.state →
      |result history - (excludedPayoff who +
        (1 - failure history) * (value history - excludedPayoff who))| ≤ error) →
    |expect belief result -
      (excludedPayoff who +
        (1 - localFailure (2 * horizon + 1) target site
          {final | DecisionFailed (timeouts := timeouts) key final.state} law) *
          (expect belief value - excludedPayoff who))| ≤
      error + 2 * payoffBound * unforced + 4 * payoffBound * (pathError + unforced) +
      4 * payoffBound * gamma := by
  intro belief installed certificate stopped payoff failure value result failureNear payoffNear
  let valueOf : setup.ProtocolState → ℝ := fun found => match found with
    | none => excludedPayoff who
    | some point => if IntendedReached setup point then pointValue point else excludedPayoff who
  have failureUnit : ∀ history, 0 ≤ failure history ∧ failure history ≤ 1 :=
    fun _ => expect_mem_unit _ _ fun _ => by split <;> norm_num
  have valueBounded : ∀ found, |valueOf found| ≤ payoffBound := by
    intro found
    cases found with
    | none => exact excludedBounded
    | some point =>
        simp only [valueOf]
        split
        · exact pointBounded point
        · exact excludedBounded
  have valueEq : ∀ history : (N).InformationHistory who site.1,
      value history = valueOf (nativeDecodedState setup timeouts leaks history.1.state) := by
    intro history
    obtain ⟨remaining, execution, current, _, _, ordered⟩ :=
      ordered_of_site setup timeouts leaks bounds horizon scheduler atSite history
    unfold value decodedContinuationValue
    rw [current]
    change _ = valueOf (decodedPoint setup execution.application.config)
    rw [decodedPoint_eq_of_isPrefix ordered]
  have payoffBounded : ∀ final, |payoff final| ≤ payoffBound := by
    intro final
    dsimp only [payoff]
    split
    · exact excludedBounded
    · exact abs_exclusionBase_le setup timeouts parameter utility excludedPayoff leaks
        final.state who excludedBounded readoutBounded
  have affine := abs_expect_affine_sub_le_of_decorrelated_on belief
    (fun history => operationalRecord setup timeouts leaks bounds horizon scheduler history.1.trace)
    (fun history => nativeDecodedState setup timeouts leaks history.1.state) decorrelated
    failure result value lumped valueOf (excludedPayoff who)
    (fun history => ForcedState setup timeouts leaks who history.1.state) unforcedMass
    failureUnit lumpedUnit valueBounded valueEq excludedBounded
    (fun _ => expect_abs_le_of_bounded boundNonneg payoffBounded)
    pathNonneg errorNonneg failureNear payoffNear
  have failureEq : localFailure (2 * horizon + 1) target site
      {final | DecisionFailed (timeouts := timeouts) key final.state} law = expect belief failure :=
        by
    unfold localFailure
    rw [expect_localRun]
    rfl
  rw [failureEq]
  exact affine

end PosteriorValues

end Vegas
