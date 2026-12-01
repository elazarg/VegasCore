module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.FirstTurnReferenceResponse
public import Vegas.Game.OnePacket.Incentives.InitializedDistribution
public import Vegas.Game.ClientSpecification

@[expose] public section

/-! # History laws of the first-turn clients and faithful assessments -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" => ReactiveApplication.ResponseMenu.protocol (menu) initial horizon
  scheduler
local notation "model" => onePacketModel setup timeouts leaks bounds (initialDistribution setup)
  horizon scheduler

omit [DecidableEq Player] [Fintype Player] in
private theorem run_eq_of_shared_callbacks {E : ExecutionProtocol Player} [E.FiniteMovers]
    (M : InformationModel E) (first second : Profile M.behavioralSignature)
    (same : ∀ fuel h, h ∈ (M.runBehavioral first fuel).support →
      h ∈ (M.runBehavioral second fuel).support → ¬ E.terminal h.state →
      ∀ who, E.active h.state who →
      first who (M.infoOf who h.trace) = second who (M.infoOf who h.trace)) (fuel : Nat) :
    M.runBehavioral first fuel = M.runBehavioral second fuel := by
  induction fuel with
  | zero => rfl
  | succ n ih =>
    change (M.runBehavioralFrom first (n + 1) _) = M.runBehavioralFrom second (n + 1) _
    rw [M.runBehavioralFrom_add, M.runBehavioralFrom_add second]
    change (M.runBehavioral first n).bind _ = (M.runBehavioral second n).bind _
    rw [← ih]
    apply bind_congr_on_support
    intro h here
    by_cases done : E.terminal h.state
    · rw [M.runBehavioralFrom_of_terminal _ _ done, M.runBehavioralFrom_of_terminal _ _ done]
    have joint := M.behavioralJoint_congr h.trace done (first := first) (second := second) (by
      intro who
      by_cases active : E.active h.state who
      · exact same n h here (ih ▸ here) done who active
      · let _ := M.subsingleton_choice_of_not_active h.trace active
        let a := supportPoint (first who (M.infoOf who h.trace))
        exact (eq_pure_of_subsingleton _ a).trans (eq_pure_of_subsingleton _ a).symm)
    rw [M.runBehavioralFrom_succ_of_not_terminal first 0 done,
      M.runBehavioralFrom_succ_of_not_terminal second 0 done, joint]
    rfl

variable {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ} {exitPayoff : Player → ℝ}
  (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exitPayoff)

/-- At every elapsed horizon the physical first-turn policies and the faithful assessment
generate identical one-packet histories, including the scheduler's actions and all callbacks. -/
theorem OnePacketAssessmentFidelity.firstTurn_run
    {intended : setup.intendedModel.BehavioralAssessment}
    {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native) (turns fuel : Nat) :
    (model).runBehavioral (firstTurnOnePacketProfile (setup := setup) (timeouts := timeouts)
      (leaks := leaks) (bounds := bounds) (horizon := horizon) (scheduler := scheduler)
      spec.bound turns intended.strategy) fuel = (model).runBehavioral native.strategy fuel := by
  let honest := honestProfile setup timeouts leaks bounds initial horizon scheduler intended
  let compiled := firstTurnOnePacketProfile (timeouts := timeouts) (leaks := leaks)
    (bounds := bounds) (horizon := horizon)
    (scheduler := scheduler) spec.bound turns intended.strategy
  let ends := ((menu).bounded initial horizon scheduler).wellFoundedHistories
  have covered : bounds.CoversBindingValues := by
    intro event
    have values := spec.outputValues event
    cases e : setup.informationGraph.outputLayout event <;>
      first | trivial | simpa only [e] using values
  have intendedAt := counted_honest_initialized_intended (timeouts := timeouts)
    (fun c tr _ => spec.opportunity c ((menu).toRawTrace initial horizon scheduler tr))
    (fun c tr _ => spec.inclusion c ((menu).toRawTrace initial horizon scheduler tr))
    spec.timely (fun c tr _ => spec.completes c ((menu).toRawTrace initial horizon scheduler tr))
    spec.wellFormed spec.outputValues spec.capacity intended ends
  have notLate := counted_honest_initialized_not_late (timeouts := timeouts)
    (fun c tr _ => spec.opportunity c ((menu).toRawTrace initial horizon scheduler tr))
    (fun c tr _ => spec.inclusion c ((menu).toRawTrace initial horizon scheduler tr))
    spec.timely (fun c tr _ => spec.completes c ((menu).toRawTrace initial horizon scheduler tr))
    spec.wellFormed spec.outputValues spec.capacity intended ends
  suffices shared : ∀ (n : Nat) (h : (protocol).History),
      h ∈ ((model).runBehavioral honest n).support → ¬ (protocol).terminal h.state →
      ∀ who, (protocol).active h.state who →
      honest who ((model).infoOf who h.trace) = native.strategy who ((model).infoOf who h.trace) ∧
        (h ∈ ((model).runBehavioral compiled n).support →
          compiled who ((model).infoOf who h.trace) = honest who ((model).infoOf who h.trace)) by
    exact (run_eq_of_shared_callbacks (model) honest compiled (fun n h seen also running who on =>
      ((shared n h seen running who on).2 also).symm) fuel).symm.trans
      (run_eq_of_shared_callbacks (model) honest native.strategy (fun n h seen _ running who on =>
        (shared n h seen running who on).1) fuel)
  intro n h seen running who active
  change (app).actor h.state = some who at active
  obtain ⟨control, state⟩ := Option.ne_none_iff_exists'.mp (show h.state ≠ none by
    intro noneState
    rw [noneState] at active
    cases active)
  rcases control with ⟨remaining, actor, execution⟩
  rw [state] at active
  change actor = some who at active
  subst actor
  obtain ⟨point, decoded, main⟩ := intendedAt n h seen _ state
  have timely := notLate n h seen who
  refine ⟨fidelity.honestChoice_eq_of_intended spec.wellFormed h running who state point
    decoded main timely, ?_⟩
  intro visited
  obtain ⟨rank, ordered, read⟩ := decodedPoint_isPrefix decoded
  apply firstTurnOnePacket_eq_honestChoice_of_consistent_recall intended covered spec.inputValues
    spec.capacity spec.opportunity spec.timely turns h who state rank ordered point read main timely
  let admission := CommitmentInterface.values setup.program
  let source := normalizeDisclosureProfile setup.program (setup.decodeBehavioralProfile admission
    (setup.intendedSourceProfile admission intended.strategy))
  let timing := firstTurnTiming setup turns
  let players := serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks
    spec.bound turns timing source
  let policy := serviceTurnPolicy setup setup.informationDependencies timeouts.duration leaks
    spec.bound turns timing source who
  have valid := (menu).run_restrict_support_invariant initial horizon scheduler players
    (fun i => onePacketMenu_admits_client (bound := spec.bound) covered
      (candidateValues_initial (setup := setup) spec.inputValues) spec.capacity timing source i)
    (fun e => policy.Consistent (e.logs who)) (policy.recover_invariant (app).silentPolicy
      who players rfl) (fun _ _ => ReactiveApplication.Policy.Consistent.nil) n h visited
  rwa [state] at valid

/-- On the bounded raw ledger, normalizing packet aliases gives precisely the complete history
law of the embedded first-turn clients at settlement. -/
theorem ClientAssessmentRefinement.normalized_run_firstTurn
    {intended : setup.intendedModel.BehavioralAssessment}
    {rawAssessment : ((bounds.rawMenu timeouts leaks).information initial horizon
      scheduler).BehavioralAssessment}
    (refinement : ClientAssessmentRefinement setup timeouts leaks bounds horizon scheduler
      intended rawAssessment) (turns : Nat) :
    let raw := bounds.rawMenu timeouts leaks
    ((raw.run initial horizon scheduler rawAssessment.strategy).map
      (((reactiveNormalization timeouts) leaks).history raw (bounds.rawMenu_recall timeouts leaks)
        initial horizon scheduler)) =
      ((menu).run initial horizon scheduler (firstTurnOnePacketProfile (bounds := bounds)
        spec.bound turns intended.strategy)).map
          (bounds.onePacketRestriction timeouts leaks initial horizon scheduler).history := by
  intro raw
  have continuation := refinement.continuation (protocol).initHistory
    (raw.protocol initial horizon scheduler).initHistory rfl
  exact continuation.trans (congrArg (PMF.map _) (refinement.fidelity.firstTurn_run spec turns
    (2 * horizon + 1)).symm)

end Vegas
