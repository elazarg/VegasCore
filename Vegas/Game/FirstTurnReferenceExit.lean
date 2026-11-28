module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.FirstTurnReferenceRegularity
public import Vegas.Game.FixedExitSequentialFromNash

@[expose] public section

/-! # Agreement under unilateral play up to the deviator's own exit -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "nativeApp" => application setup timeouts leaks
local notation "initial" => initialDistribution setup
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "model" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "reference" => firstTurnOnePacketProfile (bounds := bounds)
  (horizon := horizon) (scheduler := scheduler)
local notation "ownExit" => OwnExitDetermined (timeouts := timeouts) (leaks := leaks)
  (failureProfile setup.program)
local notation "Clear" => ReactiveApplication.stateInvariant (app := nativeApp)
  (fun state : EventGraphRuntime.State setup.informationGraph =>
    EventGraph.Config.defaulted (EventGraphRuntime.State.config state) = ∅)

private theorem notOwed_of_not_ownExit (history : (protocol).History)
    (control : (nativeApp).Control) (state : history.state = some control)
    (focal : Player) (live : ¬ ownExit focal history.state) :
    ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point := by
  intro point decoded debt
  apply live
  right
  apply decodedState_of_nativeDecodedState (failureProfile setup.program) history _ debt
  rw [state]
  exact decoded

/-- A unilateral reference deviation cannot induce a foreign public default
before its own payoff is fixed by public exclusion or source debt. This
uses the actual protected inclusion and opportunity guarantees. -/
theorem firstTurnOnePacket_clear_before_ownExit
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks initial horizon scheduler bound)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (intended : setup.intendedModel.BehavioralAssessment)
    (focal : Player) (replacement : (model).BehavioralPolicy focal) :
    ∀ elapsed (history : (protocol).History),
      history ∈ ((model).runBehavioral
        (Profile.update (sig := (model).behavioralSignature)
          (reference bound turns intended.strategy) focal replacement) elapsed).support →
      ¬ ownExit focal history.state → Clear history.state := by
  classical
  let profile := Profile.update (sig := (model).behavioralSignature)
    (reference bound turns intended.strategy) focal replacement
  apply (model).runBehavioralFrom_support_history_induction profile (protocol).initHistory
    (fun history => ¬ ownExit focal history.state → Clear history.state)
  · exact fun _ => trivial
  intro elapsed history visited priorClear running next supported live
  obtain ⟨⟨joint, legal, moved⟩, _⟩ :=
    (model).mem_support_runBehavioralFrom_one profile running supported
  change next.state ∈ ((nativeApp).transition initial horizon scheduler history.state joint).support
    at moved
  have initialEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (EventGraphRuntime.State.initial (graph := setup.informationGraph)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rcases history with ⟨state, trace⟩
  cases state with
  | none =>
    change next.state ∈ ((initial).map (fun draw =>
      some ⟨horizon, none, ReactiveApplication.Execution.initial nativeApp draw⟩)).support at moved
    obtain ⟨sample, drawn, current⟩ := (PMF.mem_support_map_iff _ _ _).mp moved
    rw [initialEq, PMF.mem_support_map_iff] at drawn
    obtain ⟨_, _, rfl⟩ := drawn
    rw [← current]
    rfl
  | some before =>
    obtain ⟨after, afterState, _⟩ := (nativeApp).transition_recall_prefix initial horizon scheduler
      before next.state joint moved
    have moved' : some after ∈ ((nativeApp).transition initial horizon scheduler
        (some before) joint).support := afterState ▸ moved
    have beforeLive : ¬ ownExit focal (some before) := by
      intro exits
      apply live
      rw [afterState]
      rcases exits with ⟨found, eq, defaulted⟩ | debt
      · cases Option.some.inj eq
        exact Or.inl ⟨after, rfl,
          reactive_protocol_defaulted_mono timeouts leaks initial horizon scheduler before after
            joint moved' defaulted⟩
      · exact Or.inr (decodedHolds_transition (owesFailure_stepClosed focal) initial
          horizon scheduler (some before) (some after) joint debt moved')
    have clear : before.execution.application.config.defaulted = ∅ := priorClear beforeLive
    have notOwed := notOwed_of_not_ownExit (bounds := bounds) (horizon := horizon)
      (scheduler := scheduler) ⟨some before, trace⟩ before rfl focal beforeLive
    rcases clear_or_environment_of_transition timeouts leaks initial horizon scheduler before
      next.state joint clear moved with ⟨found, state, clean⟩ |
        ⟨remaining, execution, rfl, command, changed, _, reached, state⟩
    · rw [state]
      exact clean
    rw [state]
    change changed.application.config.defaulted = ∅
    by_contra dirty
    obtain ⟨owner, defaulted⟩ := Finset.nonempty_iff_ne_empty.mpr dirty
    have foreign : owner ≠ focal := by
      intro same
      subst owner
      exact live (Or.inl ⟨_, state, defaulted⟩)
    have rawTrace := (menu).toRawTrace initial horizon scheduler (state ▸ next.trace)
    rw [initialEq] at rawTrace
    have evidence := ExclusionEvidence.history timeouts leaks
      (setup.initialDistribution.map setup.eventInputs) horizon scheduler rawTrace
    obtain ⟨event, owned, failed⟩ := (evidence.defaulted_zero owner).mp defaulted
    obtain ⟨regular, earlierMain⟩ :=
      firstTurnOnePacket_regular_and_main_before_default_or_debt wellFormed covers coversInputs
        capacity opportunity timely turns intended focal replacement elapsed ⟨_, trace⟩ visited
        _ rfl clear notOwed
    have realized : some ⟨remaining, command.actor? nativeApp, changed⟩ ∈
        ((protocol).step (some ⟨remaining + 1, none, execution⟩) ⟨joint, legal⟩).support :=
      state ▸ moved
    obtain ⟨actualEvent, actual, prior, response, actions, allowed, step, _, isPrefix, acting,
      chosen, pending, fresh, nonmain⟩ :=
      nonmain_prefix_of_firstForeignFailure wellFormed covers capacity intended focal owner
        foreign
        (fun control history _ => opportunity control
          ((menu).toRawTrace initial horizon scheduler history))
        (fun control history _ => inclusion control
          ((menu).toRawTrace initial horizon scheduler history))
        timely remaining execution trace event clear regular notOwed owned command changed
        reached (trace.extend joint legal realized) (.extend .refl joint legal realized) failed
    have mainStep :=
      mainActivationStep_of_tracePrefix intended focal 0 prior actions allowed step isPrefix
        earlierMain (Nat.zero_le _)
    have first : FirstActivation setup timeouts leaks owner
        (some (actual.execution.logs owner, actual.execution.observe nativeApp owner)) :=
      ⟨_, _, actualEvent, rfl, pending, fresh⟩
    have main := mainStep owner acting foreign first
    rw [chosen, Option.getD_some] at main
    exact nonmain main

/-- Every nondeviator's active response law agrees up to the deviator's
irrevocable exit, on all histories generated by that unilateral reference
deviation. There is no single-opportunity requirement. -/
theorem firstTurnOnePacket_agrees_before_ownExit
    (wellFormed : setup.WellFormed)
    {intended : setup.intendedModel.BehavioralAssessment} {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (inclusion : ProtectedInclusion timeouts leaks initial horizon scheduler bound)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (focal : Player) (replacement : (model).BehavioralPolicy focal)
    (elapsed : Nat) (history : (protocol).History)
    (visited : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature) (reference bound turns intended.strategy)
        focal replacement) elapsed).support)
    (live : ¬ ownExit focal history.state) (running : ¬ (protocol).terminal history.state)
    (who : Player) (foreign : who ≠ focal) (active : (protocol).active history.state who) :
    reference bound turns intended.strategy who ((model).infoOf who history.trace) =
      native.strategy who ((model).infoOf who history.trace) := by
  have clear := firstTurnOnePacket_clear_before_ownExit wellFormed covers coversInputs capacity
    opportunity inclusion timely turns intended focal replacement elapsed history visited live
  rcases history with ⟨last, trace⟩
  cases last with
  | none => cases active
  | some control =>
    rcases control with ⟨remaining, actor, execution⟩
    change actor = some who at active
    subst actor
    exact firstTurnOnePacket_agrees_before_default_or_debt wellFormed fidelity covers coversInputs
      capacity opportunity timely turns focal replacement elapsed ⟨_, trace⟩ visited running who
      foreign rfl clear (notOwed_of_not_ownExit ⟨_, trace⟩ _ rfl focal live)

end Vegas
