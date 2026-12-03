module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.EnvironmentSteps
public import Vegas.Pending.EventSampleObservation
public import Vegas.EventGraph.BarrierInformation

@[expose] public section

/-! # Chance mass depends only on paired public endpoints -/

noncomputable section

namespace Vegas.EventGraph

open GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

end Vegas.EventGraph

namespace Vegas

open SourceProgram Interaction EventGraphRuntime
open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

/-- Public completion order, sampled outputs and sample distributions determine
completion mass, without a reachability or one-step premise. -/
theorem completionMass_eq_of_public
    {before after imageBefore imageAfter : EventGraphRuntime.State setup.informationGraph}
    (beforePublic : setup.informationGraph.publicObserve before.config =
      setup.informationGraph.publicObserve imageBefore.config)
    (afterPublic : setup.informationGraph.publicObserve after.config =
      setup.informationGraph.publicObserve imageAfter.config) :
    completionMass setup before after = completionMass setup imageBefore imageAfter := by
  have beforeOrder := congrArg EventPublicObservation.completionOrder beforePublic
  have afterOrder := congrArg EventPublicObservation.completionOrder afterPublic
  change before.config.history.map EventCompletion.event =
    imageBefore.config.history.map EventCompletion.event at beforeOrder
  change after.config.history.map EventCompletion.event =
    imageAfter.config.history.map EventCompletion.event at afterOrder
  have beforeLength := congrArg List.length beforeOrder
  simp only [List.length_map] at beforeLength
  have suffix : (after.config.history.drop before.config.history.length).map
        EventCompletion.event =
      (imageAfter.config.history.drop imageBefore.config.history.length).map
        EventCompletion.event := by
    rw [List.map_drop, List.map_drop, afterOrder, beforeLength]
  cases left : after.config.history.drop before.config.history.length with
  | nil =>
      cases right : imageAfter.config.history.drop imageBefore.config.history.length with
      | nil =>
          unfold completionMass
          rw [left, right]
      | cons record rest =>
          simp only [left, right, List.map_nil, List.map_cons] at suffix
          cases suffix
  | cons record rest =>
      cases right : imageAfter.config.history.drop imageBefore.config.history.length with
      | nil =>
          simp only [left, right, List.map_nil, List.map_cons] at suffix
          cases suffix
      | cons imageRecord imageRest =>
          have eventEq : record.event = imageRecord.event := by
            simp only [left, right, List.map_cons, List.cons.injEq] at suffix
            exact suffix.1
          rcases record with ⟨event, decision, defaultEvent⟩
          rcases imageRecord with ⟨imageEvent, imageDecision, imageDefault⟩
          change event = imageEvent at eventEq
          subst imageEvent
          unfold completionMass
          rw [left, right]
          dsimp only
          by_cases chance : setup.informationGraph.actor? event = none
          · simp only [chance, ↓reduceDIte]
            have publicField : setup.informationGraph.fieldPublic (.inr event) :=
              EventGraph.EventCode.output_public_of_actor_none
                (setup.informationGraph.nodes event) chance
            have outputs := congrFun (congrArg EventPublicObservation.store afterPublic)
              (.inr event)
            change setup.informationGraph.publicStore after.config.store (.inr event) =
              setup.informationGraph.publicStore imageAfter.config.store (.inr event) at outputs
            rw [setup.informationGraph.publicStore_of_public _ _ publicField,
              setup.informationGraph.publicStore_of_public _ _ publicField] at outputs
            change after.config.outputs event = imageAfter.config.outputs event
              at outputs
            have stores := congrArg EventPublicObservation.store beforePublic
            change setup.informationGraph.publicStore before.config.store =
              setup.informationGraph.publicStore imageBefore.config.store at stores
            have evalPublic {output : EventGraph.EventField Player L}
                (code : EventGraph.EventCode setup.informationGraph.layout output)
                (nobody : code.actor = none) :
                code.eval? (EventGraph.EventCode.actionOfActorNone code nobody)
                    before.config.store =
                  code.eval? (EventGraph.EventCode.actionOfActorNone code nobody)
                    imageBefore.config.store := by
              cases code with
              | bind owner payload => cases nobody
              | resolve owner payload binding checks => cases nobody
              | sample payload law =>
                  change law.eval? before.config.store = law.eval? imageBefore.config.store
                  rw [← law.eval?_publicStore before.config.store, stores,
                    law.eval?_publicStore imageBefore.config.store]
            rw [outputs, evalPublic (setup.informationGraph.nodes event) chance]
            cases imageAfter.config.outputs event with
            | none => rfl
            | some value =>
                cases (setup.informationGraph.nodes event).eval?
                    (EventGraph.EventCode.actionOfActorNone _ chance) imageBefore.config.store <;>
                  rfl
          · simp only [chance, ↓reduceDIte]

variable {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}

/-- Complete operational endpoint equality determines the completion factor of
any two realized native transitions, including scheduler and response rounds. -/
theorem completionMass_eq_of_operational_transitions
    {before after imageBefore imageAfter : (application setup timeouts leaks).Control}
    (joint imageJoint : Player → Option (application setup timeouts leaks).Action)
    (_realized : some after ∈ ((application setup timeouts leaks).transition
      (initialDistribution setup)
      horizon
      scheduler (some before) joint).support)
    (_imageRealized : some imageAfter ∈ ((application setup timeouts leaks).transition
      (initialDistribution
      setup)
      horizon scheduler (some imageBefore) imageJoint).support)
    (beforeOperational : operationalState setup timeouts leaks (some before) =
      operationalState setup timeouts leaks (some imageBefore))
    (afterOperational : operationalState setup timeouts leaks (some after) =
      operationalState setup timeouts leaks (some imageAfter)) :
    completionMass setup before.execution.application after.execution.application =
      completionMass setup imageBefore.execution.application imageAfter.execution.application := by
  apply completionMass_eq_of_public
  · exact congrArg (fun state : OperationalState setup timeouts leaks =>
      state.environment.application.observation) (Option.some.inj
        beforeOperational)
  · exact congrArg (fun state : OperationalState setup timeouts leaks =>
      state.environment.application.observation) (Option.some.inj
        afterOperational)

end Vegas
