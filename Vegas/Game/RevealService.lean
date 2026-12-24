module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphInputs
public import Interaction.ReactiveRoundReachability
public import Vegas.EventGraph.Sequential
public import Vegas.Pending.ReactiveRuntime
public import Vegas.Pending.EventPublicState
public import Vegas.Source.ProtocolTermination

@[expose] public section

/-! # Compiled source service configurations

The constructors share the existing event graph and reactive application.
A dependency choice selects the graph order; a configured deadline counts from
an event's readiness. The default graph retains the total source order.
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

theorem eventCount_eq_instructionCount {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) : eventCount program = instructionCount program := by
  induction program with
  | ret payoffs => rfl
  | sample name fresh law next ih => exact congrArg Nat.succ ih
  | commit name owner fresh guard next ih => exact congrArg Nat.succ ih
  | reveal published owner name fresh source unresolved next ih => exact congrArg Nat.succ ih

end Vegas

namespace Vegas

open SourceProgram

open GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The compiled event graph under a dependency choice. -/
abbrev serviceGraph (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) : EventGraph Player L :=
  setup.dataflowGraph.withDependencies deps

/-- The default roster timeout: an event may stay ready for its index plus one
clock ticks. -/
abbrev rankDuration (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (event : (serviceGraph setup deps).EventId) : Nat :=
  event.val + 1

/-- Timeout durations for the service graph of a dependency choice. Each duration
is counted from the clock at which the event became ready
(`EventGraphRuntime.State.WithinDeadline`). -/
abbrev serviceTimeouts (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (duration : (serviceGraph setup deps).EventId → Nat) :
    EventTimeouts (serviceGraph setup deps) where
  duration := duration

@[simp] theorem serviceTimeouts_duration (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (duration : (serviceGraph setup deps).EventId → Nat) :
    (serviceTimeouts setup deps duration).duration = duration := rfl

/-- The default service timeout durations: the sequential graph with `rankDuration`. -/
abbrev timeouts (setup : Setup (Player := Player) (L := L)) :
    EventTimeouts setup.informationGraph :=
  serviceTimeouts setup setup.informationDependencies
    (rankDuration setup setup.informationDependencies)

/-- In the sequentialized graph a ready event is the only ready event, so each
player either has it as its turn or is idle. -/
theorem soleReady_of_ready (setup : Setup (Player := Player) (L := L))
    (state : EventGraphRuntime.State setup.informationGraph)
    {event : setup.informationGraph.EventId}
    (ready : state.config.cut.Ready event) : state.publicView.SoleReady event :=
  ⟨(state.publicView_eventReady event).mpr ready, fun other otherReady =>
    setup.informationGraph.sequentialize_ready_unique state.config.cut
      ((state.publicView_eventReady other).mp otherReady) ready⟩

/-- A ready event is its actor's turn. -/
theorem ownTurn?_of_ready (setup : Setup (Player := Player) (L := L))
    (state : EventGraphRuntime.State setup.informationGraph)
    {event : setup.informationGraph.EventId}
    (ready : state.config.cut.Ready event) {who : Player}
    (owned : setup.informationGraph.actor? event = some who) :
    state.publicView.ownTurn? who = some event :=
  state.publicView.ownTurn?_of_ownTurn who event
    ((soleReady_of_ready setup state ready).ownTurn owned)

section Configured

variable (setup : Setup (Player := Player) (L := L))
  (deps : setup.dataflowGraph.Dependencies)
  (duration : (serviceGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket (serviceGraph setup deps)))

/-- The reactive application of a service graph and its timeout durations,
under an observation rule for pending packets. -/
abbrev serviceApplication :=
  (reactiveApplication (serviceTimeouts setup deps duration)) leaks

/-- The prior over initial values, compiled to initial states of the service
graph of a dependency choice. -/
def serviceInitialDistribution : PMF (EventGraphRuntime.State (serviceGraph setup deps)) :=
  setup.initialDistribution.map (fun initial => EventGraphRuntime.State.initial
    (setup.eventInputs initial))

/-- Each player selects an unrestricted native policy; the outcome is the
configuration of the existing service application at the supplied horizon. -/
def serviceGame
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (horizon : Nat) : GameTheory.GameForm Player where
  sig := { Strategy := fun _ => (serviceApplication setup deps duration leaks).Policy
           Outcome := (serviceGraph setup deps).Config }
  play players := ((serviceApplication setup deps duration leaks).roundsFrom
    (serviceInitialDistribution setup deps) scheduler players horizon).map
      fun final => final.application.config


/-- A finitely supported prior compiles to finitely many initial states. -/
theorem serviceInitialDistribution_support_finite [setup.FiniteInitialSupport] :
    (serviceInitialDistribution setup deps).support.Finite := by
  rw [serviceInitialDistribution, PMF.support_map]
  exact setup.initialDistribution_support_finite.image _

end Configured

variable (setup : Setup (Player := Player) (L := L))

/-- The sequential compiled application with its supplied timeout durations. -/
abbrev application (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)) :=
  (reactiveApplication timeouts) leaks

/-- The initial law of the default sequential graph. -/
abbrev initialDistribution : PMF (EventGraphRuntime.State setup.informationGraph) :=
  serviceInitialDistribution setup setup.informationDependencies

variable {setup}

/-- Setup draws are determined by their encoded inputs. -/
theorem eventInputs_injective :
    Function.Injective (setup.eventInputs (Player := Player) (L := L)) := by
  intro first second same
  funext name kind source
  have firstValue := encodeInputs_get first source
  have secondValue := encodeInputs_get second source
  change cast _ (setup.eventInputs first (inputId source)) = _ at firstValue
  change cast _ (setup.eventInputs second (inputId source)) = _ at secondValue
  rw [same, secondValue] at firstValue
  change cellValue (second name kind source) = cellValue (first name kind source) at firstValue
  cases kind <;> exact firstValue.symm

/-- The mass of the initial state of a draw is the mass of the draw. -/
theorem initialDistribution_initial (draw : State L setup.context) :
    initialDistribution setup (EventGraphRuntime.State.initial (graph := setup.informationGraph)
        (setup.eventInputs draw)) =
      setup.initialDistribution draw := by
  have injective : Function.Injective fun draw : State L setup.context =>
      EventGraphRuntime.State.initial (graph := setup.informationGraph) (setup.eventInputs draw) :=
        by
    intro first second same
    apply eventInputs_injective
    exact congrArg (fun state : EventGraphRuntime.State setup.informationGraph =>
      state.config.inputs)
      same
  exact GameTheory.Math.Probability.pmf_map_apply_of_injective setup.initialDistribution injective
    draw

/-- A state of the initial law's support is the initial state of its inputs. -/
theorem eq_initial_of_mem_support {state : EventGraphRuntime.State setup.informationGraph}
    (member : state ∈ (initialDistribution setup).support) :
    ∃ draw ∈ setup.initialDistribution.support,
      state = EventGraphRuntime.State.initial (graph := setup.informationGraph) (setup.eventInputs
        draw) := by
  rw [initialDistribution, serviceInitialDistribution, PMF.support_map] at member
  obtain ⟨draw, drawMember, rfl⟩ := member
  exact ⟨draw, drawMember, rfl⟩

end Vegas
