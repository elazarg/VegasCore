module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering.Inputs
public import Interaction.Trace.RoundReachability
public import Vegas.EventGraph.Relaxation.Sequential
public import Vegas.Ledger.Execution.Application
public import Vegas.Ledger.Contract.PublicState
public import Vegas.Source.Protocol.Termination

@[expose] public section

/-! # Compiled source ledger configurations

The constructors share the existing event graph and reactive application.
A dependency choice selects the graph order; a configured deadline counts from
an event's readiness. The graph in program order retains the total source order.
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

open GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The compiled event graph under a dependency choice. -/
abbrev compiledGraph (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies) : EventGraph Player L :=
  setup.dataflowGraph.withDependencies deps

/-- The roster timeout in program order: an event may stay ready for its index plus one
clock ticks. -/
abbrev rankDuration (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (event : (compiledGraph setup deps).EventId) : Nat :=
  event.val + 1

/-- Timeout durations for the compiled graph of a dependency choice. Each duration
is counted from the clock at which the event became ready
(`Ledger.State.WithinDeadline`). -/
abbrev ledgerTimeouts (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (duration : (compiledGraph setup deps).EventId → Nat) :
    EventTimeouts (compiledGraph setup deps) where
  duration := duration

@[simp] theorem ledgerTimeouts_duration (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies)
    (duration : (compiledGraph setup deps).EventId → Nat) :
    (ledgerTimeouts setup deps duration).duration = duration := rfl

/-- The timeout durations in program order, with `rankDuration`. -/
abbrev timeouts (setup : Setup (Player := Player) (L := L)) :
    EventTimeouts setup.informationGraph :=
  ledgerTimeouts setup setup.informationDependencies
    (rankDuration setup setup.informationDependencies)

section Configured

variable (setup : Setup (Player := Player) (L := L))
  (deps : setup.dataflowGraph.Dependencies)
  (duration : (compiledGraph setup deps).EventId → Nat)
  (leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket (compiledGraph setup deps)))

/-- The reactive application of a compiled graph and its timeout durations,
under an observation rule for pending packets. -/
abbrev ledgerApplication :=
  reactiveApplication (ledgerTimeouts setup deps duration) leaks

/-- The prior over initial values, compiled to initial states of the ledger
graph of a dependency choice. -/
def ledgerInitialDistribution : PMF (Ledger.State (compiledGraph setup deps)) :=
  (setup.initialDistribution.map setup.eventInputs).map Ledger.State.initial

theorem mem_ledgerInitialDistribution {setup : Setup (Player := Player) (L := L)}
    {deps : setup.dataflowGraph.Dependencies}
    {state : Ledger.State (compiledGraph setup deps)} :
    state ∈ (ledgerInitialDistribution setup deps).support ↔
      ∃ initial ∈ setup.initialDistribution.support,
        Ledger.State.initial (graph := compiledGraph setup deps)
          (setup.eventInputs initial) = state := by
  rw [ledgerInitialDistribution, PMF.map_comp, PMF.mem_support_map_iff]
  rfl

/-- Each player selects an unrestricted ledger policy; the outcome is the
configuration of the existing ledger application at the supplied horizon. -/
def ledgerGame
    (builder : (ledgerApplication setup deps duration leaks).Builder)
    (horizon : Nat) : GameTheory.GameForm Player where
  sig := { Strategy := fun _ => (ledgerApplication setup deps duration leaks).Policy
           Outcome := (compiledGraph setup deps).Config }
  play players := ((ledgerApplication setup deps duration leaks).roundsFrom
    (ledgerInitialDistribution setup deps) builder players horizon).map
      fun final => final.application.config

/-- A finitely supported prior compiles to finitely many initial states. -/
theorem ledgerInitialDistribution_support_finite [setup.FiniteInitialSupport] :
    (ledgerInitialDistribution setup deps).support.Finite := by
  simp only [ledgerInitialDistribution, PMF.support_map]
  exact (setup.initialDistribution_support_finite.image _).image _

end Configured

variable (setup : Setup (Player := Player) (L := L))

/-- The sequential compiled application with its supplied timeout durations. -/
abbrev application (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)) :=
  reactiveApplication timeouts leaks

/-- The initial law of the graph in program order. -/
abbrev initialDistribution : PMF (Ledger.State setup.informationGraph) :=
  ledgerInitialDistribution setup setup.informationDependencies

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

end Vegas
