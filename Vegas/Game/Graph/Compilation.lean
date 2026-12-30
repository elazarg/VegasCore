module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Deviation
public import Vegas.Game.Graph.Scheduling
public import Vegas.Game.Program.ProtocolNash
public import GameTheory.Compilation.MixtureSimulationComposition
public import GameTheory.Compilation.Nash

@[expose] public section

/-! # Strategic correctness of source-to-graph compilation

The program-order graph preserves program order under every public scheduler.
Compilation preserves complete public outcomes, and each graph deviation is
represented by one source policy fixed before private setup is sampled.
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]

/-- The public source result of a completed play. -/
def eventPublicOutcome (setup : Setup (Player := Player) (L := L))
    (outcome : setup.programOrderGraph.gameSignature.Outcome) : PublicOutcome setup.program :=
  publicOutcome setup.program (terminalConfig setup.program outcome)

/-- Canonical compilation preserves every observation of the whole terminal configuration,
including private inputs. A graph deviation still backtranslates before the draw. -/
def canonicalObservedEventSimulation {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (read : Config Player L setup.program.terminalCtx → Observation) :
    GameForm.MixtureSimulationOn (setup.observedGameForm read) setup.canonicalEventGame id
      (read ∘ terminalConfig setup.program) (fun _ _ => True) where
  compileStrategy := compileEventPolicy setup.program
  honest_law profile := by
    have same := congrArg (PMF.map read) (canonical_setup_distribution setup profile)
    rw [PMF.map_comp] at same
    exact same.trans (PMF.map_id _).symm
  compiled_considered _ _ := trivial
  deviation_mixture profile who replacement _ := by
    refine ⟨PMF.pure (backtranslateEventPolicy setup.program who replacement), ?_⟩
    rw [PMF.pure_bind]
    have same := congrArg (PMF.map read)
      (canonical_setup_deviation_distribution setup profile who replacement)
    rw [PMF.map_comp] at same
    exact same.trans (PMF.map_id _).symm

/-- Every compiled event game has finitely supported outcome laws under finite
fresh-binding alphabets and a finitely supported initial law. -/
theorem eventGame_play_support_finite (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler) (profile :
      setup.programOrderGraph.BehavioralProfile) :
    ((setup.eventGame scheduler).play profile).support.Finite :=
  setup.programOrderGraph.gameForm_play_support_finite _
    (by rw [PMF.support_map]; exact setup.initialDistribution_support_finite.image _) scheduler _
    ((toProgramOrderGraph_finiteActions setup.program finite).profileFiniteSupport _)

/-- A fixed profile translation covers the chosen public scheduler and
reproduces any report of the final configuration. -/
def observedEventSimulation {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (read : Config Player L setup.program.terminalCtx → Observation) :
    GameForm.MixtureSimulationOn (setup.observedGameForm read) (setup.eventGame scheduler) id
      (read ∘ terminalConfig setup.program) (fun _ _ => True) :=
  (setup.canonicalObservedEventSimulation read).trans
    (setup.eventSchedulingSimulationOn scheduler (read ∘ terminalConfig setup.program))
    (fun _ _ => trivial)

/-- Every source ε-Nash equilibrium has the same observed law at the exact
compiled profile, with unchanged incentive tolerance. -/
theorem observedEventGame_preserves {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (read : Config Player L setup.program.terminalCtx → Observation)
    (utility : Observation → Player → ℝ) (ε : ℝ) :
    ((setup.observedGameForm read).nashProblem utility ε PMF.pure).Preserves
      ((setup.eventGame scheduler).nashProblem
        (utility ∘ read ∘ terminalConfig setup.program) ε
        (PMF.pure ∘ read ∘ terminalConfig setup.program))
      (fun a b => b = compileEventProfile setup.program a) := by
  exact ((setup.observedEventSimulation scheduler read).preserves_iff utility ε
    (fun _ _ => trivial)).mpr fun _ _ _ _ => hasExpectation_of_payoffIntegrable
      (payoffIntegrable_of_finite_support _ _ (setup.eventGame_play_support_finite finite
        scheduler _))

/-- Public scheduling preserves and reflects Nash even for payoff functions that read private
components of the terminal configuration. The scheduler and strategies retain their own views. -/
theorem observedEventGame_isεNash_iff {Observation : Type}
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (read : Config Player L setup.program.terminalCtx → Observation)
    (utility : Observation → Player → ℝ) (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (read (terminalConfig setup.program outcome)) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash (setup.observedGameForm read) utility ε profile := by
  let edge := setup.observedEventSimulation scheduler read
  exact (edge.isεNash_compileProfile_iff utility ε profile (fun _ _ => trivial)).trans
    (and_iff_left fun _ _ => hasExpectation_of_payoffIntegrable
      (payoffIntegrable_of_finite_support _ _ (setup.eventGame_play_support_finite finite
        scheduler _)))

/-- Same-error Nash preservation and reflection at compiled source profiles
for every real-valued utility of the public source result. -/
theorem eventGame_approximate_nash_iff
    (setup : Setup (Player := Player) (L := L))
    (finite : setup.program.FiniteBindingTypes) [setup.FiniteInitialSupport]
    (scheduler : setup.programOrderGraph.PublicScheduler)
    (utility : PublicOutcome setup.program → Player → ℝ)
    (ε : ℝ) (profile : BehavioralProfile setup.program) :
    IsεNash (setup.eventGame scheduler)
        (fun outcome who => utility (setup.eventPublicOutcome outcome) who)
        ε (compileEventProfile setup.program profile) ↔
      IsεNash setup.gameForm utility ε profile :=
  setup.observedEventGame_isεNash_iff finite scheduler (publicOutcome setup.program)
    utility ε profile

end Vegas.SourceProgram.Setup
