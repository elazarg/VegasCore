module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.Setup
public import Vegas.Ledger.Periodic.Completion

@[expose] public section

/-! # The periodic ledger for Odds–Evens

The source-ordered game uses the shared two-player ledger with six-tick
relative deadlines, no pending delivery and its original initial law.
-/

noncomputable section

namespace Vegas.Examples.OddsEvensLedger

open SourceProgram Ledger Interaction GameTheory.Math.Probability

def leaks : MessageNetwork.LeakRule OddsEvens.Player
    (EnvelopeContent OddsEvens.compiled) := fun _ _ => PMF.pure ∅

def deadlines : EventDeadlines OddsEvens.compiled :=
  Periodic.deadlines OddsEvens.compiled

abbrev app := reactiveApplication deadlines leaks

def initial : PMF app.State := Vegas.initialDistribution OddsEvens.setup

abbrev horizon := Periodic.horizon

def builder : app.Builder :=
  Periodic.builder OddsEvens.compiled (Equiv.refl Bool) leaks

instance : leaks.FiniteSupport where
  support_finite _ _ := by simp [leaks]

instance : app.FiniteNature initial builder where
  toFiniteEnvironment := inferInstance
  initial_finite := ledgerInitialDistribution_support_finite OddsEvens.setup
    OddsEvens.setup.programOrderDependencies
  builder_finite _ _ := by
    rw [builder, Periodic.builder, PMF.support_pure]
    exact Set.finite_singleton _

/-- The concrete builder meets the actual raw-history timeliness conditions. -/
theorem timely :
    TimelyBuilder deadlines leaks initial horizon builder (fun _ => 3) (fun _ => 2) := by
  have kept := Periodic.timely (graph := OddsEvens.compiled)
    (roster := Equiv.refl Bool) (leaks := leaks)
    (inputLaw := OddsEvens.setup.initialDistribution.map OddsEvens.setup.eventInputs)
    (by decide) (by intro event; fin_cases event <;> rfl)
  simpa only [deadlines, initial, builder, Periodic.initial, Vegas.initialDistribution,
    ledgerInitialDistribution, PMF.map_comp, Function.comp_def] using kept

end Vegas.Examples.OddsEvensLedger
