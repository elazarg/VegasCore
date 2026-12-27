module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Graph.Compilation
public import VegasTests.SourceSetup
public import VegasTests.SourceSemantics
public import GameTheoryExtensions.Math.Probability.Uniform

@[expose] public section

/-! # Full-source asynchronous strategic regression instances

These instances keep private setup inside the game and exercise heterogeneous
payloads, initial commitments, deferred guards, and conditional chance.
-/

namespace VegasTests.EventStrategies

open Vegas GameTheory GameTheory.Math.Probability

noncomputable section

instance : SourceSetup.fairSetup.FiniteInitialSupport := by
  constructor
  refine Set.Finite.subset (Set.Finite.union ?_ ?_)
    (support_mix_subset (1 / 2) (by norm_num) (by norm_num) _ _) <;> simp

theorem fair_finiteBindingTypes : SourceSetup.fairSetup.program.FiniteBindingTypes :=
  ⟨inferInstanceAs (Finite Bool), trivial⟩

/-- One deviation mixture serves both private worlds of the guessing game. -/
example (scheduler : SourceSetup.fairSetup.informationGraph.PublicScheduler)
    (chosen : Bool) (who : SourceSetup.Player)
    (replacement : SourceSetup.fairSetup.informationGraph.BehavioralPolicy who) :
    ∃ mixture : PMF
        (SourceProgram.BehavioralPolicy who SourceSetup.fairSetup.program),
      ((SourceSetup.fairSetup.eventGame scheduler).play
        (Profile.update (sig := SourceSetup.fairSetup.informationGraph.gameSignature)
          (compileEventProfile SourceSetup.fairSetup.program
            (SourceSetup.profile chosen)) who replacement)).map
              (terminalConfig SourceSetup.fairSetup.program) =
        mixture.bind fun alternative =>
          SourceSetup.fairSetup.run
            (Profile.update
              (sig := SourceProgram.gameSignature SourceSetup.fairSetup.program)
              (SourceSetup.profile chosen) who alternative) := by
  have law := scheduled_setup_deviation_distribution SourceSetup.fairSetup
    scheduler (SourceSetup.profile chosen) who replacement
  exact ⟨PMF.pure (backtranslateEventPolicy SourceSetup.fairSetup.program who replacement), by
    simpa only [SourceProgram.Setup.eventGame, EventGraph.gameForm,
      PMF.map_bind, PMF.bind_map, PMF.pure_bind, Function.comp_def] using law⟩

abbrev mixedSetup := SourceSemantics.mixedSetup

instance : mixedSetup.FiniteInitialSupport := ⟨by simp [mixedSetup, SourceSemantics.mixedSetup]⟩

/-- The strategic theorem does not require sample-free code, homogeneous
payloads, universally accepting guards, or commitments created during play. -/
example (scheduler : mixedSetup.informationGraph.PublicScheduler)
    (utility : SourceProgram.PublicOutcome mixedSetup.program → SourceSemantics.Player → ℝ)
    (ε : ℝ) (profile : SourceProgram.BehavioralProfile mixedSetup.program) :
    IsεNash (mixedSetup.eventGame scheduler)
        (fun outcome who => utility (SourceProgram.publicOutcome mixedSetup.program
          (terminalConfig mixedSetup.program outcome)) who)
        ε (compileEventProfile mixedSetup.program profile) ↔
      IsεNash mixedSetup.gameForm utility ε profile :=
  mixedSetup.eventGame_approximate_nash_iff ⟨inferInstanceAs (Finite (Option Bool)), trivial⟩
    scheduler utility ε profile

end
end VegasTests.EventStrategies
