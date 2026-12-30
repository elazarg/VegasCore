module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.PolicyAlignment
public import Vegas.Compile.Correctness.Scheduling
public import Vegas.EventGraph.Canonical.PolicyCongruence

@[expose] public section

/-! # Exact deviation backtranslation for program-order graphs

Each graph replacement is one source policy chosen before private setup.
The program-order dependencies make the complete law independent of public
scheduling; no scheduler mixture or finite-alphabet premise is required.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- At canonical configurations, one backtranslated policy preserves the full
graph law when compiled against the original opponents. -/
theorem canonical_deviation_runPolicies_distribution
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (profile : BehavioralProfile program)
    (who : Player) (replacement : (toProgramOrderGraph program).BehavioralPolicy who)
    (inputs : (toProgramOrderGraph program).Inputs) :
    let graph := toProgramOrderGraph program
    graph.runPolicies graph.canonicalScheduler
        (compileEventProfile program (Profile.update (sig := SourceProgram.gameSignature program)
          profile who (backtranslateEventPolicy program who replacement))) inputs =
      graph.runPolicies graph.canonicalScheduler
        (Profile.update (sig := graph.gameSignature)
          (compileEventProfile program profile) who replacement) inputs := by
  intro graph
  let translated := Profile.update (sig := SourceProgram.gameSignature program) profile who
    (backtranslateEventPolicy program who replacement)
  apply EventGraph.runPolicies_canonical_eq_of_reachable
  intro config reachable offset ordered event ready rank owner actor active
  rw [show compileEventProfile program translated =
      Profile.update (sig := graph.gameSignature) (compileEventProfile program profile) who
        (compileEventPolicy program who (backtranslateEventPolicy program who replacement)) from
    compileEventProfile_update program profile who _]
  by_cases same : owner = who
  · subst owner
    simp only [Profile.update_same]
    exact compileEventPolicy_backtranslate_at_prefix program who replacement
      inputs config reachable offset ordered event ready rank actor active
  · simp only [Profile.update_of_ne _ _ same]

/-- One backtranslated policy implements a canonical graph deviation exactly,
including every typed variable, original choice and the record of disqualifications. -/
theorem canonical_deviation_terminalConfig_distribution
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (profile : BehavioralProfile program)
    (who : Player) (replacement : (toProgramOrderGraph program).BehavioralPolicy who)
    (state : State L Γ) :
    ((toProgramOrderGraph program).terminalOutcomes (toProgramOrderGraph program).canonicalScheduler
      (Profile.update (sig := (toProgramOrderGraph program).gameSignature)
        (compileEventProfile program profile) who replacement) (encodeInputs state)).map
          (terminalConfig program) =
      SourceProgram.run program
        (Profile.update (sig := SourceProgram.gameSignature program) profile who
          (backtranslateEventPolicy program who replacement)) state := by
  let graph := toProgramOrderGraph program
  let translated := Profile.update (sig := SourceProgram.gameSignature program) profile who
    (backtranslateEventPolicy program who replacement)
  have kernels := canonical_deviation_runPolicies_distribution program profile who replacement
    (encodeInputs state)
  have outcomes : graph.terminalOutcomes graph.canonicalScheduler
      (compileEventProfile program translated) (encodeInputs state) =
      graph.terminalOutcomes graph.canonicalScheduler
        (Profile.update (sig := graph.gameSignature)
          (compileEventProfile program profile) who replacement) (encodeInputs state) := by
    apply pmf_map_injective (f := Subtype.val) Subtype.val_injective
    simpa only [EventGraph.terminalOutcomes_map_val, translated, graph] using kernels
  rw [← outcomes]
  exact canonical_terminalConfig_distribution program translated state

/-- Every public scheduler admits the same exact single-policy backtranslation. -/
theorem scheduled_deviation_terminalConfig_distribution
    {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames)
    (scheduler : (toProgramOrderGraph program).PublicScheduler)
    (profile : BehavioralProfile program)
    (who : Player) (replacement : (toProgramOrderGraph program).BehavioralPolicy who)
    (state : State L Γ) :
    ((toProgramOrderGraph program).terminalOutcomes scheduler
      (Profile.update (sig := (toProgramOrderGraph program).gameSignature)
        (compileEventProfile program profile) who replacement) (encodeInputs state)).map
          (terminalConfig program) =
      SourceProgram.run program
        (Profile.update (sig := SourceProgram.gameSignature program) profile who
          (backtranslateEventPolicy program who replacement)) state := by
  rw [toProgramOrderGraph_terminalOutcomes_eq program _ scheduler
    (toProgramOrderGraph program).canonicalScheduler]
  exact canonical_deviation_terminalConfig_distribution program profile who replacement state

/-- A canonical replacement has one distributed source law across arbitrary
correlated private/public initial states, with opponents unchanged. -/
theorem canonical_setup_deviation_distribution (setup : Setup (Player := Player) (L := L))
    (profile : BehavioralProfile setup.program) (who : Player)
    (replacement : setup.programOrderGraph.BehavioralPolicy who) :
    ((setup.programOrderGraph.canonicalGame
      (setup.initialDistribution.map fun initial => setup.eventInputs initial)).play
      (Profile.update (sig := setup.programOrderGraph.gameSignature)
        (compileEventProfile setup.program profile) who replacement)).map
          (terminalConfig setup.program) =
      setup.run (Profile.update (sig := SourceProgram.gameSignature setup.program) profile who
        (backtranslateEventPolicy setup.program who replacement)) := by
  unfold EventGraph.canonicalGame EventGraph.gameForm Setup.run
  simp only [PMF.map_bind, PMF.bind_map]
  apply bind_congr_on_support _
  intro initial _
  exact canonical_deviation_terminalConfig_distribution setup.program profile who replacement
    initial

/-- Exact distributed deviation backtranslation for every public scheduler.
The source policy is independent of the sampled initial state; no mixture,
finite-history, finite-payload or finite-initial-law premise occurs. -/
theorem scheduled_setup_deviation_distribution (setup : Setup (Player := Player) (L := L))
    (scheduler : setup.programOrderGraph.PublicScheduler) (profile : BehavioralProfile
    setup.program) (who : Player) (replacement : setup.programOrderGraph.BehavioralPolicy who) :
    (setup.initialDistribution.bind fun initial =>
      (setup.programOrderGraph.terminalOutcomes scheduler
        (Profile.update (sig := setup.programOrderGraph.gameSignature)
          (compileEventProfile setup.program profile) who replacement)
        (setup.eventInputs initial)).map (terminalConfig setup.program)) =
      setup.run (Profile.update (sig := SourceProgram.gameSignature setup.program) profile who
        (backtranslateEventPolicy setup.program who replacement)) := by
  unfold Setup.run
  apply bind_congr_on_support _
  intro initial _
  exact scheduled_deviation_terminalConfig_distribution setup.program scheduler profile who
    replacement
    initial

/-- Finite source binding alphabets give finite graph action types. -/
theorem toProgramOrderGraph_finiteActions {Γ : SourceCtx Player L} {openNames : Finset VarId}
    (program : SourceProgram Player L Γ openNames) (finite : program.FiniteBindingTypes) :
    (toProgramOrderGraph program).FiniteActions := fun event =>
  outputLayout_action_finite program finite event

end Vegas
