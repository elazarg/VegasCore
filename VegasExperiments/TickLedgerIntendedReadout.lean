module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerReadout
public import Vegas.Game.PrefixClientOutcomeDistribution

@[expose] public section

/-! # The intended source law of the tick compiler's canonical reference -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] [Finite Player]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))

/-- The graph policy used by the tick compiler has exactly the intended
typed readout law on the canonical graph. The initialized source prior
can have arbitrary joint support. -/
theorem sourceClients_canonical_spec (formed : setup.WellFormed)
    (intended : Profile setup.intendedModel.behavioralSignature) :
    let initial := serviceInitialDistribution setup setup.informationDependencies
    let reference := sourceClients setup intended
    (initial.bind (fun app => graphReadoutLaw setup reference app.config) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun history => setup.protocolReadout history.state)) ∧
    ∀ app ∈ initial.support, CleanContinuation reference app.config := by
  classical
  let deps := setup.informationDependencies
  let graph := setup.informationGraph
  let admission := CommitmentInterface.forfeiture setup.program
  let initial := serviceInitialDistribution setup deps
  let source := setup.intendedSourceProfile admission intended
  let target := setup.disclosingSourceProfile source
  let policy := setup.decodeBehavioralProfile admission target
  let ordinary := compilePrescribedProfile setup.program deps policy
  let reference := effectiveOpening ordinary
  have agrees := setup.disclosingSourceProfile_extends intended source
    (setup.intendedSourceProfile_extends admission intended)
  have discloses := setup.disclosingSourceProfile_disclosing source
  have infoRelaxed : graph.RevealRelaxedOrdered :=
    setup.dataflowGraph.sequentialize_barrierOrdered.revealRelaxedOrdered
  have referenceEq : reference = sourceClients setup intended := by
    dsimp only [reference, ordinary, policy, target, sourceClients]
    rw [setup.decodeBehavioralProfile_disclosingSourceProfile,
      effectiveOpening_compilePrescribedProfile_forceDisclose]
  have twins : ErasureTwins reference ordinary :=
    erasureTwins_effectiveOpening_honest ordinary
      (compilePrescribedProfile_publication setup.program deps policy discloses)
  let run (profile : graph.BehavioralProfile) :=
    initial.bind (fun app => canonicalContinuation profile app.config)
  have compare {Result : Type} (observe : graph.Config → Result)
      (invariant : ∀ cfg, observe cfg.erase = observe cfg) :
      (run reference).map observe = (run ordinary).map observe := by
    simp only [run, PMF.map_bind]
    apply bind_congr_on_support _
    intro app _
    exact twins.runPlan_map_of_erase_invariant graph.canonicalScheduler observe invariant
      _ app.config
  let play := (graph.gameForm (setup.graphInputs deps) graph.canonicalScheduler).play ordinary
  have project {Result : Type} (observe : graph.Config → Result) :
      play.map (fun final => observe final.1) = (run ordinary).map observe := by
    rw [show (run ordinary).map observe = _ from PMF.map_bind _ _ _]
    exact service_play_outcomeDistribution setup deps ordinary observe
  have cleanGraph (outcome : graph.gameSignature.Outcome) (reached : outcome ∈ play.support) :
      outcome.1.defaulted = ∅ := by
    have clean := (setup.compileIntendedExtension_clean deps infoRelaxed formed intended
      target agrees discloses graph.canonicalScheduler outcome reached).1
    change (rankedConfig (graph := graph) outcome.1 outcome.2).defaulted = ∅ at clean
    rwa [defaulted_rankedConfig] at clean
  have cleanReference : (run reference).map EventGraph.Config.defaulted = PMF.pure ∅ := by
    rw [compare EventGraph.Config.defaulted EventGraph.Config.erase_defaulted,
      ← project EventGraph.Config.defaulted]
    exact (map_congr_on_support _ cleanGraph).trans (PMF.map_const _ _)
  let read (cfg : graph.Config) : Option (Config Player L setup.program.terminalCtx) :=
    if done : cfg.cut.Terminal then some (setup.graphReadout deps ⟨cfg, done⟩) else none
  let erasedRead (cfg : graph.Config) := read cfg.erase
  have readClean (cfg : graph.Config) (clear : cfg.defaulted = ∅) : read cfg = erasedRead cfg := by
    change read cfg = read cfg.erase
    rw [cfg.erase_eq_of_defaulted_empty clear]
  have typedLaw := congrArg (PMF.map Prod.fst)
    (setup.compileIntendedExtension_distribution deps infoRelaxed formed (fun _ => ())
      (fun _ _ => 0) (fun _ => 0) intended target agrees discloses graph.canonicalScheduler)
  simp only [PMF.map_comp, Function.comp_def] at typedLaw
  have allClean (app : EventGraphRuntime.State graph) (started : app ∈ initial.support) :
      CleanContinuation (sourceClients setup intended) app.config := by
    rw [← referenceEq]
    intro final reached
    have observed : final.defaulted ∈ ((run reference).map EventGraph.Config.defaulted).support :=
      (PMF.mem_support_map_iff _ _ _).mpr ⟨final,
        (PMF.mem_support_bind_iff _ _ _).mpr ⟨app, started, reached⟩, rfl⟩
    rwa [cleanReference, PMF.mem_support_pure_iff] at observed
  refine ⟨?_, allClean⟩
  change initial.bind
    (fun app => graphReadoutLaw setup (sourceClients setup intended) app.config) = _
  rw [← referenceEq]
  change initial.bind (fun app => (canonicalContinuation reference app.config).map read) = _
  rw [← PMF.map_bind]
  calc
    (run reference).map read = (run reference).map erasedRead := by
      apply map_congr_on_support _
      intro cfg supported
      apply readClean
      have observed : cfg.defaulted ∈ ((run reference).map EventGraph.Config.defaulted).support :=
        (PMF.mem_support_map_iff _ _ _).mpr ⟨cfg, supported, rfl⟩
      rw [cleanReference, PMF.mem_support_pure_iff] at observed
      exact observed
    _ = (run ordinary).map erasedRead :=
      compare erasedRead (fun cfg => congrArg read cfg.erase_erase)
    _ = play.map (fun outcome => some (setup.graphReadout deps outcome)) := by
      rw [← project erasedRead]
      apply map_congr_on_support _
      intro outcome reached
      rw [← readClean outcome.1 (cleanGraph outcome reached)]
      simp only [read, dite_eq_left outcome.2]
      rfl
    _ = _ := typedLaw

end VegasExperiments.TickLedgerCompiler
