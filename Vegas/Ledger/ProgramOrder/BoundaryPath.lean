module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.ProgramOrder.Prefix
public import GameTheoryExtensions.Math.Probability.ObservedPath

@[expose] public section

/-! # Joint observations at successive ledger stops -/

noncomputable section

namespace Vegas.Ledger

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph.sequentialize)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph.sequentialize))

local notation "app" => reactiveApplication deadlines leaks

/-- Sample one initialized ledger run, reading its graph configuration at each event rank. -/
def boundaryPath {Obs : Type*} (builder : (app).Builder) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon count : Nat)
    (read : Nat → graph.sequentialize.Config → Obs) : PMF (List Obs) :=
  (ledgerPrefix deadlines leaks builder players inputs horizon 0).bind
    (observedPath (boundaryStep deadlines leaks builder players horizon)
      (fun i execution => read i (Config.rankPrefix i execution.application.config)) 0 count)

/-- The complete graph configuration retains all observations made on the same
ledger run, including ranks passed in one automatic drain. -/
theorem boundaryPath_eq_map {Obs : Type*} (builder : (app).Builder)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs)
    (horizon count : Nat) (bounded : count ≤ graph.order.eventCount)
    (read : Nat → graph.sequentialize.Config → Obs)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder) :
    boundaryPath deadlines leaks builder players inputs horizon count read =
      (((app).roundsFrom (inputs.map State.initial) builder players horizon).map
        (fun final => final.application.config)).map fun config =>
          (List.range' 0 (count + 1)).map fun i => read i (Config.rankPrefix i config) := by
  let stop := ledgerPrefix deadlines leaks builder players inputs horizon
  let step := boundaryStep deadlines leaks builder players horizon
  let finish := (app).runToHorizon builder players horizon
  let observe := fun i (s : (app).Execution) => read i (Config.rankPrefix i s.application.config)
  rw [boundaryPath, ← ledgerPrefix_bind_runToHorizon deadlines leaks builder players inputs
    horizon 0, PMF.map_comp, PMF.map_bind]
  apply bind_congr_on_support _
  intro initial reached
  apply observedPath_eq_map step observe (fun _ => finish) observe
    (fun i s => s ∈ (stop i).support) count _ _ _ 0 count (by omega) _ reached
  · intro i _ s hs t ht
    exact (PMF.mem_support_bind_iff ..).2 ⟨s, hs, ht⟩
  · intro i hi s _
    simp only [step, boundaryStep, dite_eq_left (lt_of_lt_of_le hi bounded), finish]
    exact (app).runToHorizon_eq_runUntilHorizon_bind builder players _ horizon s
  · intro i hi s hs t ht
    exact congrArg (read i) (ledgerPrefix_rankPrefix_eq_runToHorizon deadlines leaks builder
      players inputs horizon completes i (hi.trans bounded) s hs t ht).symm

/-- Projecting the terminal configuration to one rank gives the actual stopped marginal. -/
theorem ledgerPrefix_config_marginal (builder : (app).Builder)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs)
    (horizon rank : Nat) (bounded : rank ≤ graph.order.eventCount)
    (completes : CompletesPlay deadlines leaks (inputs.map State.initial) horizon builder) :
    (ledgerPrefix deadlines leaks builder players inputs horizon rank).map
        (fun s => Config.rankPrefix rank s.application.config) =
      (((app).roundsFrom (inputs.map State.initial) builder players horizon).map
        (fun s => s.application.config)).map (Config.rankPrefix rank) := by
  rw [← ledgerPrefix_bind_runToHorizon deadlines leaks builder players inputs horizon rank,
    PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
  apply bind_congr_on_support _
  intro s hs
  simp only [Function.comp_def]
  rw [map_congr_on_support _ (g := fun _ => Config.rankPrefix rank s.application.config)
    (fun t ht => (ledgerPrefix_rankPrefix_eq_runToHorizon deadlines leaks builder players
      inputs horizon completes rank bounded s hs t ht).symm), pmf_map_fun_const]

end Vegas.Ledger
