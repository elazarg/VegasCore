module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.ProgramOrder.Prefix
public import GameTheoryExtensions.Math.Probability.ObservedPath

@[expose] public section

/-! # Joint observations at successive ledger stops -/

noncomputable section

namespace Vegas.EventGraphRuntime

open EventGraph Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}
  (timeouts : EventTimeouts graph.sequentialize)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph.sequentialize))

local notation "app" => reactiveApplication timeouts leaks

/-- Sample one initialized ledger run, reading its graph configuration at each event rank. -/
def boundaryPath {Obs : Type*} (scheduler : (app).Scheduler) (players : Player → (app).Policy)
    (inputs : PMF graph.sequentialize.Inputs) (horizon count : Nat)
    (read : Nat → graph.sequentialize.Config → Obs) : PMF (List Obs) :=
  (physicalPrefix timeouts leaks scheduler players inputs horizon 0).bind
    (observedPath (boundaryStep timeouts leaks scheduler players horizon)
      (fun i execution => read i (Config.rankPrefix i execution.application.config)) 0 count)

/-- The complete graph configuration retains all observations made on the same
ledger run, including ranks passed in one automatic drain. -/
theorem boundaryPath_eq_map {Obs : Type*} (scheduler : (app).Scheduler)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs)
    (horizon count : Nat) (bounded : count ≤ graph.order.eventCount)
    (read : Nat → graph.sequentialize.Config → Obs)
    (completes : CompletesPlay timeouts leaks (inputs.map State.initial) horizon scheduler) :
    boundaryPath timeouts leaks scheduler players inputs horizon count read =
      (((app).roundsFrom (inputs.map State.initial) scheduler players horizon).map
        (fun final => final.application.config)).map fun config =>
          (List.range' 0 (count + 1)).map fun i => read i (Config.rankPrefix i config) := by
  let stop := physicalPrefix timeouts leaks scheduler players inputs horizon
  let step := boundaryStep timeouts leaks scheduler players horizon
  let finish := (app).runToHorizon scheduler players horizon
  let observe := fun i (s : (app).Execution) => read i (Config.rankPrefix i s.application.config)
  rw [boundaryPath, ← physicalPrefix_bind_runToHorizon timeouts leaks scheduler players inputs
    horizon 0, PMF.map_comp, PMF.map_bind]
  apply bind_congr_on_support _
  intro initial reached
  apply observedPath_eq_map step observe (fun _ => finish) observe
    (fun i s => s ∈ (stop i).support) count _ _ _ 0 count (by omega) _ reached
  · intro i _ s hs t ht
    exact (PMF.mem_support_bind_iff ..).2 ⟨s, hs, ht⟩
  · intro i hi s _
    simp only [step, boundaryStep, dite_eq_left (lt_of_lt_of_le hi bounded), finish]
    exact (app).runToHorizon_eq_runUntilHorizon_bind scheduler players _ horizon s
  · intro i hi s hs t ht
    exact congrArg (read i) (physicalPrefix_rankPrefix_eq_runToHorizon timeouts leaks scheduler
      players inputs horizon completes i (hi.trans bounded) s hs t ht).symm

/-- Projecting the terminal configuration to one rank gives the actual stopped marginal. -/
theorem physicalPrefix_config_marginal (scheduler : (app).Scheduler)
    (players : Player → (app).Policy) (inputs : PMF graph.sequentialize.Inputs)
    (horizon rank : Nat) (bounded : rank ≤ graph.order.eventCount)
    (completes : CompletesPlay timeouts leaks (inputs.map State.initial) horizon scheduler) :
    (physicalPrefix timeouts leaks scheduler players inputs horizon rank).map
        (fun s => Config.rankPrefix rank s.application.config) =
      (((app).roundsFrom (inputs.map State.initial) scheduler players horizon).map
        (fun s => s.application.config)).map (Config.rankPrefix rank) := by
  rw [← physicalPrefix_bind_runToHorizon timeouts leaks scheduler players inputs horizon rank,
    PMF.map_comp, PMF.map_bind, ← PMF.bind_pure_comp]
  apply bind_congr_on_support _
  intro s hs
  simp only [Function.comp_def]
  rw [map_congr_on_support _ (g := fun _ => Config.rankPrefix rank s.application.config)
    (fun t ht => (physicalPrefix_rankPrefix_eq_runToHorizon timeouts leaks scheduler players
      inputs horizon completes rank bounded s hs t ht).symm), pmf_map_fun_const]

end Vegas.EventGraphRuntime
