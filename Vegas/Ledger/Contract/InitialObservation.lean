module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract.Invariant
public import Vegas.EventGraph.Information.ObservationStep

@[expose] public section

/-! # Initial states that a player cannot tell apart

Equal graph observations of two initial configurations identify the
initial public view and the viewer's initial candidate catalogue. Foreign
initial candidate meanings remain unrelated.
-/

noncomputable section

namespace Vegas.Ledger

open GameTheory.Math.Probability Interaction EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

/-- A player's initial candidate catalogue is determined by its graph
observation, including failed initial bindings. -/
theorem State.initial_candidates_eq_of_observation (viewer : Player)
    (left right : graph.Inputs)
    (observations : graph.playerObserve viewer (Config.initial left) =
      graph.playerObserve viewer (Config.initial right)) :
    (fun slot => (State.initial left).candidates.lookup (viewer, slot)) =
      fun slot => (State.initial right).candidates.lookup (viewer, slot) := by
  funext slot
  rw [State.initial_candidate, State.initial_candidate]
  cases slot with
  | prepared serial => rfl
  | initial input =>
      have inputsEqual (visible : (graph.inputLayout input).VisibleTo viewer) :
          left input = right input := by
        have stored := store_eq_of_playerObserve_eq viewer (Config.initial left)
          (Config.initial right) observations (.inl input) visible
        exact Option.some.inj stored
      have candidateCongr (kind : EventField Player L) (x y : kind.Value)
          (same : kind.VisibleTo viewer → x = y) :
          State.candidateOfValue viewer kind x = State.candidateOfValue viewer kind y := by
        cases kind with
        | publicData payload | publication payload | privateInput _ payload => rfl
        | binding owner payload =>
            by_cases owned : owner = viewer
            · rw [same (by simp [EventField.VisibleTo, owned])]
            · simp only [State.candidateOfValue, ite_eq_right owned]
      exact candidateCongr _ _ _ inputsEqual

/-- The initial public view is determined by any player's graph observation of
the initial configuration. -/
theorem State.initial_publicView_eq_of_observation (viewer : Player)
    (left right : graph.Inputs)
    (observations : graph.playerObserve viewer (Config.initial left) =
      graph.playerObserve viewer (Config.initial right)) :
    (State.initial left).publicView = (State.initial right).publicView := by
  have publicObservation := publicObserve_eq_of_playerObserve_eq viewer
    (Config.initial left) (Config.initial right) observations
  unfold State.publicView
  congr 1

end Vegas.Ledger
