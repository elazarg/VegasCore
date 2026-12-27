module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Alias.Equilibrium
public import Interaction.Alias.NormalRecall
public import Vegas.Ledger.Menu.FiniteResponses

@[expose] public section

/-! # Sequential equilibrium with private ledger response aliases

The bounded ledger menus satisfy the recall and closure premises of generic
private-alias splitting. Every normalized policy has a canonical raw policy;
one positive noise weight covers all raw responses at every information set.
Vanishing noise preserves strategy convergence and lifts consistent beliefs
with exact projection at every decision site.

The source here is the normalized ledger game. Sequential equilibrium,
projected beliefs and initialized state laws are preserved by adding private
aliases. Correspondence with the source language is a separate theorem.
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

section

/-! ## The finite ledger menus ignore private response aliases

The raw menu depends on remembered outputs, leaked packets and the ledger.
Replacing earlier responses by their normal forms therefore changes neither
the current raw menu nor its normal forms. Distinct emitted packets remain
distinct: only private submission representations with equal effects are merged.

These are the operational premises for lifting a sequential equilibrium through
private action splitting. They do not themselves prove equilibrium transport.
-/

open Interaction

variable {Player : Type} [Fintype Player] [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

theorem rawMenu_eq_of_outputs (who : Player)
    (first second : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (same : (reactiveApplication deadlines leaks).outputs first =
      (reactiveApplication deadlines leaks).outputs second) :
    (bounds.rawMenu deadlines leaks).actions who first view =
      (bounds.rawMenu deadlines leaks).actions who second view := by
  classical
  have known : ReactiveApplication.ResponseMenu.knownPackets
      (app := reactiveApplication deadlines leaks) first view =
      ReactiveApplication.ResponseMenu.knownPackets
        (app := reactiveApplication deadlines leaks) second view := by
    simp only [ReactiveApplication.ResponseMenu.knownPackets, same]
  ext response
  rw [rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem,
    ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  cases response.transmission with
  | none => rfl
  | some submission => simp only [known]

theorem rawMenu_recall (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView) :
    (bounds.rawMenu deadlines leaks).actions who
        ((reactiveNormalization deadlines leaks).logs who past) view =
      (bounds.rawMenu deadlines leaks).actions who past view :=
  bounds.rawMenu_eq_of_outputs deadlines leaks who _ _ view
    ((reactiveNormalization deadlines leaks).recall_outputs who past)

end

section

open Interaction GameTheory.Protocol GameTheory.Math.Probability Filter
open GameTheory.Protocol.InformationModel

variable {Player : Type} [Fintype Player] [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph) (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
  (initial : PMF (State graph)) (horizon : Nat)
  (builder : (reactiveApplication deadlines leaks).Builder)

def canonicalRawPolicy (who : Player)
    (source : BehavioralPolicy
      ((bounds.menu deadlines leaks).information initial horizon builder) who) :
    ((bounds.rawMenu deadlines leaks).information initial horizon builder).BehavioralPolicy who :=
  (reactiveNormalization deadlines leaks).canonicalPolicy (bounds.rawMenu deadlines leaks)
    (bounds.rawMenu_recall deadlines leaks) (bounds.rawMenu_closed deadlines leaks)
    initial horizon builder who source

/-- An SE of the complete normalized ledger menu remains an SE when every
bounded raw response alias is available. The source-language interpretation
of this ledger game is a separate obligation. -/
theorem exists_canonicalRaw_sequentialEquilibrium
    [(reactiveApplication deadlines leaks).FiniteNature initial builder]
    (source : BehavioralAssessment
      ((bounds.menu deadlines leaks).information initial horizon builder))
    (payoff : Player → (reactiveApplication deadlines leaks).ProtocolState → ℝ)
    (equilibrium : source.IsSequentialEquilibriumFor
      ((bounds.menu deadlines leaks).decisionInformationAntichain initial horizon builder)
      (fun who site => source.truncatedContinuationContext site
        (fun history => payoff who history.state) (2 * horizon + 1))) :
    ∃ target : BehavioralAssessment
        ((bounds.rawMenu deadlines leaks).information initial horizon builder),
      target.strategy = (fun who => bounds.canonicalRawPolicy deadlines leaks
        initial horizon builder who (source.strategy who)) ∧
      target.IsSequentialEquilibriumFor
        ((bounds.rawMenu deadlines leaks).decisionInformationAntichain initial horizon builder)
        (fun who site => target.truncatedContinuationContext site
          (fun history => payoff who ((reactiveNormalization deadlines leaks).state history.state))
          (2 * horizon + 1)) ∧
      (∀ who (site : InformationSite
          ((bounds.rawMenu deadlines leaks).information initial horizon builder) who),
        (target.belief who site).map
            ((reactiveNormalization deadlines leaks).informationHistory (bounds.rawMenu deadlines
              leaks)
              (bounds.rawMenu_recall deadlines leaks) initial horizon builder who site.1) =
          source.belief who ((reactiveNormalization deadlines leaks).site
            (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
              initial horizon builder who site)) ∧
      (((bounds.rawMenu deadlines leaks).information initial horizon builder).runBehavioral
          target.strategy (2 * horizon + 1)).map
            (fun history => (reactiveNormalization deadlines leaks).state history.state) =
        (((bounds.menu deadlines leaks).information initial horizon builder).runBehavioral
          source.strategy (2 * horizon + 1)).map
            GameTheory.Protocol.ExecutionProtocol.History.state :=
  (reactiveNormalization deadlines leaks).exists_canonical_sequentialEquilibrium
    (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
    (bounds.rawMenu_closed deadlines leaks) initial horizon builder source payoff equilibrium

end

end Vegas.Ledger.MessageBounds
