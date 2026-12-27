module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseMenu
public import GameTheoryExtensions.Analysis.Protocol.Perturbation
public import GameTheoryExtensions.Math.Probability.Uniform
public import GameTheory.Math.Probability.FiniteUniform

@[expose] public section

open GameTheory.Math.Probability

/-! # Finite assessments for explicitly bounded response menus

Finite local response menus and a builder horizon suffice for finite legal
histories. The application state, observations and builder command carriers
need not be finite: nature uses finite-support laws, and the transition bound
limits their iterations. The Bayes beliefs use the same ledger histories,
private observations and remaining clock as the unrestricted ledger.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

instance finite_choice (who : Principal) (info : app.Info) :
    Finite ((menu.information initial horizon builder).Choice who info) := by
  classical
  change Finite {choice // choice ∈ (menu.information initial horizon builder).menu who info}
  cases info with
  | none => exact Set.finite_singleton none
  | some data =>
      have finite := ((menu.actions who data.1 data.2).finite_toSet).image Option.some
      exact finite.subset (by rintro choice ⟨action, member, rfl⟩; exact ⟨action, member, rfl⟩)

instance nonempty_choice (who : Principal) (info : app.Info) :
    Nonempty ((menu.information initial horizon builder).Choice who info) := by
  cases info with
  | none => exact ⟨⟨none, rfl⟩⟩
  | some data =>
      obtain ⟨action, member⟩ := menu.nonempty who data.1 data.2
      exact ⟨⟨some action, action, member, rfl⟩⟩

def uniformPolicy (who : Principal) :
    (menu.information initial horizon builder).BehavioralPolicy who := fun info => by
  let := Fintype.ofFinite ((menu.information initial horizon builder).Choice who info)
  exact (uniformLaw _)

def uniformAssessment : (menu.information initial horizon builder).BehavioralAssessment :=
  InformationModel.BehavioralAssessment.ofStrategy (menu.uniformPolicy initial horizon builder)

theorem uniform_fullyMixed : (menu.uniformAssessment initial horizon builder).IsFullyMixed := by
  intro who site choice
  let := Fintype.ofFinite ((menu.information initial horizon builder).Choice who site.1)
  exact mem_support_uniformLaw choice

instance finite_history [Finite Principal] [app.FiniteNature initial builder] :
    Finite (menu.protocol initial horizon builder).History :=
  (menu.uniform_fullyMixed initial horizon builder).finite_history
    (menu.bounded initial horizon builder) (fun _ _ => Set.toFinite _)
    (fun draw => app.transition_support_finite initial horizon builder _ draw.1)

instance historyFintype [Finite Principal] [app.FiniteNature initial builder] :
    Fintype (menu.protocol initial horizon builder).History := Fintype.ofFinite _

instance informationHistoryFintype [Finite Principal] [app.FiniteNature initial builder]
    (who : Principal)
    (site : (menu.information initial horizon builder).InformationSite who) :
    Fintype ((menu.information initial horizon builder).InformationHistory who site.1) := by
  classical
  infer_instance

variable [Fintype Principal]

end Interaction.ReactiveApplication.ResponseMenu
