module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.RetainedDeviation
public import Interaction.ReactiveMenuRestriction
public import Interaction.ReactiveResponseEvaluation

@[expose] public section

/-! # Nash under nested response menus -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu.IncludedIn

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  {smaller larger : app.ResponseMenu} (included : smaller.IncludedIn larger)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- The two representations of a physical profile agree at the smaller
menu's decision sites whenever the smaller menu admits that profile. -/
theorem restrictPolicy_extends (players : Principal → app.Policy)
    (covered : ∀ who, smaller.Admissible initial horizon scheduler who (players who)) :
    (included.actionRestriction initial horizon scheduler).ExtendsProfile
      (fun who => smaller.restrictPolicy initial horizon scheduler who (players who))
      (fun who => larger.restrictPolicy initial horizon scheduler who (players who)) := by
  intro who site
  obtain ⟨history, _, response, permitted⟩ := site.2
  have info := (smaller.info initial horizon scheduler who history.1.trace).symm.trans history.2
  have decision : site.1 ≠ none := by
    intro absent
    change some response ∈ (smaller.information initial horizon scheduler).menu who site.1
      at permitted
    rw [absent] at permitted
    cases permitted
  cases current : history.1.state with
  | none =>
      exact (decision (by simpa only [current, ReactiveApplication.observe] using info.symm)).elim
  | some control =>
    by_cases active : control.actor = some who
    · let past := control.execution.logs who
      let view := control.execution.observe app who
      have siteEq : site.1 = some (past, view) := by
        rw [current] at info
        simpa only [ReactiveApplication.observe, active, ite_true] using info.symm
      have trace : (smaller.protocol initial horizon scheduler).Trace (some control) :=
        current ▸ history.1.trace
      have coverSmall := covered who control trace active
      have coverLarge : ∀ action ∈ (players who past view).support,
          action ∈ larger.actions who past view :=
        fun action supported => included who _ _ (coverSmall action supported)
      change larger.restrictPolicy initial horizon scheduler who (players who) site.1 =
        (smaller.restrictPolicy initial horizon scheduler who (players who) site.1).map
          (included.choice initial horizon scheduler who site.1)
      rw [siteEq]
      apply pmf_map_injective Subtype.val_injective
      rw [larger.restrictPolicy_map_val _ _ _ who _ past view coverLarge, PMF.map_comp]
      exact (smaller.restrictPolicy_map_val _ _ _ who _ past view coverSmall).symm
    · have siteEq : site.1 = none := by
        rw [current] at info
        simpa only [ReactiveApplication.observe, active, ite_false] using info.symm
      exact (decision siteEq).elim

include included in
/-- For payoffs on physical states, Nash transfers from a larger menu to
a smaller one that admits the prescribed profile. -/
theorem isεNash_restrictPolicy [Finite Principal] (players : Principal → app.Policy)
    (covered : ∀ who, smaller.Admissible initial horizon scheduler who (players who))
    (payoff : app.ProtocolState → Principal → ℝ) (ε : ℝ)
    (equilibrium : IsεNash (larger.gameForm initial horizon scheduler)
      (fun history => payoff history.state) ε
      (fun who => larger.restrictPolicy initial horizon scheduler who (players who))) :
    IsεNash (smaller.gameForm initial horizon scheduler)
      (fun history => payoff history.state) ε
      (fun who => smaller.restrictPolicy initial horizon scheduler who (players who)) :=
  (included.actionRestriction initial horizon scheduler).isεNash_of_extension _ _
    (included.restrictPolicy_extends initial horizon scheduler players covered)
    (fun history => payoff history.state) _ ε equilibrium

end Interaction.ReactiveApplication.ResponseMenu.IncludedIn
