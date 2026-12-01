module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRecallInvariant
public import Interaction.ReactiveResponseMenu
public import GameTheory.Protocol.HistoryBackward

@[expose] public section

/-! # A remembered response comes from an ancestor of the actual menu history -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu
open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu) (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

theorem toRawReachesWithin {fuel : Nat} {x y : (menu.protocol initial horizon scheduler).History}
    (path : (menu.protocol initial horizon scheduler).ReachesWithin fuel x y) :
    (app.protocol initial horizon scheduler).ReachesWithin fuel
      (menu.toRawHistory initial horizon scheduler x)
      (menu.toRawHistory initial horizon scheduler y) := by
  induction path with
  | refl => exact .refl ..
  | step joint legal realized _ ih =>
    exact .step joint (menu.legal_raw initial horizon scheduler legal) realized ih

theorem recorded_response_ancestor (leaf : (menu.protocol initial horizon scheduler).History)
    (control : app.Control) (state : leaf.state = some control) (who : Principal)
    (entry : app.PlayerEntry) (recorded : entry ∈ control.execution.logs who) :
    ∃ root : (menu.protocol initial horizon scheduler).History, ∃ before : app.Control,
      (menu.protocol initial horizon scheduler).HistoryReaches root leaf ∧
      root.state = some before ∧
      before.actor = some who ∧ entry.beforeView = before.execution.observe app who := by
  let E := menu.protocol initial horizon scheduler
  let wanted := ∃ root : E.History, ∃ before : app.Control, E.HistoryReaches root leaf ∧
    root.state = some before ∧ before.actor = some who ∧
      entry.beforeView = before.execution.observe app who
  change wanted
  have find {s} (past : E.Trace s) : E.HistoryReaches ⟨s, past⟩ leaf →
      ∀ c : app.Control, s = some c → entry ∈ c.execution.logs who → wanted := by
    induction past with
    | start => intro _ c impossible; cases impossible
    | @extend source target prior joint legal reached ih =>
      intro tail c eq member
      subst target
      have anc := HistoryReaches.step E (start := ⟨source, prior⟩) legal reached tail
      change some c ∈ (app.transition initial horizon scheduler source joint).support at reached
      cases source with
      | none =>
        obtain ⟨v, _, eq⟩ := (PMF.mem_support_map_iff ..).1 reached
        cases Option.some.inj eq
        cases member
      | some current =>
        rcases current with ⟨n, actor, e⟩
        cases actor with
        | some called =>
          obtain rfl := Option.some.inj ((PMF.mem_support_pure_iff ..).1 reached)
          rcases app.respond_entry_origin e called who _ entry member with priorEntry | fresh
          · exact ih anc _ rfl priorEntry
          · obtain ⟨rfl, viewed⟩ := fresh
            exact ⟨_, ⟨n, some who, e⟩, anc, rfl, rfl, viewed⟩
        | none =>
          cases n with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ n =>
            obtain ⟨cmd, _, branch⟩ := (PMF.mem_support_bind_iff ..).1 reached
            obtain ⟨next, moved, eq⟩ := (PMF.mem_support_map_iff ..).1 branch
            cases Option.some.inj eq
            exact ih anc _ rfl (app.environmentStep_recall e next cmd moved ▸ member)
  exact find leaf.trace (HistoryReaches.refl E leaf) control state recorded

end Interaction.ReactiveApplication.ResponseMenu
