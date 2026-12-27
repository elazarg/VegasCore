module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseMenu
public import GameTheoryExtensions.Protocol.MenuRestriction

@[expose] public section

/-! # Action restrictions from nested reactive response menus

Both games use the same application, initial law, builder and horizon. The
smaller menu's protocol is the larger one's with fewer available responses, and
its information model is the larger one's with a smaller local menu, so the
generic menu restriction
(`GameTheory.Protocol.InformationModel.menuRestriction`) applies. Menu
inclusion embeds every legal history without changing any state, response or
observation; no execution, information or incentive premise is added.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} {app : ReactiveApplication Principal}

/-- Inclusion at every possible local input, independent of policies or reachability. -/
def IncludedIn (smaller larger : app.ResponseMenu) : Prop :=
  ∀ who past view, smaller.actions who past view ⊆ larger.actions who past view

namespace IncludedIn

variable {smaller larger : app.ResponseMenu} (included : smaller.IncludedIn larger)
  [DecidableEq Principal]
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

omit [DecidableEq Principal] in
include included in
theorem available_subset (state : app.ProtocolState) (who : Principal) :
    smaller.available state who ⊆ larger.available state who := by
  cases state with
  | none => exact subset_rfl
  | some control => exact fun _ member => included who _ _ member

include included in
theorem menu_subset (who : Principal) (info : app.Info) :
    (smaller.information initial horizon builder).menu who info ⊆
      (larger.information initial horizon builder).menu who info := by
  intro choice member
  cases info with
  | none => exact member
  | some data =>
      obtain ⟨response, permitted, same⟩ := member
      exact ⟨response, included who data.1 data.2 permitted, same⟩

/-- Nested finite menus give the structural restriction used by the general SE
theorem: the smaller game is the larger one with a restricted menu. -/
def actionRestriction :
    (smaller.information initial horizon builder).ActionRestriction
      (larger.information initial horizon builder) :=
  (larger.information initial horizon builder).menuRestriction
    (available := smaller.available) (included := included.available_subset)
    (progress := (smaller.protocol initial horizon builder).progress)
    (smaller.information initial horizon builder).menu
    (fun who state trace choice => by
      change choice ∈ (smaller.information initial horizon builder).menu who
        ((larger.signals initial horizon builder).infoOf who
          (restrictAvailable.trace trace)) ↔ _
      rw [larger.info]
      have adequate := (smaller.information initial horizon builder).menu_adequate who
        (state := state) trace choice
      change choice ∈ (smaller.information initial horizon builder).menu who
        ((smaller.signals initial horizon builder).infoOf who trace) ↔ _ at adequate
      rwa [smaller.info] at adequate)
    (included.menu_subset initial horizon builder)

/-- The trace embedding: the same transitions. -/
def trace {state} (original : (smaller.protocol initial horizon builder).Trace state) :
    (larger.protocol initial horizon builder).Trace state :=
  restrictAvailable.trace (E := larger.protocol initial horizon builder)
    (available := smaller.available) (included := included.available_subset)
    (progress := (smaller.protocol initial horizon builder).progress) original

/-- The history embedding: the same state and the same transitions. -/
def history (original : (smaller.protocol initial horizon builder).History) :
    (larger.protocol initial horizon builder).History :=
  (included.actionRestriction initial horizon builder).history original

@[simp] theorem history_state (original : (smaller.protocol initial horizon builder).History) :
    (included.history initial horizon builder original).state = original.state := rfl

/-- The choice embedding: the same ledger response. -/
def choice (who : Principal) (info : app.Info)
    (original : (smaller.information initial horizon builder).Choice who info) :
    (larger.information initial horizon builder).Choice who info :=
  (included.actionRestriction initial horizon builder).choice who info original

/-- An additional local choice is exactly a ledger response absent from the
smaller menu. The result applies to every input, not only reached histories. -/
theorem extra_choice_response (who : Principal)
    (past : List app.PlayerEntry) (view : app.PlayerView)
    (action : (larger.information initial horizon builder).Choice who (some (past, view)))
    (extra : action ∉ Set.range
      ((included.actionRestriction initial horizon builder).choice who (some (past, view)))) :
    ∃ response, action.1 = some response ∧ response ∈ larger.actions who past view ∧
      response ∉ smaller.actions who past view := by
  obtain ⟨response, allowed, same⟩ := action.2
  refine ⟨response, same, allowed, fun permitted => ?_⟩
  exact (larger.information initial horizon builder).menuRestriction_extra_choice _ _ _ who _
    action extra ⟨response, permitted, same⟩

end IncludedIn
end Interaction.ReactiveApplication.ResponseMenu
