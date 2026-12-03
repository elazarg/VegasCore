module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveDefaultCompletion

@[expose] public section

/-! # Native information fibers before public default

A deciding input is clear precisely when its displayed whole default set is
empty. Equal actual observations retain the complete public default history,
so every history in a clear information fiber is clear. These are properties
of the sole native application and its ordinary response-menu restrictions.
-/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

/-- A deciding native input displays an empty whole public default set. -/
def ClearInput (input : ((reactiveApplication timeouts) leaks).Info) : Prop :=
  ∃ past view, input = some (past, view) ∧
    view.application.publicView.observation.defaulted = ∅

/-- Only the deciding player receives a clear input, and its clearance is
exactly that of the actual native configuration. -/
theorem clearInput_observe_iff (who : Player)
    (state : ((reactiveApplication timeouts) leaks).ProtocolState) :
    (ClearInput timeouts) leaks (((reactiveApplication timeouts) leaks).observe who state) ↔
      ((reactiveApplication timeouts) leaks).actor state = some who ∧
        ∀ control, state = some control → control.execution.application.config.defaulted = ∅ := by
  cases state with
  | none => simp [ClearInput, ReactiveApplication.observe, ReactiveApplication.actor]
  | some control =>
      by_cases active : control.actor = some who
      · have defaults : (control.execution.observe ((reactiveApplication timeouts) leaks)
            who).application.publicView.observation.defaulted =
          control.execution.application.config.defaulted := rfl
        simp [ClearInput, ReactiveApplication.observe, ReactiveApplication.actor, active, defaults]
      · simp [ClearInput, ReactiveApplication.observe, ReactiveApplication.actor, active]

/-- At deciding inputs, clearance and public default are complementary. Inactive
inputs belong to neither region. -/
theorem clearInput_iff_not_publicDefaultInput
    (input : ((reactiveApplication timeouts) leaks).Info) (deciding : input.isSome) :
    (ClearInput timeouts) leaks input ↔ ¬ (PublicDefaultInput timeouts) leaks input := by
  cases input with
  | none => cases deciding
  | some input =>
      rcases input with ⟨past, view⟩
      simp [ClearInput, PublicDefaultInput]

variable (menu : ((reactiveApplication timeouts) leaks).ResponseMenu)
  (initial : PMF ((reactiveApplication timeouts) leaks).State) (horizon : Nat)
  (scheduler : ((reactiveApplication timeouts) leaks).Scheduler)

local notation "N" => menu.information initial horizon scheduler
local notation "E" => menu.protocol initial horizon scheduler

/-- Every history in a clear decision-information fiber has an empty whole
native default set, including histories with zero assessment probability. -/
theorem informationHistory_clear {who : Player} (site : (N).InformationSite who)
    (clear : (ClearInput timeouts) leaks site.1)
    (history : (N).InformationHistory who site.1) :
    ∀ current, history.1.state = some current →
      current.execution.application.config.defaulted = ∅ := by
  have observed := (menu.info initial horizon scheduler who history.1.trace).symm.trans
    history.2
  have actual := observed ▸ clear
  exact (((clearInput_observe_iff timeouts) leaks who history.1.state).mp actual).2

end Vegas.EventGraphRuntime
