module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.OwnerPrior
public import Vegas.Game.OnePacket.History.ForcedInputs
public import Vegas.Game.OnePacket.Beliefs.OwnerGuard

@[expose] public section

/-! # Initial private inputs at a decision site

Every history of a decision site of `who` starts from a setup draw whose inputs
the site's view stores at `who`'s private inputs (`Vegas.siteDraw`), and in a
well-formed setup no such input is a failure (`Vegas.eventInputs_not_failure`).
The setup coordinates read from the view are the coordinates used to splice
the owner's private inputs between initial draws.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}

/-- **Private initial inputs are not failures** in a well-formed setup: a
private input never fails, and an initial commitment holds a success. -/
theorem eventInputs_not_failure (wellFormed : setup.WellFormed) {who : Player}
    {draw : State L setup.context} (member : draw ∈ setup.initialDistribution.support)
    {name : VarId} {kind : CellTy Player L} (source : HasVar setup.context name kind)
    (hidden : kind.hiddenOwner? = some who) :
    ¬ (setup.informationGraph.layout (.inl (inputId source))).IsFailure
      (setup.eventInputs draw (inputId source)) := by
  have layoutEq : setup.informationGraph.layout (.inl (inputId source)) = cellField kind :=
    inputLayout_inputId source
  have value := encodeInputs_get draw source
  change cast _ (setup.eventInputs draw (inputId source)) = _ at value
  have general : ∀ (field : EventGraph.EventField Player L) (fieldEq : field = cellField kind)
      (stored : field.Value),
      cast (congrArg EventGraph.EventField.Value fieldEq) stored = cellValue (draw.get source) →
        ¬ field.IsFailure stored := by
    rintro _ rfl stored storedEq
    rw [cast_eq] at storedEq
    subst storedEq
    cases kind with
    | publicData | publication => simp [CellTy.hiddenOwner?] at hidden
    | privateInput => exact id
    | commitment owner payload =>
        obtain ⟨success, successEq⟩ := wellFormed.initialValues draw member source
        change ¬ cellValue (draw.get source) = PublicationResult.failure
        rw [successEq]
        simp [cellValue]
  exact general _ layoutEq _ value

variable [Fintype Player] {leaks : MessageNetwork.ObservationRule Player
    (WitnessedPacket setup.informationGraph)} {bounds : MessageBounds setup.informationGraph}
      {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- **The draw of a site history.** Every history of a decision site of `who`
ends at a control whose inputs are those of a supported setup draw, and the
site's view stores that draw's inputs at `who`'s private inputs. -/
theorem siteDraw {who : Player}
    {site : (onePacketInformation setup timeouts leaks bounds horizon scheduler).InformationSite
      who}
    {past : List (application setup timeouts leaks).PlayerEntry}
    {view : (application setup timeouts leaks).PlayerView} (decision : site.1 = some (past, view))
    (history : (onePacketInformation setup timeouts leaks bounds horizon
      scheduler).InformationHistory who
      site.1) :
    ∃ (control : (application setup timeouts leaks).Control) (draw : State L setup.context),
      history.1.state = some control ∧ draw ∈ setup.initialDistribution.support ∧
      control.execution.application.config.inputs = setup.eventInputs draw ∧
      ∀ input, PrivateTo who (setup := setup) (.inl input) →
        view.application.observation.store (.inl input) = some (setup.eventInputs draw input) := by
  obtain ⟨control, stateEq, viewEq⟩ := state_of_decision (timeouts := timeouts) history decision
  obtain ⟨draw, member, inputsEq, -⟩ :=
    initialSlots_of_trace (timeouts := timeouts) history.1.trace control stateEq
  refine ⟨control, draw, stateEq, member, inputsEq, fun input privateTo => ?_⟩
  rw [← viewEq]
  change setup.informationGraph.playerStore who control.execution.application.config.store (.inl
    input) =
    _
  rw [EventGraph.playerStore_of_visible _ who _ _ privateTo.1]
  change some (control.execution.application.config.inputs input) = _
  rw [inputsEq]

end Vegas
