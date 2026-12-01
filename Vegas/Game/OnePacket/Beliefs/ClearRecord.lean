module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.History.ForcedRegular

@[expose] public section

/-! # Clear public defaults imply the foreign public record -/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

/-- If no owner is publicly defaulted, every foreign owner remains active. -/
theorem publicRecord_of_clear {who : Player}
    {control : (application setup timeouts leaks).Control}
    (clear : control.execution.application.config.defaulted = ∅) :
    PublicRecord setup timeouts who control := by
  intro other _different excluded
  rw [clear] at excluded
  exact Finset.notMem_empty other excluded

end Vegas
