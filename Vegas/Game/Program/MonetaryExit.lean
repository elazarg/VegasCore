module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program.Payments

@[expose] public section

/-! # Exit utilities implemented by a fixed monetary transfer -/

namespace Vegas.SourceProgram.Setup

variable {Player Parameter : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
    (setup : Setup (Player := Player) (L := L))
    (valuation : Parameter × PublicOutcome setup.program → Player → ℝ)
    (exit : Parameter → Player → ℝ) (who : Player)

/-- On any specified set of outcomes, the setup's monetary utility gives the desired outside option
after disqualification exactly when the required compensation always equals the setup's fixed
integer exit transfer. The real valuation may depend on play after disqualification. -/
theorem paymentUtility_eq_exit_iff
    (outcomes : Set (Parameter × PublicOutcome setup.program)) :
    (∀ x ∈ outcomes, who ∈ x.2.disqualifications.disqualified →
        setup.parameterPaymentUtility valuation x who = exit x.1 who) ↔
      ∀ x ∈ outcomes, who ∈ x.2.disqualifications.disqualified →
        exit x.1 who - valuation x who = (setup.exitTransfers who : ℝ) := by
  apply forall_congr' fun x => forall_congr' fun _ => ?_
  constructor <;> intro h disqualified <;> specialize h disqualified <;>
    simp [parameterPaymentUtility, transfers, disqualified] at * <;> linarith

/-- A continuation externality after disqualification rules out even a draw-dependent exit
utility when two feasible outcomes have the same draw and different valuations. -/
theorem paymentUtility_ne_exit_of_disqualification_externality
    (outcomes : Set (Parameter × PublicOutcome setup.program))
    {x y : Parameter × PublicOutcome setup.program} (hx : x ∈ outcomes) (hy : y ∈ outcomes)
    (dx : who ∈ x.2.disqualifications.disqualified) (dy : who ∈ y.2.disqualifications.disqualified)
    (sameDraw : x.1 = y.1) (different : valuation x who ≠ valuation y who) :
    ¬ ∀ z ∈ outcomes, who ∈ z.2.disqualifications.disqualified →
      setup.parameterPaymentUtility valuation z who = exit z.1 who := by
  intro implements
  have fixed := (setup.paymentUtility_eq_exit_iff valuation exit who outcomes).mp implements
  have first := fixed x hx dx
  have second := fixed y hy dy
  rw [sameDraw] at first
  exact different (by linarith)

end Vegas.SourceProgram.Setup
