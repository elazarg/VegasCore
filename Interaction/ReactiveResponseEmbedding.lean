module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseMenu

@[expose] public section

/-! # Exact continuation laws for an explicit response-menu instance

Embedding is playerwise and leaves observations and responses unchanged. From
every legal instance history, its complete continuation history law is the
unrestricted ledger law under the embedded policies. This includes the actual
remaining time, arbitrary private observations and off-path instance histories.
It does not cover policies choosing outside the supplied menus.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

def embedPolicy (who : Principal)
    (policy : (menu.information initial horizon builder).BehavioralPolicy who) :
    (app.information initial horizon builder).BehavioralPolicy who := fun info =>
  (policy info).map (menu.rawChoice initial horizon builder who info)

variable [Finite Principal]

theorem behavioralJoint_embed
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (history : (menu.protocol initial horizon builder).History)
    (running : ¬ app.terminal history.state) :
    (app.information initial horizon builder).behavioralJoint
        (fun who => menu.embedPolicy initial horizon builder who (profile who))
        (menu.toRawTrace initial horizon builder history.trace) running =
      ((menu.information initial horizon builder).behavioralJoint profile
        history.trace running).map fun joint =>
          ⟨joint.1, menu.legal_raw initial horizon builder joint.2⟩ := by
  let : Fintype Principal := Fintype.ofFinite Principal
  rcases history with ⟨state, trace⟩
  cases trace <;>
    simp only [InformationModel.behavioralJoint_eq_independentProduct, embedPolicy,
      ← independentProduct_map, PMF.map_comp] <;>
    rfl

/-- The map retains the complete history, rather than just public outcomes. -/
theorem run_embed
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (fuel : Nat) (history : (menu.protocol initial horizon builder).History) :
    ((menu.information initial horizon builder).runBehavioralFrom profile fuel history).map
        (menu.toRawHistory initial horizon builder) =
      (app.information initial horizon builder).runBehavioralFrom
        (fun who => menu.embedPolicy initial horizon builder who (profile who)) fuel
        (menu.toRawHistory initial horizon builder history) := by
  induction fuel generalizing history with
  | zero => exact PMF.pure_map _ _
  | succ fuel ih =>
      by_cases stopped : app.terminal history.state
      · rw [InformationModel.runBehavioralFrom_of_terminal _ _ _ stopped,
          InformationModel.runBehavioralFrom_of_terminal _ _ _ stopped, PMF.pure_map]
      · rw [InformationModel.runBehavioralFrom_succ_of_not_terminal _ _ _ stopped,
          InformationModel.runBehavioralFrom_succ_of_not_terminal _ _ _ stopped]
        simp only [toRawHistory]
        rw [menu.behavioralJoint_embed initial horizon builder profile history stopped]
        rw [PMF.map_bind, PMF.bind_map]
        apply bind_congr_on_support _
        intro joint _
        rw [map_bindOnSupport]
        apply bindOnSupport_congr _
        intro target realized
        exact ih (history.extend joint.2 realized)

end Interaction.ReactiveApplication.ResponseMenu
