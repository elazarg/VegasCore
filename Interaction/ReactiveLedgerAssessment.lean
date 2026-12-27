module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLedgerRealization
public import Interaction.ReactiveResponseEvaluation
public import Interaction.ReactiveRestrictedContinuation

@[expose] public section

/-! # Uniform ledger-client realization of bounded behavioral profiles

Every finite-menu behavioral profile has the same ledger continuation law
as its decoded ledger clients when the application delivers no pending data.
Agreement holds at every legal history, including opponents' deviations.
The translation is independent of game syntax and utilities.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (menu : app.ResponseMenu) (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

/-- Decode response laws and project current and recalled leaked-view fields.
Own actions and emitted packets remain in recall. -/
def ledgerProfile
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who) :
    Principal → app.Policy := fun who =>
  app.ledgerPolicy (menu.decodeProfile initial horizon builder profile who)

/-- The translated activation is invariant under the exact ledger-view projection. -/
theorem ledgerProfile_ignoresLeakedFields
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (who : Principal) : Policy.IgnoresLeakedFields app
      (menu.ledgerProfile initial horizon builder profile who) :=
  app.ledgerPolicy_ignoresLeakedFields _

variable (unobserved : app.observePending.DeliversNothing)

include unobserved

/-- Ledger and decoded activations agree at every initialized raw history. -/
theorem ledgerProfile_agrees
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (control : app.Control)
    (trace : (app.protocol initial horizon builder).Trace (some control)) (who : Principal) :
    menu.ledgerProfile initial horizon builder profile who
      (control.execution.logs who) (control.execution.observe app who) =
    menu.decodeProfile initial horizon builder profile who
      (control.execution.logs who) (control.execution.observe app who) :=
  app.ledgerPolicy_eq_at_history unobserved initial horizon builder control trace who _

/-- Restricting ledger activations recovers the profile at every bounded-menu decision. -/
theorem restrict_ledgerProfile_history
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (history : (menu.protocol initial horizon builder).History) (who : Principal) :
    menu.restrictPolicy initial horizon builder who
      (menu.ledgerProfile initial horizon builder profile who)
      ((menu.information initial horizon builder).infoOf who history.trace) =
    profile who ((menu.information initial horizon builder).infoOf who history.trace) := by
  suffices pointwise : ∀ info : app.Info, info = app.observe who history.state →
      menu.restrictPolicy initial horizon builder who
        (menu.ledgerProfile initial horizon builder profile who) info = profile who info by
    exact pointwise _ (menu.info initial horizon builder who history.trace)
  intro info observed
  have decoded := congrFun
    (menu.restrict_decode_embedPolicy initial horizon builder who (profile who))
  cases info with
  | none => exact decoded none
  | some data =>
      rcases history with ⟨state, trace⟩
      cases state with
      | none => cases observed
      | some control =>
          change some data = (if control.actor = some who then
            some (control.execution.logs who, control.execution.observe app who) else none)
            at observed
          split at observed
          · cases Option.some.inj observed
            rw [menu.restrictPolicy_congr_at initial horizon builder who _ _ _ _
              (menu.ledgerProfile_agrees initial horizon builder unobserved profile control
                (menu.toRawTrace initial horizon builder trace) who)]
            exact decoded (some (control.execution.logs who, control.execution.observe app who))
          · cases observed

/-- Ledger activations stay within the menu at every legal bounded-menu decision. -/
theorem ledgerProfile_admissible
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (who : Principal) :
    menu.Admissible initial horizon builder who
      (menu.ledgerProfile initial horizon builder profile who) := by
  intro control trace _active response supported
  rw [menu.ledgerProfile_agrees initial horizon builder unobserved profile control
    (menu.toRawTrace initial horizon builder trace) who] at supported
  exact menu.decode_embedPolicy_covered initial horizon builder who (profile who) _ _ _ supported

variable [Finite Principal]

/-- The actual ledger clients realize every complete behavioral continuation. -/
theorem run_ledgerProfile_eq_finish
    (profile : ∀ who, (menu.information initial horizon builder).BehavioralPolicy who)
    (fuel : Nat) (history : (menu.protocol initial horizon builder).History)
    (enough : app.rank horizon history.state ≤ fuel) :
    ((menu.information initial horizon builder).runBehavioralFrom profile fuel history).map
        History.state =
      app.finish initial horizon builder
        (menu.ledgerProfile initial horizon builder profile) history.state := by
  have same := (menu.information initial horizon builder).runBehavioralFrom_congr
    (first := fun who => menu.restrictPolicy initial horizon builder who
      (menu.ledgerProfile initial horizon builder profile who))
    (second := profile) fuel history
    (fun later _ _ who =>
      menu.restrict_ledgerProfile_history initial horizon builder unobserved profile later who)
  rw [← same]
  exact menu.run_restrict_eq_finish initial horizon builder _
    (menu.ledgerProfile_admissible initial horizon builder unobserved profile) fuel history enough

end Interaction.ReactiveApplication.ResponseMenu
