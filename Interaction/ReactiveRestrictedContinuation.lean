module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveLocalContinuation
public import Interaction.ReactiveRoundReachability

@[expose] public section

/-! # Ledger continuations of an admissible finite response restriction

A local alternative is a finite-menu law, followed by the original ledger
policy. Coverage is needed at actual legal histories only. The representation's
fallback at inconsistent private inputs is irrelevant to these laws.
-/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

theorem run_restrict_eq_finish (players : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon builder who (players who))
    (fuel : Nat) (history : (menu.protocol initial horizon builder).History)
    (enough : app.rank horizon history.state ≤ fuel) :
    ((menu.information initial horizon builder).runBehavioralFrom
      (fun who => menu.restrictPolicy initial horizon builder who (players who))
      fuel history).map History.state =
      app.finish initial horizon builder players history.state := by
  let : Fintype Principal := Fintype.ofFinite Principal
  rw [menu.run_restrict_control_steps initial horizon builder players covered]
  exact app.iterate_eq_finish initial horizon builder players fuel history.state enough

/-- The initialized finite-menu protocol realizes the complete ledger round law. -/
theorem run_restrict_eq_roundsFrom (players : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon builder who (players who)) :
    ((menu.information initial horizon builder).runBehavioral
      (fun who => menu.restrictPolicy initial horizon builder who (players who))
      (2 * horizon + 1)).map History.state =
      (app.roundsFrom initial builder players horizon).map app.finished := by
  have onLedger := menu.run_restrict_eq_finish initial horizon builder players covered
    (2 * horizon + 1) (menu.protocol initial horizon builder).initHistory le_rfl
  refine onLedger.trans ?_
  simp only [ReactiveApplication.finish, ReactiveApplication.roundsFrom, PMF.map_bind]
  rfl

/-- Replacing one finite-menu client is exactly the ledger run in which
that player uses the decoded replacement. The opponents use the same
admissible ledger policies as on prescribed play. -/
theorem run_restrict_update_eq_roundsFrom (players : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon builder who (players who))
    (who : Principal) (replacement : (menu.information initial horizon builder).BehavioralPolicy
      who) :
    ((menu.information initial horizon builder).runBehavioral
      (Profile.update (sig := (menu.information initial horizon builder).behavioralSignature)
        (fun player => menu.restrictPolicy initial horizon builder player (players player))
        who replacement) (2 * horizon + 1)).map History.state =
      (app.roundsFrom initial builder (Function.update players who
        (app.decodePolicy (menu.embedPolicy initial horizon builder who replacement)))
        horizon).map app.finished := by
  let updated := Function.update players who
    (app.decodePolicy (menu.embedPolicy initial horizon builder who replacement))
  have admitted (player : Principal) :
      menu.Admissible initial horizon builder player (updated player) := by
    by_cases same : player = who
    · subst player
      intro control _ _ action member
      simp only [updated, Function.update_self] at member
      exact menu.decode_embedPolicy_covered initial horizon builder who replacement _ _
        action member
    · simpa only [updated, Function.update_of_ne same] using covered player
  have law := menu.run_restrict_eq_roundsFrom initial horizon builder updated admitted
  have restrictUpdated :
      (fun player => menu.restrictPolicy initial horizon builder player (updated player)) =
      Profile.update (sig := (menu.information initial horizon builder).behavioralSignature)
        (fun player => menu.restrictPolicy initial horizon builder player (players player))
        who replacement := by
    funext player
    by_cases same : player = who
    · subst player
      simp only [updated, Function.update_self, Profile.update_same]
      exact menu.restrict_decode_embedPolicy initial horizon builder who replacement
    · simp only [updated, Function.update_of_ne same, Profile.update_of_ne _ _ same]
  rwa [restrictUpdated] at law

end Interaction.ReactiveApplication.ResponseMenu
