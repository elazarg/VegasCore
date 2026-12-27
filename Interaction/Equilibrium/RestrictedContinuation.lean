module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Menu.LocalContinuation
public import Interaction.Policy.Recovery
public import Interaction.Trace.PrefixInvariant
public import Interaction.Trace.RoundReachability
public import Interaction.Trace.RoundTrace

@[expose] public section

/-! # Ledger continuations of an admissible finite response restriction

A local alternative is a finite-menu law, followed by the original ledger
policy. Coverage is needed at actual legal histories only. The representation's
fallback at inconsistent private inputs is irrelevant to these laws.

For play from the start, coverage is needed only as long as a player has followed its own policy
(`Interaction.ReactiveApplication.ResponseMenu.AdmitsPlay`). What it would do after a mistake of its
own does not occur (`Interaction.ReactiveApplication.ResponseMenu.exists_admissible_completion`).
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

omit [Finite Principal] in
/-- The menu admits what a policy sends, as long as the player has followed the policy. -/
def AdmitsPlay (who : Principal) (policy : app.Policy) : Prop :=
  ∀ control, (menu.protocol initial horizon builder).Trace (some control) →
    control.actor = some who → policy.Consistent (control.execution.logs who) → ∀ action ∈
      (policy (control.execution.logs who) (control.execution.observe app who)).support,
      action ∈ menu.actions who (control.execution.logs who) (control.execution.observe app who)

omit [Finite Principal] in
theorem Admissible.admitsPlay {who : Principal} {policy : app.Policy}
    (covered : menu.Admissible initial horizon builder who policy) :
    menu.AdmitsPlay initial horizon builder who policy :=
  fun control trace active _ => covered control trace active

/-- **What a player does after a mistake of its own does not matter for play from the start.** So
policies that the menu admits in play can be completed to policies that it admits everywhere, with
the same runs. -/
theorem exists_admissible_completion (players : Principal → app.Policy)
    (covered : ∀ who, menu.AdmitsPlay initial horizon builder who (players who)) :
    ∃ completed : Principal → app.Policy,
      (∀ who, menu.Admissible initial horizon builder who (completed who)) ∧
      (∀ count, app.roundsFrom initial builder completed count =
        app.roundsFrom initial builder players count) ∧
      ∀ fuel, (menu.information initial horizon builder).runBehavioral
          (fun who => menu.restrictPolicy initial horizon builder who (completed who)) fuel =
        (menu.information initial horizon builder).runBehavioral
          (fun who => menu.restrictPolicy initial horizon builder who (players who)) fuel := by
  let fallback (who : Principal) : app.Policy := fun past view =>
    PMF.pure (menu.nonempty who past view).choose
  let completed (who : Principal) := (players who).recover (fallback who)
  have admitted (who) : menu.Admissible initial horizon builder who (completed who) := by
    intro control trace active action supported
    by_cases consistent : (players who).Consistent (control.execution.logs who)
    · exact covered who control trace active consistent action
        (Policy.recover_eq _ _ _ _ consistent ▸ supported)
    · have chosen : completed who (control.execution.logs who)
          (control.execution.observe app who) = PMF.pure (menu.nonempty who _ _).choose :=
        Policy.recover_eq_recovery _ _ _ _ consistent
      rw [chosen] at supported
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
      exact (menu.nonempty who _ _).choose_spec
  have invariant : app.PolicyInvariant completed
      (fun execution => ∀ who, (players who).Consistent (execution.logs who)) :=
    ⟨fun execution actor action valid supported who =>
      ((players who).recover_invariant (fallback who) who completed rfl).respond execution actor
        action (valid who) supported,
     fun execution next command valid reached who =>
      ((players who).recover_invariant (fallback who) who completed rfl).environment execution
        next command (valid who) reached⟩
  refine ⟨completed, admitted, fun count => ?_, fun fuel => ?_⟩
  · refine congrArg (PMF.bind initial) (funext fun state => ?_)
    have same := Policy.recoverWhere_runRounds players (fun _ => True) fallback builder count
      (Execution.initial app state) fun _ _ => .nil
    simpa only [ite_true] using same
  · refine InformationModel.runBehavioralFrom_congr_on_support _ fuel _
      fun elapsed _ history reached _ who => ?_
    have consistent := menu.run_restrict_support_invariant initial horizon builder completed
      admitted _ invariant (fun _ _ _ => .nil) elapsed history reached
    suffices claim : ∀ info : app.Info, info = app.observe who history.state →
        menu.restrictPolicy initial horizon builder who (completed who) info =
          menu.restrictPolicy initial horizon builder who (players who) info from
      claim _ (menu.info initial horizon builder who history.trace)
    rintro (_ | ⟨past, view⟩) seen
    · rfl
    refine menu.restrictPolicy_congr_at initial horizon builder who _ _ past view
      (Policy.recover_eq _ _ _ _ ?_)
    cases state : history.state with
    | none => rw [state] at seen; cases seen
    | some control =>
        rw [state] at consistent seen
        obtain ⟨-, same⟩ := Option.ite_none_right_eq_some.mp seen.symm
        cases Option.some.inj same
        exact consistent who

/-- Whatever policies reach that the menu admits in play is legal in the menu. -/
theorem trace_roundsFrom_of_admitsPlay (players : Principal → app.Policy)
    (covered : ∀ who, menu.AdmitsPlay initial horizon builder who (players who))
    (count : Nat) (bounded : count ≤ horizon) (execution : app.Execution)
    (reached : execution ∈ (app.roundsFrom initial builder players count).support) :
    Nonempty ((menu.protocol initial horizon builder).Trace
      (some ⟨horizon - count, none, execution⟩)) := by
  obtain ⟨completed, admitted, rounds, -⟩ :=
    menu.exists_admissible_completion initial horizon builder players covered
  exact menu.trace_roundsFrom_of_admissible initial horizon builder completed admitted count
    bounded execution (rounds count ▸ reached)

/-- The initialized finite-menu protocol realizes the complete ledger round law. -/
theorem run_restrict_eq_roundsFrom (players : Principal → app.Policy)
    (covered : ∀ who, menu.AdmitsPlay initial horizon builder who (players who)) :
    ((menu.information initial horizon builder).runBehavioral
      (fun who => menu.restrictPolicy initial horizon builder who (players who))
      (2 * horizon + 1)).map History.state =
      (app.roundsFrom initial builder players horizon).map app.finished := by
  obtain ⟨completed, admitted, rounds, runs⟩ :=
    menu.exists_admissible_completion initial horizon builder players covered
  rw [← runs, ← rounds]
  have onLedger := menu.run_restrict_eq_finish initial horizon builder completed admitted
    (2 * horizon + 1) (menu.protocol initial horizon builder).initHistory le_rfl
  refine onLedger.trans ?_
  simp only [ReactiveApplication.finish, ReactiveApplication.roundsFrom, PMF.map_bind]
  rfl

/-- Replacing one finite-menu client is exactly the ledger run in which
that player uses the decoded replacement. The opponents use the same
ledger policies as on prescribed play. -/
theorem run_restrict_update_eq_roundsFrom (players : Principal → app.Policy)
    (covered : ∀ who, menu.AdmitsPlay initial horizon builder who (players who))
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
      menu.AdmitsPlay initial horizon builder player (updated player) := by
    by_cases same : player = who
    · subst player
      intro control _ _ _ action member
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
