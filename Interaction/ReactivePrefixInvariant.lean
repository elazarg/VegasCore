module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseEvaluation
public import Interaction.ReactivePolicyInvariant

@[expose] public section

/-! # Execution invariants on supported unilateral prefixes -/

noncomputable section

namespace Interaction.ReactiveApplication.ResponseMenu

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- Every physical policy invariant holds on supported histories of its admitted clients. -/
theorem run_restrict_support_invariant
    (physical : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon scheduler who (physical who))
    (predicate : app.Execution → Prop) (invariant : app.PolicyInvariant physical predicate)
    (initially : ∀ state ∈ initial.support, predicate (Execution.initial app state))
    (fuel : Nat) (history : (menu.protocol initial horizon scheduler).History)
    (supported : history ∈ ((menu.information initial horizon scheduler).runBehavioral
      (fun who => menu.restrictPolicy initial horizon scheduler who (physical who))
      fuel).support) :
    executionInvariant predicate history.state := by
  have law := menu.run_restrict_control_steps initial horizon scheduler physical covered fuel
    (menu.protocol initial horizon scheduler).initHistory
  let advance (law : PMF app.ProtocolState) :=
    law.bind (app.controlStep initial horizon scheduler physical)
  have holds : ∀ (n : Nat) (current : app.ProtocolState),
      current ∈ (advance^[n] (PMF.pure none)).support → executionInvariant predicate current := by
    intro n
    induction n with
    | zero =>
      intro current reached
      change current ∈ (PMF.pure none).support at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      trivial
    | succ n ih =>
      intro current reached
      rw [Function.iterate_succ_apply'] at reached
      obtain ⟨before, supportedBefore, stepped⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
      exact invariant.controlStep initial horizon scheduler initially before current
        (ih before supportedBefore) stepped
  apply holds fuel
  have state := (PMF.mem_support_map_iff History.state _ history.state).mpr
    ⟨history, supported, rfl⟩
  exact (congrArg (fun law => history.state ∈ law.support) law).mp state

/-- A physical invariant for a unilateral replacement holds at every
supported prefix in the corresponding finite response-menu game. This includes
prefixes between activation and response. -/
theorem run_restrict_update_support_invariant
    (physical : Principal → app.Policy)
    (covered : ∀ who, menu.Admissible initial horizon scheduler who (physical who))
    (who : Principal) (replacement : (menu.information initial horizon scheduler).BehavioralPolicy
      who) (predicate : app.Execution → Prop)
    (invariant : app.PolicyInvariant (Function.update physical who
      (app.decodePolicy (menu.embedPolicy initial horizon scheduler who replacement))) predicate)
    (initially : ∀ state ∈ initial.support, predicate (Execution.initial app state))
    (fuel : Nat) (history : (menu.protocol initial horizon scheduler).History)
    (supported : history ∈ ((menu.information initial horizon scheduler).runBehavioral
      (Profile.update (sig := (menu.information initial horizon scheduler).behavioralSignature)
        (fun player => menu.restrictPolicy initial horizon scheduler player (physical player))
        who replacement) fuel).support) :
    executionInvariant predicate history.state := by
  let updated := Function.update physical who
    (app.decodePolicy (menu.embedPolicy initial horizon scheduler who replacement))
  have admitted (player : Principal) :
      menu.Admissible initial horizon scheduler player (updated player) := by
    by_cases same : player = who
    · subst player
      intro control _ _ action member
      simp only [updated, Function.update_self] at member
      exact menu.decode_embedPolicy_covered initial horizon scheduler who replacement _ _
        action member
    · simpa only [updated, Function.update_of_ne same] using covered player
  have restrictUpdated :
      (fun player => menu.restrictPolicy initial horizon scheduler player (updated player)) =
      Profile.update (sig := (menu.information initial horizon scheduler).behavioralSignature)
        (fun player => menu.restrictPolicy initial horizon scheduler player (physical player))
        who replacement := by
    funext player
    by_cases same : player = who
    · subst player
      simp only [updated, Function.update_self, Profile.update_same]
      exact menu.restrict_decode_embedPolicy initial horizon scheduler who replacement
    · simp only [updated, Function.update_of_ne same, Profile.update_of_ne _ _ same]
  apply menu.run_restrict_support_invariant initial horizon scheduler updated admitted
    predicate invariant initially fuel history
  rwa [restrictUpdated]

end Interaction.ReactiveApplication.ResponseMenu
