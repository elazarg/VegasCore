module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMenuRationality
public import Interaction.ReactiveRecovery
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Unilateral optimality conditional on a player's private initial draw -/

noncomputable section
namespace Interaction.ReactiveApplication.ResponseMenu
open GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] [Finite Principal]
  {app : ReactiveApplication Principal} (menu : app.ResponseMenu)
  (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- A player who recognizes its initial draw throughout execution can localize any
admissible deviation to one supported draw. Root Nash optimality therefore holds on that
draw, with the opponent policies and the full physical settlement held fixed. -/
theorem nash_on_private_draw [app.FiniteNature initial scheduler] {Draw : Type*} [Finite Draw]
    (prior : PMF Draw) (seed : Draw → app.State) (initialized : initial = prior.map seed)
    (who : Principal) (read : app.PlayerView → Draw)
    (valid : Draw → app.State → Prop) (stable : ∀ d, app.Invariant (valid d))
    (starts : ∀ d, valid d (seed d))
    (knows : ∀ d (e : app.Execution), valid d e.application → read (e.observe app who) = d)
    (p : Profile (menu.information initial horizon scheduler).behavioralSignature)
    (u : app.ProtocolState → Principal → ℝ) (C : ℝ) (bounded : ∀ s, |u s who| ≤ C)
    (nash : IsεNash (menu.gameForm initial horizon scheduler) (fun h => u h.state) 0 p)
    (alt : app.Policy) (admitted : menu.Admissible initial horizon scheduler who alt)
    (draw : Draw) (present : draw ∈ prior.support) :
    let players := menu.decodeProfile initial horizon scheduler p
    let run := fun f => app.runRounds scheduler f horizon (Execution.initial app (seed draw))
    expect (run (Function.update players who alt)) (fun e => u (app.finished e) who) ≤
      expect (run players) (fun e => u (app.finished e) who) := by
  classical
  intro players run
  let hybrid : app.Policy := fun past view =>
    if read view = draw then alt past view else players who past view
  let changed := Function.update players who hybrid
  let replace := Function.update players who alt
  have covered := menu.decodeProfile_admissible initial horizon scheduler p
  have ok : menu.Admissible initial horizon scheduler who hybrid := by
    intro c trace actor a positive
    dsimp only [hybrid] at positive
    split at positive
    · exact admitted c trace actor a positive
    · exact covered who c trace actor a positive
  let payout := fun e : app.Execution => u (app.finished e) who
  let conditional := fun (f : Principal → app.Policy) (d : Draw) =>
    expect (app.runRounds scheduler f horizon (Execution.initial app (seed d))) payout
  have selected (d : Draw) :
      conditional changed d =
        if d = draw then conditional replace d else conditional players d := by
    let f := if d = draw then replace else players
    have same : app.runRounds scheduler changed horizon (Execution.initial app (seed d)) =
        app.runRounds scheduler f horizon (Execution.initial app (seed d)) := by
      apply ((stable d).policyInvariant app changed).runRounds_congr _ _ _ _ _ (starts d)
      intro e good i
      by_cases focal : i = who
      · subst i
        simp only [changed, Function.update_self, hybrid, knows d e good]
        by_cases sameDraw : d = draw <;> simp [f, replace, sameDraw]
      · by_cases sameDraw : d = draw <;> simp [f, replace, changed, focal, sameDraw]
    have value := congrArg (fun law => expect law payout) same
    by_cases sameDraw : d = draw <;> simpa [conditional, f, sameDraw] using value
  let game := menu.gameForm initial horizon scheduler
  have : Finite game.sig.Outcome := menu.finite_history initial horizon scheduler
  let reference := fun i => menu.restrictPolicy initial horizon scheduler i (players i)
  have base : reference = p := funext fun i =>
    menu.restrict_decode_embedPolicy initial horizon scheduler i (p i)
  let modified := Profile.update
    (sig := (menu.information initial horizon scheduler).behavioralSignature)
    p who (menu.restrictPolicy initial horizon scheduler who hybrid)
  have matchesRaw : (fun i => menu.restrictPolicy initial horizon scheduler i (changed i)) =
      modified := by
    funext i
    by_cases hi : i = who
    · subst i; simp [modified, changed]
    · simpa only [changed, modified, Function.update_of_ne hi, Profile.update_of_ne _ _ hi]
        using congrFun base i
  have allOk (i) : menu.Admissible initial horizon scheduler i (changed i) := by
    by_cases hi : i = who
    · subst i; simpa only [changed, Function.update_self] using ok
    · simpa only [changed, Function.update_of_ne hi] using covered i
  have average (f : Principal → app.Policy) (a : ∀ i,
      menu.Admissible initial horizon scheduler i (f i)) :
      expect (menu.run initial horizon scheduler
        (fun i => menu.restrictPolicy initial horizon scheduler i (f i))) (fun h => u h.state who) =
        expect prior (conditional f) := by
    have law := menu.run_restrict_eq_roundsFrom initial horizon scheduler f a
    have values := congrArg (fun μ : PMF app.ProtocolState => expect μ (u · who)) law
    simp only [expect_map, Function.comp_def] at values
    refine values.trans ?_
    rw [roundsFrom, initialized, PMF.bind_map]
    exact expect_bind_tower_bounded _ _ payout fun e => bounded (app.finished e)
  have lhs := average changed allOk
  rw [matchesRaw] at lhs
  have rhs := average players covered
  change expect (menu.run initial horizon scheduler reference) _ = _ at rhs
  rw [base] at rhs
  have opt := (isεNash_iff_expect_le_of_finite (form := game) _).1 nash who
    (menu.restrictPolicy initial horizon scheduler who hybrid)
  change expect (menu.run initial horizon scheduler modified) _ ≤
    expect (menu.run initial horizon scheduler p) _ + 0 at opt
  rw [lhs, rhs, add_zero] at opt
  by_contra! improves
  change conditional players draw < conditional replace draw at improves
  apply (not_lt_of_ge opt)
  apply expect_lt_of_mem_support (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
    _ draw present (by rw [selected, ite_eq_left rfl]; exact improves)
  intro d _
  rw [selected]
  split_ifs with h
  · exact h ▸ improves.le
  · exact le_rfl

end Interaction.ReactiveApplication.ResponseMenu
