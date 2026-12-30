module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DeviationFinalState
public import Vegas.Game.Ledger.DisqualificationPayoff

@[expose] public section

/-! # Settlement for every player under an unrestricted unilateral deviation -/

noncomputable section
namespace Vegas
open SourceProgram Interaction Ledger GameTheory.Math.Probability

/-- One source replacement reproduces all players' payoffs jointly.
This also transports guarantees for a player who stayed with its first-turn client. -/
theorem asyncClientDeviation_settlement {Player : Type} [DecidableEq Player]
    {L : IExpr} [IExpr.ResultTypes L] {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    {horizon : Nat} {builder : (application setup deadlines leaks).Builder}
    {delay bound : setup.programOrderGraph.EventId → Nat}
    (timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder
      delay bound) (meets : MeetsDeadlines deadlines delay bound)
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (turns : Nat) (original : BehavioralProfile setup.program) (who : Player)
    (alternative : (application setup deadlines leaks).Policy) :
    let app := application setup deadlines leaks
    let clients := compiledClient setup setup.programOrderDependencies deadlines.duration leaks
      bound turns firstTurnTiming (normalizeAttemptProfile setup.program original)
    ∃ policy : BehavioralPolicy who setup.program,
      (app.roundsFrom (initialDistribution setup) builder (Function.update clients who
        alternative) horizon).map (fun e => disqualificationBase setup deadlines parameter utility
          disqualifiedPayoff
          leaks (app.finished e)) =
        (setup.run (Function.update original who policy)).map
          (disqualificationTerminalUtility setup parameter utility disqualifiedPayoff) := by
  intro app clients
  let runs := app.roundsFrom (initialDistribution setup) builder
    (Function.update clients who alternative) horizon
  let read := fun e : app.Execution => sourceConfig? setup deadlines leaks (app.finished e)
  let pair := fun s : Config Player L setup.program.terminalCtx => (s.state, s.disqualifications)
  let amount := fun result : Option (State L setup.program.terminalCtx × Disqualifications Player)
      =>
    result.elim (fun _ => 0) fun p => disqualificationUtility setup.program disqualifiedPayoff
      utility (parameter (initialState setup.program p.1), ⟨sourcePublicEnv p.1, p.2⟩)
  obtain ⟨policy, law⟩ := asyncClientDeviation_finalState_distribution setup leaks timely meets
    turns original who alternative
  let source := setup.run (Function.update original who policy)
  change runs.map (fun e => (read e).map pair) = source.map (some ∘ pair) at law
  refine ⟨policy, ?_⟩
  calc
    _ = runs.map (fun e => amount ((read e).map pair)) := by
      apply map_congr_on_support
      intro e reached
      have present := (PMF.mem_support_map_iff (fun x => (read x).map pair) runs _).2
        ⟨e, reached, rfl⟩
      rw [law] at present
      obtain ⟨s, _, known⟩ := (PMF.mem_support_map_iff ..).mp present
      cases decoded : read e with
      | none => simp [decoded] at known
      | some terminal =>
        funext actor
        have same := disqualificationBase_eq_of_sourceConfig setup deadlines parameter utility
            disqualifiedPayoff
          leaks (app.finished e) terminal decoded actor
        change _ =
          disqualificationConfigUtility setup parameter utility disqualifiedPayoff
            (read e) actor at same
        rw [decoded] at same
        exact same
    _ = _ := by
      have projected := congrArg (PMF.map amount) law
      have evaluates (s : Config Player L setup.program.terminalCtx) :
          amount (some (pair s)) = disqualificationTerminalUtility setup parameter utility
          disqualifiedPayoff s :=
            rfl
      simpa only [PMF.map_comp, Function.comp_def, evaluates, source] using projected

end Vegas
