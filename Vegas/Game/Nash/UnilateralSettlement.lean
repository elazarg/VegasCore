module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.DeviationReadout
public import Vegas.Game.Ledger.DisqualificationPayoff

@[expose] public section

/-! # Settlement for every player under an unrestricted unilateral deviation -/

noncomputable section
namespace Vegas
open SourceProgram Interaction EventGraphRuntime GameTheory.Math.Probability

/-- One source replacement reproduces all players' fixed-exit payments jointly.
This also transports guarantees for a player who stayed with its first-turn client. -/
theorem asyncClientDeviation_settlement {Player : Type} [DecidableEq Player]
    {L : IExpr} [IExpr.ResultTypes L] {Parameter : Type}
    (setup : Setup (Player := Player) (L := L))
    (timeouts : EventTimeouts setup.informationGraph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
    {horizon : Nat} {scheduler : (application setup timeouts leaks).Scheduler}
    {delay bound : setup.informationGraph.EventId → Nat}
    (contract : AsyncContract timeouts leaks (initialDistribution setup) horizon scheduler
      delay bound) (timely : AsyncTimely timeouts delay bound)
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (exit : Player → ℝ)
    (turns : Nat) (original : BehavioralProfile setup.program) (who : Player)
    (alternative : (application setup timeouts leaks).Policy) :
    let app := application setup timeouts leaks
    let clients := serviceClientPolicy setup setup.informationDependencies timeouts.duration leaks
      bound turns firstTurnTiming (normalizeDisclosureProfile setup.program original)
    ∃ policy : BehavioralPolicy who setup.program,
      (app.roundsFrom (initialDistribution setup) scheduler (Function.update clients who
        alternative) horizon).map (fun e => disqualificationBase setup timeouts parameter utility
          exit
          leaks (app.finished e)) =
        (setup.run (Function.update original who policy)).map
          (disqualificationTerminalUtility setup parameter utility exit) := by
  intro app clients
  let runs := app.roundsFrom (initialDistribution setup) scheduler
    (Function.update clients who alternative) horizon
  let read := fun e : app.Execution => sourceReadout setup timeouts leaks (app.finished e)
  let pair := fun s : Config Player L setup.program.terminalCtx => (s.state, s.disqualifications)
  let amount := fun result : Option (State L setup.program.terminalCtx × Disqualifications Player)
      =>
    result.elim (fun _ => 0) fun p => disqualificationUtility setup.program exit utility
      (parameter (initialState setup.program p.1), ⟨sourcePublicEnv p.1, p.2⟩)
  obtain ⟨policy, law⟩ := asyncClientDeviation_readout_distribution setup leaks contract timely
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
        have same := disqualificationBase_eq_readout_of_readout setup timeouts parameter utility
            exit
          leaks (app.finished e) terminal decoded actor
        change _ =
          disqualificationReadoutUtility setup parameter utility exit (read e) actor at same
        rw [decoded] at same
        exact same
    _ = _ := by
      have projected := congrArg (PMF.map amount) law
      have evaluates (s : Config Player L setup.program.terminalCtx) :
          amount (some (pair s)) = disqualificationTerminalUtility setup parameter utility exit s :=
            rfl
      simpa only [PMF.map_comp, Function.comp_def, evaluates, source] using projected

end Vegas
