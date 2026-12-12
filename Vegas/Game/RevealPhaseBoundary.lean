module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SourceServiceCompletion
public import Vegas.Game.RevealPhasing
public import Vegas.Game.RevealSubmissions
public import Vegas.Game.SourceServiceCanonicalSlots

@[expose] public section

/-! # Phase boundaries of a ledger run with concurrent reveals

A phase boundary at a rank is an execution reached by complete rounds within
the horizon in which every earlier event has completed, every later completed
event was completed automatically for a defaulted owner, and every recorded
response saw only earlier events ready. Rounds keep the bound on what responses
saw while only allowed events are ready, because a round that completes an
event records no response.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- **A phase boundary at a rank.** -/
structure PhaseBoundary (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (horizon : Nat)
    (rank : Nat) (execution : (serviceApplication setup deps duration leaks).Execution) :
    Prop where
  supported : execution ∈ ((serviceApplication setup deps duration leaks).roundsFrom
    (serviceInitialDistribution setup deps) scheduler players
      execution.environmentRecall.length).support
  bounded : execution.environmentRecall.length ≤ horizon
  earlier : ∀ event : (serviceGraph setup deps).EventId, event.val < rank →
    event ∈ execution.application.config.cut.completed
  later : ∀ event : (serviceGraph setup deps).EventId, rank ≤ event.val →
    event ∈ execution.application.config.cut.completed →
      completionOf execution.application.config event = some ⟨event, none, none⟩ ∧
      execution.application.config.outputs event = failureOutput event ∧
      ∃ owner, (serviceGraph setup deps).actor? event = some owner ∧
        owner ∈ execution.application.config.defaulted
  seen : SeenOnly (fun event : (serviceGraph setup deps).EventId => event.val < rank) execution

/-- A run within the horizon keeps the execution supported and within the
horizon. -/
theorem runUntilHorizon_bounded {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {players : Player → (serviceApplication setup deps duration leaks).Policy}
    {stop : (serviceApplication setup deps duration leaks).Execution → Prop} [DecidablePred stop]
    {execution final : (serviceApplication setup deps duration leaks).Execution}
    (supported : execution ∈ ((serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps) scheduler players
        execution.environmentRecall.length).support)
    (bounded : execution.environmentRecall.length ≤ horizon)
    (reached : final ∈ ((serviceApplication setup deps duration leaks).runUntilHorizon scheduler
      players stop horizon execution).support) :
    final ∈ ((serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps) scheduler players
        final.environmentRecall.length).support ∧
    final.environmentRecall.length ≤ horizon := by
  let app := serviceApplication setup deps duration leaks
  refine ⟨app.roundsFrom_runUntil scheduler players (serviceInitialDistribution setup deps) stop _
    execution final supported reached, ?_⟩
  obtain ⟨used, enough, _, lengths⟩ := app.runUntil_runRounds scheduler players stop _
    execution final reached
  omega

/-- A phase boundary starts an unfinished run inside its interval. Any honest
submission for a reveal in that interval names an accepted opening. -/
theorem PhaseBoundary.reveal_start
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (reference : (serviceGraph setup deps).BehavioralProfile) (who : Player)
    (deviation : (serviceApplication setup deps duration leaks).Policy) {horizon : Nat}
    (relaxed : (serviceGraph setup deps).RevealRelaxedOrdered) {start finish : Nat}
    (run : RevealRun (serviceGraph setup deps) start finish)
    {execution : (serviceApplication setup deps duration leaks).Execution}
    (boundary : PhaseBoundary scheduler (Function.update (turnPolicy (serviceTimeouts setup deps
      duration) leaks bound turns (firstTurnTiming setup turns deps) reference) who deviation)
      horizon start execution) :
    (¬ BlockDone finish execution.application.config →
      InBlock start finish execution.application.config) ∧
      HonestBlockSubmissions who start finish execution := by
  refine ⟨fun running => ⟨boundary.earlier, fun event late done =>
    running (run.done_of_later relaxed late done)⟩, ?_⟩
  exact honestBlockSubmissions_start who start finish execution
    (fun owner different => (canonicalSlots_roundsFrom_reference
        (relaxed.actorSerial) scheduler _ owner
      (firstTurnTiming setup turns deps) reference (Function.update_of_ne different _ _)
      execution.environmentRecall.length execution boundary.supported).1)
    (fun event early _ => boundary.seen.untouched (by omega))

end Vegas
