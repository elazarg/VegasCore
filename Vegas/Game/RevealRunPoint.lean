module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealRunAgree
public import Vegas.Game.LastOwnedPhase
public import Vegas.Game.RevealRunCoupling
public import GameTheoryExtensions.Math.Probability.Support
public import Vegas.Game.RevealPhaseBoundary

@[expose] public section

/-! # Points inside a run of reveals

A point of a run of reveals from `start` to `finish` with bar `bar`: the
execution is reached by complete rounds within the horizon, earlier events
have completed, it lies inside the run, honest submissions are accepted, the
deviator's reveals of the run before `bar` have completed, and from `bar` on its
reveals are pending while it is active and recorded silently. A phase boundary
at the start of a run is a point with bar `start`; the end of a step to the
deviator's next reveal `target` is a point with bar `target + 1`; and the end of
the last step is the phase boundary at `finish`.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies} {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- A point of a run of reveals with bar `bar`. -/
structure RunPoint (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (horizon : Nat)
    (who : Player) (start finish bar : Nat)
    (execution : (serviceApplication setup deps duration leaks).Execution) : Prop where
  supported : execution ∈ ((serviceApplication setup deps duration leaks).roundsFrom
    (serviceInitialDistribution setup deps) scheduler players
      execution.environmentRecall.length).support
  bounded : execution.environmentRecall.length ≤ horizon
  earlier : ∀ event : (serviceGraph setup deps).EventId, event.val < start →
    event ∈ execution.application.config.cut.completed
  inside : ¬ BlockDone finish execution.application.config →
    InBlock start finish execution.application.config
  submissions : HonestBlockSubmissions who start finish execution
  owned : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val → event.val < bar →
    (serviceGraph setup deps).actor? event = some who →
      event ∈ execution.application.config.cut.completed
  pending : ∀ event : (serviceGraph setup deps).EventId, bar ≤ event.val →
    event.val < finish → (serviceGraph setup deps).actor? event = some who →
      who ∉ execution.application.config.defaulted →
        event ∉ execution.application.config.cut.completed
  silent : ∀ event : (serviceGraph setup deps).EventId, bar ≤ event.val →
    event.val < finish → (serviceGraph setup deps).actor? event = some who →
      ∀ record, completionOf execution.application.config event = some record →
        record.decision = none
  later : ∀ event : (serviceGraph setup deps).EventId, finish ≤ event.val →
    event ∈ execution.application.config.cut.completed →
      completionOf execution.application.config event = some ⟨event, none, none⟩ ∧
      execution.application.config.outputs event = failureOutput event ∧
      ∃ owner, (serviceGraph setup deps).actor? event = some owner ∧
        owner ∈ execution.application.config.defaulted
  seen : SeenOnly (fun event : (serviceGraph setup deps).EventId => event.val < finish) execution
  owners : DefaultOwners execution.application.config

/-- **A phase boundary at the start of a run is a point of the run.** -/
theorem PhaseBoundary.runPoint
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
    RunPoint scheduler (Function.update (turnPolicy (serviceTimeouts setup deps duration) leaks
      bound turns (firstTurnTiming setup turns deps) reference) who deviation) horizon who start
      finish start execution where
  supported := boundary.supported
  bounded := boundary.bounded
  earlier := boundary.earlier
  inside := fun running => ⟨boundary.earlier, fun event late done =>
    running (run.done_of_later relaxed late done)⟩
  submissions := honestBlockSubmissions_start who start finish execution
    (fun owner different => (canonicalSlots_roundsFrom_reference
        (relaxed.actorSerial) scheduler _ owner
      (firstTurnTiming setup turns deps) reference (Function.update_of_ne different _ _)
      execution.environmentRecall.length execution boundary.supported).1)
    (fun event early _ => boundary.seen.untouched (by omega))
  owned := fun event early late _ => by omega
  pending := fun event early _ owned active done => by
    obtain ⟨_, _, owner, ownedOwner, inactive⟩ := boundary.later event early done
    rw [owned] at ownedOwner
    cases ownedOwner
    exact active inactive
  silent := fun event early _ _ record found => by
    have done : event ∈ execution.application.config.cut.completed :=
      (completionOf_isSome_iff _ event).mp (by rw [found]; rfl)
    rw [(boundary.later event early done).1] at found
    cases found
    rfl
  later := fun event late done =>
    boundary.later event (le_trans run.nonempty.le late) done
  seen := boundary.seen.mono fun event smaller => by have := run.nonempty; omega
  owners := boundary.owners

end Vegas
