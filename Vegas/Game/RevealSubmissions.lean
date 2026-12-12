module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealBlockTraffic
public import Vegas.Game.RevealServiceEffectiveTimely
public import Vegas.Pending.DrainOutputs
public import Vegas.Pending.ReactiveCompletion

@[expose] public section

/-! # Persistence of accepted submissions during a run of reveals -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies} {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- An accepted opening with a stored footprint stays accepted while stored
fields are kept. -/
theorem openingAccepted_keep {before after : (serviceGraph setup deps).Config}
    {event : (serviceGraph setup deps).EventId}
    (kept : ∀ field value, before.store field = some value → after.store field = some value)
    (available : ∀ field ∈ ((serviceGraph setup deps).nodes event).readFields,
      (before.store field).isSome)
    (accepted : openingAccepted event before.store = true) :
    (∀ field ∈ ((serviceGraph setup deps).nodes event).readFields,
      (after.store field).isSome) ∧ openingAccepted event after.store = true := by
  have agree : Store.AgreeOn after.store before.store
      ((serviceGraph setup deps).nodes event).readFields := by
    intro field read
    obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (available field read)
    rw [kept field value stored, stored]
  refine ⟨fun field read => ?_, by rw [openingAccepted_congr event agree, accepted]⟩
  obtain ⟨value, stored⟩ := Option.isSome_iff_exists.mp (available field read)
  rw [kept field value stored]
  rfl

/-- Every submission of an honest owner for a block reveal names an accepted
opening with a stored footprint. -/
def HonestBlockSubmissions (who : Player) (start finish : Nat)
    (execution : (serviceApplication setup deps duration leaks).Execution) : Prop :=
  ∀ owner, owner ≠ who → ∀ entry ∈ execution.logs owner,
    ∀ event : (serviceGraph setup deps).EventId,
    start ≤ event.val → event.val < finish →
    (submittedEvent? (serviceTimeouts setup deps duration)) leaks entry.action = some event →
    (∀ field ∈ ((serviceGraph setup deps).nodes event).readFields,
      (execution.application.config.store field).isSome) ∧
      openingAccepted event execution.application.config.store = true

/-- At the block start no response has submitted a block reveal, since none
was seen ready. -/
theorem honestBlockSubmissions_start (who : Player) (start finish : Nat)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (atTurn : ∀ owner, owner ≠ who → OwnSubmissionsAtTurn
      (serviceTimeouts setup deps duration) leaks execution owner)
    (untouched : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val →
      event.val < finish → Untouched setup leaks event execution) :
    HonestBlockSubmissions who start finish execution := by
  intro owner different entry member event early late submitted
  exact (untouched event early late owner entry member
    (entry.beforeView.application.publicView.ownTurn?_spec owner event
      (atTurn owner different entry member event submitted)).1).elim

/-- **Honest block submissions persist.** A round inside an unfinished block
keeps every honest owner's block submissions accepted, when honest clients open
a reveal exactly when its opening is accepted. -/
theorem honestBlockSubmissions_round {horizon remaining : Nat}
    (scheduler : (serviceApplication setup deps duration leaks).Scheduler)
    (bound : (serviceGraph setup deps).EventId → Nat) (turns : Nat)
    (reference : (serviceGraph setup deps).BehavioralProfile)
    (decides : OpensAcceptedPublications reference)
    (who : Player) (deviation : (serviceApplication setup deps duration leaks).Policy)
    (start finish : Nat) (shaped : BlockShaped (graph := serviceGraph setup deps) start finish)
    (publications : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val →
      event.val < finish → ((serviceGraph setup deps).outputLayout event).IsPublication)
    (current next : (serviceApplication setup deps duration leaks).Execution)
    (trace : ((serviceApplication setup deps duration leaks).protocol
      (serviceInitialDistribution setup deps) horizon scheduler).Trace
        (some ⟨remaining + 1, none, current⟩))
    (inside : InBlock start finish current.application.config)
    (running : ¬ BlockDone finish current.application.config)
    (valid : HonestBlockSubmissions who start finish current)
    (reached : next ∈ ((serviceApplication setup deps duration leaks).round scheduler
      (Function.update (turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
        (firstTurnTiming setup turns deps) reference) who deviation) current).support) :
    HonestBlockSubmissions who start finish next := by
  let app := serviceApplication setup deps duration leaks
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases setup leaks reached
  have recallEq := app.environmentStep_recall current middle command moved
  have keptMiddle := (keepsStore_step (serviceTimeouts setup deps duration) leaks).environmentStep
    current middle command moved
  have middleValid : HonestBlockSubmissions who start finish middle := by
    intro owner different entry member event early late submitted
    rw [recallEq] at member
    obtain ⟨available, accepted⟩ := valid owner different entry member event early late submitted
    exact openingAccepted_keep keptMiddle available accepted
  rcases cases with ⟨_, rfl⟩ | ⟨actor, active, response, chosen, rfl⟩
  · exact middleValid
  have kept := (keepsStore_step (serviceTimeouts setup deps duration) leaks).respond middle actor
    response
  intro owner different entry member event early late submitted
  by_cases same : owner = actor
  · subst actor
    obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks middle owner response
    rw [recalled] at member
    rcases List.mem_append.mp member with old | fresh
    · obtain ⟨available, accepted⟩ := middleValid owner different entry old event early late
        submitted
      exact openingAccepted_keep kept available accepted
    obtain rfl := List.mem_singleton.mp fresh
    have commandEq : command = .activate owner := by
      cases command <;> simp_all [ReactiveApplication.Command.actor?]
    subst commandEq
    have appEq := activation_application setup leaks current middle owner moved
    obtain ⟨middleTrace⟩ := app.raw_trace_environment (serviceInitialDistribution setup deps)
      horizon
      scheduler remaining current middle (.activate owner) trace selected moved
    rw [active] at middleTrace
    have facts := legalFacts setup leaks horizon scheduler _ middleTrace
    have follows : Function.update (turnPolicy (serviceTimeouts setup deps duration) leaks bound
        turns (firstTurnTiming setup turns deps) reference) who deviation owner =
        turnPolicy (serviceTimeouts setup deps duration) leaks bound turns
          (firstTurnTiming setup turns deps) reference owner := Function.update_of_ne different _ _
    rw [follows] at chosen
    have middlePublications : ∀ query, middle.application.config.cut.Ready query →
        ((serviceGraph setup deps).outputLayout query).IsPublication := by
      intro query ready
      rw [appEq] at ready
      have bounded := shaped _ inside running query ready
      exact publications query bounded.1 bounded.2
    obtain ⟨ready, _, accepted⟩ := honest_block_submits_accepted bound turns reference decides
      middle owner facts.quiescent middlePublications response chosen event submitted
    exact openingAccepted_keep kept (fun field read =>
      middle.application.config.read_available ready read) accepted
  · rw [app.respond_recall_other middle actor owner same response] at member
    obtain ⟨available, accepted⟩ := middleValid owner different entry member event early late
      submitted
    exact openingAccepted_keep kept available accepted

end Vegas
