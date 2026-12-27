module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.RevealBlockTraffic
public import Vegas.Pending.PublicationTimeliness
public import Vegas.Pending.DrainOutputs
public import Vegas.Pending.ReactiveCompletion

@[expose] public section

/-! # Persistence of accepted submissions during a run of reveals -/

noncomputable section

namespace Vegas

open GameTheory.Math.Probability Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputs : PMF graph.Inputs}

local notation "app" => reactiveApplication timeouts leaks

/-- Every submission of an honest owner for a block reveal names an accepted
opening with a stored footprint. -/
def HonestBlockSubmissions (who : Player) (start finish : Nat)
    (execution : (app).Execution) : Prop :=
  ∀ owner, owner ≠ who → ∀ entry ∈ execution.logs owner,
    ∀ event : graph.EventId,
    start ≤ event.val → event.val < finish →
    submittedEvent? timeouts leaks entry.action = some event →
    OpeningVerdict true execution.application.config event

/-- At the block start no response has submitted a block reveal, since none
was seen ready. -/
theorem honestBlockSubmissions_start (who : Player) (start finish : Nat)
    (execution : (app).Execution)
    (atTurn : ∀ owner, owner ≠ who → OwnSubmissionsAtTurn timeouts leaks execution owner)
    (untouched : ∀ event : graph.EventId, start ≤ event.val →
      event.val < finish → Untouched event execution) :
    HonestBlockSubmissions who start finish execution := by
  intro owner different entry member event early late submitted
  exact (untouched event early late owner entry member
    (entry.beforeView.application.publicView.ownTurn?_spec owner event
      (atTurn owner different entry member event submitted)).1).elim

/-- **Honest block submissions persist.** A round inside an unfinished block
keeps every honest owner's block submissions accepted, when honest clients open
a reveal exactly when its opening is accepted. -/
theorem honestBlockSubmissions_round {horizon remaining : Nat}
    (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat) (turns : Nat)
    (reference : graph.BehavioralProfile)
    (decides : OpensAcceptedPublications reference)
    (who : Player) (deviation : (app).Policy)
    (start finish : Nat) (shaped : BlockShaped (graph := graph) start finish)
    (publications : ∀ event : graph.EventId, start ≤ event.val →
      event.val < finish → (graph.outputLayout event).IsPublication)
    (current next : (app).Execution)
    (trace : ((app).protocol
      (inputs.map State.initial) horizon scheduler).Trace
        (some ⟨remaining + 1, none, current⟩))
    (inside : InBlock start finish current.application.config)
    (running : ¬ BlockDone finish current.application.config)
    (valid : HonestBlockSubmissions who start finish current)
    (reached : next ∈ ((app).round scheduler
      (Function.update (turnPolicy timeouts leaks bound turns
        firstTurnTiming reference) who deviation) current).support) :
    HonestBlockSubmissions who start finish next := by
  obtain ⟨command, selected, middle, moved, cases⟩ := round_cases timeouts leaks reached
  have recallEq := (app).environmentStep_recall current middle command moved
  have keptMiddle := (keepsStore_step timeouts leaks).environmentStep
    current middle command moved
  have middleValid : HonestBlockSubmissions who start finish middle := by
    intro owner different entry member event early late submitted
    rw [recallEq] at member
    exact OpeningVerdict.keep keptMiddle (valid owner different entry member event early late
      submitted)
  rcases cases with ⟨_, rfl⟩ | ⟨actor, active, response, chosen, rfl⟩
  · exact middleValid
  have kept := (keepsStore_step timeouts leaks).respond middle actor
    response
  intro owner different entry member event early late submitted
  by_cases same : owner = actor
  · subst actor
    obtain ⟨emitted, recalled, _⟩ := respond_recall_self _ leaks middle owner response
    rw [recalled] at member
    rcases List.mem_append.mp member with old | fresh
    · exact OpeningVerdict.keep kept (middleValid owner different entry old event early late
        submitted)
    obtain rfl := List.mem_singleton.mp fresh
    have commandEq : command = .activate owner := by
      cases command <;> simp_all [ReactiveApplication.Command.actor?]
    subst commandEq
    have appEq := activation_application timeouts leaks current middle owner moved
    obtain ⟨middleTrace⟩ := (app).raw_trace_environment (inputs.map State.initial)
      horizon
      scheduler remaining current middle (.activate owner) trace selected moved
    rw [active] at middleTrace
    have facts := legalFacts timeouts leaks inputs horizon scheduler _ middleTrace
    have follows : Function.update (turnPolicy timeouts leaks bound
        turns firstTurnTiming reference) who deviation owner =
        turnPolicy timeouts leaks bound turns
          firstTurnTiming reference owner := Function.update_of_ne different _ _
    rw [follows] at chosen
    have middlePublications : ∀ query, middle.application.config.cut.Ready query →
        (graph.outputLayout query).IsPublication := by
      intro query ready
      rw [appEq] at ready
      have bounded := shaped _ inside running query ready
      exact publications query bounded.1 bounded.2
    obtain ⟨ready, _, accepted⟩ := honest_block_submits_accepted bound turns reference decides
      middle owner facts.quiescent middlePublications response chosen event submitted
    exact OpeningVerdict.keep kept
      ⟨fun field read => middle.application.config.read_available ready read, accepted⟩
  · rw [(app).respond_recall_other middle actor owner same response] at member
    exact OpeningVerdict.keep kept (middleValid owner different entry member event early late
      submitted)

end Vegas
