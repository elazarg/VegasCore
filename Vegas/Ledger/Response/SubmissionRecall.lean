module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.Normalization

@[expose] public section

/-! # A fresh submission is made at most once per event

The test reads only the player's existing response recall and the unique event
identifier. It requires no phase counter, timing oracle, or memory cost.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (deadlines : EventDeadlines graph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))

/-- Only a new submitted event packet records an event; certificate representation
and private submission material do not enter the test. -/
def submittedEvent? (response : (reactiveApplication deadlines leaks).Action) :
    Option graph.EventId :=
  match response.transmission with
  | some material =>
      material.prepared.packet.event? graph
  | none => none

open Classical in
def eventRecorded (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (event : graph.EventId) : Bool :=
  past.any fun entry => decide ((submittedEvent? deadlines) leaks entry.action = some event)

/-- A fresh event packet is allowed only before the first submitted packet naming
the same event. Every other response is unaffected by this discipline. -/
def firstSubmission (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (response : (reactiveApplication deadlines leaks).Action) : Bool :=
  match (submittedEvent? deadlines) leaks response with
  | none => true
  | some event => !(eventRecorded deadlines leaks past event)

/-- Semantic normalization changes no submitted event identity. Private evidence
requests and inert material do not create additional transmission choices. -/
theorem submittedEvent_normalization (who : Player)
    (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (view : (reactiveApplication deadlines leaks).PlayerView)
    (response : (reactiveApplication deadlines leaks).Action) :
    (submittedEvent? deadlines) leaks ((reactiveNormalization deadlines leaks).action
      who past view response) = (submittedEvent? deadlines) leaks response := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => rfl
  | some material => rfl

theorem eventRecorded_iff (past : List (reactiveApplication deadlines leaks).PlayerEntry)
    (event : graph.EventId) :
    eventRecorded deadlines leaks past event = true ↔
      ∃ entry ∈ past, (submittedEvent? deadlines) leaks entry.action = some event := by
  classical
  simp only [eventRecorded, List.any_eq_true, decide_eq_true_eq]

end Vegas.Ledger
