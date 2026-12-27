module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.PolicyPatch
public import Vegas.Ledger.Menu.Canonical
public import Vegas.Ledger.Response.SilentAction
public import Vegas.Ledger.Client.TurnActionDistribution

@[expose] public section

/-! # Clients of a profile in which one action is fixed

`Vegas.EventGraph.fixAction` changes a profile so that its player takes one given action at one
event. The client of the changed profile differs from the client of the original one only at the
first turn of the owner for that event, where it carries the action out.
-/

noncomputable section

namespace Vegas

open EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} {timeouts : EventTimeouts graph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}

local notation "app" => reactiveApplication timeouts leaks

/-- The client changes only at the first turn for the event. -/
theorem turnPolicy_fixAction_of_not_first {bound : graph.EventId → Nat} {turns : Nat}
    {client : graph.BehavioralProfile} {event : graph.EventId} {action : graph.Action event}
    {who : Player} {past : List (app).PlayerEntry} {view : (app).PlayerView}
    (notFirst : turnIndex timeouts leaks who event past view ≠ some 0) :
    turnPolicy timeouts leaks bound turns firstTurnTiming (fixAction client event action) who
        past view =
      turnPolicy timeouts leaks bound turns firstTurnTiming client who past view := by
  by_cases serving : view.application.publicView.ownTurn? who = some event
  · have owned := (view.application.publicView.ownTurn?_spec who event serving).2
    rw [turnPolicy_later owned serving notFirst, turnPolicy_later owned serving notFirst]
  · apply turnPolicy_eq_of_kernel_at_turn
    intro current turn actor observation active
    exact fixAction_of_ne client action (fun same => serving (same ▸ turn)) who actor observation
      active

/-- The clients of the players who do not own the event are unchanged. -/
theorem turnPolicy_fixAction_of_ne (bound : graph.EventId → Nat) (turns : Nat)
    (client : graph.BehavioralProfile) {event : graph.EventId} (action : graph.Action event)
    {owner who : Player} (owned : graph.actor? event = some owner) (other : who ≠ owner) :
    turnPolicy timeouts leaks bound turns firstTurnTiming (fixAction client event action) who =
      turnPolicy timeouts leaks bound turns firstTurnTiming client who := by
  funext past view
  apply turnPolicy_fixAction_of_not_first
  intro first
  have actor := (view.application.publicView.ownTurn?_spec who event
    (turnIndex_eq_zero_iff.mp first).1).2
  exact other (Option.some.inj (actor.symm.trans owned))

/-- If only one player deviates, fixing the action of another player at its event changes the
client of that player and no other. -/
theorem update_turnPolicy_fixAction (bound : graph.EventId → Nat) (turns : Nat)
    (client : graph.BehavioralProfile) {event : graph.EventId} (action : graph.Action event)
    {owner who : Player} (owned : graph.actor? event = some owner) (other : owner ≠ who)
    (deviation : (app).Policy) :
    Function.update (Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming client)
        who deviation) owner
        (turnPolicy timeouts leaks bound turns firstTurnTiming (fixAction client event action)
          owner) =
      Function.update (turnPolicy timeouts leaks bound turns firstTurnTiming
        (fixAction client event action)) who deviation := by
  funext player
  by_cases isOwner : player = owner
  · subst player
    rw [Function.update_self, Function.update_of_ne other]
  · rw [Function.update_of_ne isOwner]
    by_cases deviates : player = who
    · subst player
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne deviates, Function.update_of_ne deviates,
        turnPolicy_fixAction_of_ne bound turns client action owned isOwner]

/-- At its turn for the event, the owner carries the action out or stays silent. -/
theorem referencePolicy_fixAction_cases (client : graph.BehavioralProfile) {event : graph.EventId}
    (action : graph.Action event) {who : Player} {past : List (app).PlayerEntry}
    {view : (app).PlayerView}
    (serving : view.application.publicView.ownTurn? who = some event) :
    referencePolicy timeouts leaks (fixAction client event action) who past view =
        PMF.pure ⟨none⟩ ∨
      referencePolicy timeouts leaks (fixAction client event action) who past view =
        PMF.pure (canonicalServiceDecision timeouts leaks who past view event action) := by
  have owned := (view.application.publicView.ownTurn?_spec who event serving).2
  unfold referencePolicy
  split
  · rw [serving]
    simp only [dite_eq_left owned]
    split
    · exact Or.inl rfl
    · rw [fixAction_self, PMF.pure_map]
      exact Or.inr rfl
  · exact Or.inl rfl

/-- In an execution, the owner carries the action out at its turn for the event. -/
theorem referencePolicy_fixAction (client : graph.BehavioralProfile) {event : graph.EventId}
    (action : graph.Action event) {owner : Player} (current : (app).Execution)
    (serving : current.application.publicView.ownTurn? owner = some event) :
    referencePolicy timeouts leaks (fixAction client event action) owner (current.logs owner)
        (current.observe (app) owner) =
      PMF.pure (canonicalServiceDecision timeouts leaks owner (current.logs owner)
        (current.observe (app) owner) event action) := by
  have owned := (current.application.publicView.ownTurn?_spec owner event serving).2
  rw [referencePolicy_at_turn (fixAction client event action) owner current event serving owned]
  by_cases inactive : owner ∈ current.application.config.disqualified
  · rw [dite_eq_left inactive, canonicalServiceDecision_disqualified timeouts leaks owner
      (current.logs owner) (current.observe (app) owner) event action inactive]
  · rw [dite_eq_right inactive, fixAction_self, PMF.pure_map]

/-- An owner whose action sends nothing stays silent throughout its turns for the event. -/
theorem turnPolicy_fixAction_silent (bound : graph.EventId → Nat) (turns : Nat)
    (client : graph.BehavioralProfile) {event : graph.EventId} {action : graph.Action event}
    (silent : SilentAction event action) {who : Player} {past : List (app).PlayerEntry}
    {view : (app).PlayerView}
    (serving : view.application.publicView.ownTurn? who = some event) :
    turnPolicy timeouts leaks bound turns firstTurnTiming (fixAction client event action) who
      past view = PMF.pure ⟨none⟩ := by
  have owned := (view.application.publicView.ownTurn?_spec who event serving).2
  by_cases first : turnIndex timeouts leaks who event past view = some 0
  · have quiet := canonicalServiceDecision_silent (timeouts := timeouts) (leaks := leaks) who past
      view event action silent
    rw [turnPolicy_first owned first]
    unfold referenceOpportunity
    rcases referencePolicy_fixAction_cases client action (past := past) serving with law | law <;>
      simp only [law, PMF.pure_bind, quiet, ite_true, ReactiveApplication.silentPolicy_apply,
        ite_self]
  · exact turnPolicy_later owned serving first

end Vegas
