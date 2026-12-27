module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Builder.Async
public import Vegas.Ledger.Response.CanonicalDecision

@[expose] public section

/-! # A ready owner must receive an opportunity before actual expiry -/

noncomputable section

namespace Vegas.EventGraphRuntime

section

section

open Interaction EventGraph GameTheory.Math.Probability
variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- At an idle actual raw prefix, every recorded owner activation has a
corresponding actual response prefix and retained pre-response public view. -/
theorem activated_owner_response_prefix (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (initial : PMF (reactiveApplication timeouts leaks).State) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (control : (reactiveApplication timeouts leaks).Control)
    (trace : ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control)) (idle : control.actor = none)
    (activation : (reactiveApplication timeouts leaks).EnvironmentEntry)
    (recorded : activation ∈ control.execution.environmentRecall)
    (owner : Player) (activated : activation.command = .activate owner) :
    ∃ before : (reactiveApplication timeouts leaks).Control,
      Nonempty (((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
        (some before)) ∧ before.actor = some owner ∧
      ∃ response ∈ control.execution.logs owner,
        response.beforeView = before.execution.observe (reactiveApplication timeouts leaks)
          owner ∧
        response.beforeView.application.publicView = activation.beforeView.application := by
  let app := reactiveApplication timeouts leaks
  let paired (current : app.Control) (entry : app.EnvironmentEntry) (who : Player) : Prop :=
    ∃ before : app.Control,
      Nonempty ((app.protocol initial horizon scheduler).Trace (some before)) ∧
        before.actor = some who ∧ ∃ response ∈ current.execution.logs who,
          response.beforeView = before.execution.observe app who ∧
          response.beforeView.application.publicView = entry.beforeView.application
  have provenance : ∀ {state} (_history : (app.protocol initial horizon scheduler).Trace state),
      state.elim True (fun current => ∀ entry ∈ current.execution.environmentRecall,
        ∀ who, entry.command = .activate who → paired current entry who ∨
          (current.actor = some who ∧ current.execution.application.publicView =
            entry.beforeView.application)) := by
    intro state history
    induction history with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
        change target ∈ (app.transition initial horizon scheduler source joint).support at reached
        cases source with
        | none =>
            obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
            intro entry member
            exact (List.not_mem_nil member).elim
        | some current =>
            rcases current with ⟨remaining, actor, execution⟩
            cases actor with
            | some acting =>
                cases (PMF.mem_support_pure_iff _ _).mp reached
                intro entry member who chosen
                have priorMember : entry ∈ execution.environmentRecall := by
                  simpa only [app.respond_environmentRecall] using member
                rcases ih entry priorMember who chosen with pairedBefore | waiting
                · left
                  obtain ⟨before, prefixTrace, actor, response, responded, viewed,
                    publicEqual⟩ :=
                    pairedBefore
                  exact ⟨before, prefixTrace, actor, response,
                    app.respond_recall_mono execution acting who _ responded, viewed, publicEqual⟩
                · have same : acting = who := Option.some.inj waiting.1
                  subst acting
                  left
                  have fresh : ∃ response ∈
                      (execution.respond app who ((joint who).getD ⟨none⟩)).logs who,
                      response.beforeView = execution.observe app who := by
                    cases action : (joint who).getD ⟨none⟩ with
                    | mk transmission =>
                        cases transmission <;>
                          simp only [ReactiveApplication.Execution.respond, ↓reduceIte]
                        all_goals exact ⟨_, List.mem_append_right _
                          (List.mem_singleton.mpr rfl), rfl⟩
                  obtain ⟨response, member, viewed⟩ := fresh
                  refine ⟨⟨remaining, some who, execution⟩, ⟨prior⟩, rfl,
                    response, member, viewed, ?_⟩
                  rw [viewed]
                  exact waiting.2
            | none =>
                cases remaining with
                | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
                | succ remaining =>
                    obtain ⟨command, _, moved⟩ :=
                      Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
                    obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
                    have logs := app.environmentStep_recall execution next command supported
                    have entries : next.environmentRecall = execution.environmentRecall ++
                        [⟨execution.observeEnvironment app, command⟩] := by
                      unfold ReactiveApplication.Execution.environmentStep at supported
                      obtain ⟨updated, _, rfl⟩ := PMF.support_map .. ▸ supported
                      rfl
                    intro entry member who chosen
                    rw [entries, List.mem_append, List.mem_singleton] at member
                    rcases member with earlier | rfl
                    · rcases ih entry earlier who chosen with pairedBefore | waiting
                      · left
                        obtain ⟨before, prefixTrace, actor, response, responded, viewed,
                    publicEqual⟩ :=
                    pairedBefore
                        exact ⟨before, prefixTrace, actor, response, logs ▸ responded,
                          viewed, publicEqual⟩
                      · cases waiting.1
                    · right
                      have commandEq : command = .activate who := chosen
                      subst command
                      refine ⟨rfl, ?_⟩
                      unfold ReactiveApplication.Execution.environmentStep at supported
                      obtain ⟨updated, updatedMember, rfl⟩ := PMF.support_map .. ▸ supported
                      obtain ⟨observed, _, rfl⟩ := PMF.support_map .. ▸ updatedMember
                      rfl
  rcases provenance trace activation recorded owner activated with done | waiting
  · exact done
  · rw [idle] at waiting
    cases waiting.1

omit [DecidableEq Player] in
/-- The existing asynchronous margin turns a timely actual response into
exactly the inclusion-window hypothesis used by packet settlement. -/
theorem PublicView.inclusionFitsDeadline_of_response_delay
    (timeouts : EventTimeouts graph) (delay bound : graph.EventId → Nat)
    (timely : (AsyncTimely timeouts) delay bound) (view : PublicView graph)
    (event : graph.EventId) (entered : Nat)
    (owned : (graph.actor? event).isSome)
    (activated : view.activatedAt event = some entered)
    (responded : view.clock ≤ entered + delay event) :
    view.InclusionFitsDeadline timeouts bound event := by
  unfold PublicView.InclusionFitsDeadline
  rw [activated]
  have margin := timely event owned
  omega

end

section

/-! ## Actual owner callback records before a clear readiness deadline -/

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A completed scheduler activation in a readiness episode leaves an actual
owner callback whose recorded view selects that event. No service contract is
needed to turn the recorded activation into its response. -/
theorem recalled_turn_of_ownerActivatedSince (timeouts : EventTimeouts graph)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))
    (initial : PMF (reactiveApplication timeouts leaks).State) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (control : (reactiveApplication timeouts leaks).Control)
    (trace : ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control)) (idle : control.actor = none)
    (event : graph.EventId) (unique : graph.OwnerSolitary event) (owner : Player) (entered : Nat)
    (actor : graph.actor? event = some owner)
    (activated : OwnerActivatedSince timeouts leaks control.execution.environmentRecall
      event owner entered) :
    ∃ response ∈ control.execution.logs owner,
      response.beforeView.application.publicView.ownTurn? owner = some event := by
  obtain ⟨activation, recorded, command, _entered, ready⟩ := activated
  obtain ⟨before, _prefixTrace, _own, response, remembered, viewed, publicEqual⟩ :=
    activated_owner_response_prefix timeouts leaks initial horizon scheduler control trace idle
      activation recorded owner command
  have publicState : before.execution.application.publicView =
      activation.beforeView.application := by
    simpa only [viewed, ReactiveApplication.Execution.observe, reactiveApplication,
      State.playerView] using publicEqual
  have turn : before.execution.application.publicView.ownTurn? owner = some event := by
    apply PublicView.ownTurn?_of_ownTurn
    apply State.ownTurn_of_ready _ owner event unique
    · rw [publicState]
      exact ready
    · exact actor
  refine ⟨response, remembered, ?_⟩
  rw [viewed]
  exact turn

end

end

section

/-! ## A fresh callback fits the original inclusion window

At an actual idle execution, pointwise opportunity supplies an earlier recorded
callback whenever the clock is too late. A callback absent from the owner's
recall must therefore still fit the protected-inclusion deadline.
-/

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

/-- Only the opportunity condition at this genuine idle predecessor is needed;
the service is not assumed on other native or recovery histories. -/
theorem inclusionFitsDeadline_of_unrecalled_turn
    (initial : PMF (reactiveApplication timeouts leaks).State) (horizon : Nat)
    (scheduler : (reactiveApplication timeouts leaks).Scheduler)
    (control : (reactiveApplication timeouts leaks).Control)
    (trace : ((reactiveApplication timeouts leaks).protocol initial horizon scheduler).Trace
      (some control)) (idle : control.actor = none)
    (delay bound : graph.EventId → Nat) (timely : (AsyncTimely timeouts) delay bound)
    (opportunity : OpportunityAt timeouts leaks control.execution delay)
    (event : graph.EventId) (unique : graph.OwnerSolitary event) (owner : Player) (acting :
      graph.actor? event = some owner)
    (ready : control.execution.application.publicView.EventReady event)
    (entered : Nat) (activated : control.execution.application.activatedAt event = some entered)
    (never : ∀ entry ∈ control.execution.logs owner,
      entry.beforeView.application.publicView.ownTurn? owner ≠ some event) :
    control.execution.application.publicView.InclusionFitsDeadline timeouts bound event := by
  apply PublicView.inclusionFitsDeadline_of_response_delay timeouts delay bound timely _ event
    entered (by rw [acting]; rfl) activated
  by_contra late
  push Not at late
  obtain ⟨response, remembered, turn⟩ :=
    recalled_turn_of_ownerActivatedSince timeouts leaks initial horizon scheduler control
      trace idle event unique owner entered acting (opportunity event owner entered acting ready
        activated late)
  exact never response remembered turn

end

end Vegas.EventGraphRuntime
