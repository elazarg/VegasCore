module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerGame

@[expose] public section

/-! # Application invariants on legal tick-ledger histories -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type}

local notation "World" => State Player Builder Watcher Body App
local notation "Move" => Request Player Watcher Input

/-- Local contract obligations, independent of the transport and builder.
A codec can preserve a private invariant even when admission changes it. -/
structure Contract.Invariant (contract : Contract Player Watcher Input Body App)
    (valid : App → Prop) : Prop where
  initial : ∀ state ∈ contract.initial.support, valid state
  encode : ∀ state author known input, valid state →
    valid (contract.encode state author known input).1
  accept : ∀ slot state envelope next, valid state →
    contract.accept slot state envelope = some next → valid next
  advance : ∀ slot state next, valid state →
    next ∈ (contract.advance slot state).support → valid next

variable {contract : Contract Player Watcher Input Body App} {valid : App → Prop}
  (invariant : contract.Invariant valid)
  [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher]

include invariant

omit [DecidableEq Builder] in
private theorem request_valid (state : World) (close : Nat) (archiveRelease : Option Nat)
    (who : Author Player Watcher) (request : Move) (holds : valid state.app) :
    valid (state.request close archiveRelease contract.encode who request).app := by
  cases request with
  | wait => exact holds
  | send fee input =>
      exact invariant.encode state.app who (state.availableEvidence close archiveRelease who)
        input holds
  | relay =>
      simp only [State.request]
      split <;> exact holds

omit invariant in
private theorem deliver_valid (state : World) (batch : List (Delivery Player Builder Watcher))
    (holds : valid state.app) : valid (batch.foldl State.deliver state).app := by
  induction batch generalizing state with
  | nil => exact holds
  | cons delivery rest induction =>
      apply induction
      unfold State.deliver
      split
      · exact holds
      · split <;> exact holds

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher] in
private theorem applyBlock_valid (slot : Nat) (state : App)
    (envelopes : List (Envelope Player Watcher Body)) (holds : valid state) :
    valid (applyBlock contract slot state envelopes).1 := by
  have across (accepted : App × List (Receipt Player Watcher)) (holds : valid accepted.1) :
      valid (envelopes.foldl (fun (value, receipts) envelope =>
        let next := contract.accept slot value envelope
        (next.getD value, receipts ++ [⟨envelope.id, next.isSome⟩])) accepted).1 := by
    induction envelopes generalizing accepted with
    | nil => exact holds
    | cons envelope remaining induction =>
        apply induction
        cases acceptedCall : contract.accept slot accepted.1 envelope with
        | none => simpa only [acceptedCall, Option.getD_none] using holds
        | some next =>
            simpa only [acceptedCall, Option.getD_some] using
              invariant.accept slot accepted.1 envelope next holds acceptedCall
  exact across (state, []) holds

omit [DecidableEq Builder] in
private theorem fold_players_valid (close : Nat) (release : Option Nat)
    (joint : Player → Move) (players : List Player) (state : World) (holds : valid state.app) :
    valid (players.foldl (fun state who =>
      state.request close release contract.encode (.inl who) (joint who)) state).app := by
  induction players generalizing state with
  | nil => exact holds
  | cons who remaining induction =>
      exact induction _ (request_valid invariant state close release (.inl who) (joint who) holds)

variable [Fintype Player] [Fintype Watcher]
  (service : Service Player Builder Watcher Input Body)

omit [Fintype Player] [Fintype Watcher] in
private theorem fold_watchers_valid (state : World) (watchers : List Watcher)
    (start : PMF World) (holds : ∀ point ∈ start.support, valid point.app)
    (next : World) (reached : next ∈
      (watchers.foldl (fun law who => law.bind fun current =>
        (service.watch who (state.watcherView service.close service.archiveRelease who)).map
          (current.request service.close service.archiveRelease contract.encode (.inr who)))
        start).support) :
    valid next.app := by
  induction watchers generalizing start with
  | nil => exact holds _ reached
  | cons who remaining induction =>
      refine induction _ (fun point realized => ?_) reached
      obtain ⟨current, supported, answered⟩ := (PMF.mem_support_bind_iff _ _ _).mp realized
      obtain ⟨move, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp answered
      exact request_valid invariant current _ _ (.inr who) move (holds _ supported)

private theorem submit_valid (state : World) (joint : Player → Move) (holds : valid state.app)
    (next : World) (reached : next ∈ (service.submit contract.encode state joint).support) :
    valid next.app := by
  apply fold_watchers_valid invariant service state _ _ _ next reached
  intro submitted supported
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
  exact fold_players_valid invariant service.close service.archiveRelease joint _ state holds

theorem Contract.Invariant.tick (state : World) (joint : Player → Move) (holds : valid state.app)
    (next : World) (reached : next ∈ (tick service contract state joint).support) :
    valid next.app := by
  obtain ⟨closed, resolved, advanced⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨value, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp advanced
  apply invariant.advance _ _ _ _ moved
  unfold resolveSlot at resolved
  obtain ⟨submitted, sent, routed⟩ := (PMF.mem_support_bind_iff _ _ _).mp resolved
  obtain ⟨batch, _, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp routed
  have delivered := deliver_valid submitted batch
    (submit_valid invariant service state joint holds submitted sent)
  obtain ⟨builder, _, selected⟩ := (PMF.mem_support_bind_iff _ _ _).mp chosen
  obtain ⟨nominations, _, proposed⟩ := (PMF.mem_support_bind_iff _ _ _).mp selected
  obtain ⟨published, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp proposed
  cases published
  · exact delivered
  · exact applyBlock_valid invariant _ _ _ delivered

/-- All legal histories preserve the invariant. This includes histories
with malformed traffic, relays and every possible builder failure. -/
theorem Contract.Invariant.trace {world : (protocol service contract).State}
    (trace : (protocol service contract).Trace world) :
    ∀ someWorld, world = some someWorld → valid someWorld.app := by
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal reached ih =>
      intro world same
      subst after
      cases before with
      | none =>
          obtain ⟨app, admitted, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          exact invariant.initial app admitted
      | some before =>
          obtain ⟨next, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          exact invariant.tick service before (fun who => (joint who).getD .wait)
            (ih before rfl) _ supported

end VegasExperiments.TickLedger
