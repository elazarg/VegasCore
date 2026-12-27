module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Ledger
public import Vegas.Ledger.Execution.SignedCommitments
public import Vegas.Ledger.Execution.StateInvariant

@[expose] public section

/-! # What the contract makes of a packet

A player has no result until the contract accepts its packet or its time is over. The contract
accepts a packet only as the opening of the commitment of its sender, whose bit is `true`
(`Vegas.Examples.WaitingGame.handle_result`). When the time of a player without a result is over,
the player gets a failure (`Vegas.Examples.WaitingGame.expire_result`). A result never changes, and
nothing that a player does changes the result of the other one.
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

/-! ## The two events -/

theorem output_reveal (who : Player) :
    graph.outputLayout (reveal who) = .publication (.bool : simpleExpr.Ty) := by cases who <;> rfl

theorem input_sealed (who : Player) : graph.inputLayout (sealed who) = .binding who .bool := by
  cases who <;> rfl

abbrev commitment (who : Player) : FieldRef graph.layout (.binding who .bool) :=
  ⟨.inl (sealed who), input_sealed who⟩

/-- The instruction behind a reveal: open the commitment. -/
abbrev instruction (who : Player) : EventCode graph.layout (.publication (.bool : simpleExpr.Ty)) :=
  .resolve (L := simpleExpr) (owner := who) (payload := .bool) (binding := commitment who)
    (checks := [])

theorem code_reveal (who : Player) :
    cast (congrArg (EventCode graph.layout) (output_reveal who)) (graph.nodes (reveal who)) =
      instruction who := by cases who <;> rfl

theorem node_reveal (who : Player) : nodeView graph (reveal who) =
    .resolve who .bool (commitment who) [] (output_reveal who) (code_reveal who) :=
  nodeView_eq_resolve _ _

/-- What the contract has recorded for a player. -/
def result (config : graph.Config) (who : Player) : Option (PublicationResult Bool) :=
  (config.outputs (reveal who)).map (cast (congrArg EventField.Value (output_reveal who)))

theorem result_eq_none (config : graph.Config) (who : Player) :
    result config who = none ↔ reveal who ∉ config.cut.completed := by
  rw [result, Option.map_eq_none_iff, ← config.output_available, Option.not_isSome_iff_eq_none]

/-! ## What stays as it was -/

/-- The commitments stay as the program made them, the time of a player without a result has run
from the start, and the contract disqualifies exactly the players with a failure. -/
structure Kept (state : EventGraphRuntime.State graph) : Prop where
  handle : ∀ who, state.accepted (.inl (sealed who)) = some (who, .initial (sealed who))
  bit : ∀ who, state.candidates.lookup (who, .initial (sealed who)) = .openable ⟨.bool, true⟩
  stored : ∀ who, (commitment who).get? state.config.store = some (.success true)
  entered : ∀ who, result state.config who = none → state.activatedAt (reveal who) = some 0
  disqualified : ∀ who, who ∈ state.config.disqualified ↔ result state.config who = some .failure

theorem Kept.ready {state : EventGraphRuntime.State graph} {who : Player}
    (open_ : result state.config who = none) : state.config.cut.Ready (reveal who) :=
  WaitingGame.ready ((result_eq_none _ _).mp open_)

/-- A player that the contract has disqualified has nothing left to do. -/
theorem Kept.drain {state : EventGraphRuntime.State graph} (kept : Kept state) :
    state.drain = state := by
  refine state.drain_eq_of_clear fun event automatic => ?_
  obtain ⟨owner, acting, disqualified⟩ := automatic.owned
  obtain ⟨who, rfl⟩ := reveal_surjective event
  obtain rfl := Option.some.inj ((actor_reveal who).symm.trans acting)
  have failed := (kept.disqualified who).mp disqualified
  have over := (result_eq_none state.config who).not.mp (by simp [failed])
  exact automatic.1.1 (not_not.mp over)

/-- What a completed event does to the results. Nobody else is affected. -/
theorem complete_result {state : EventGraphRuntime.State graph} (kept : Kept state) (who : Player)
    (open_ : result state.config who = none) (value : PublicationResult Bool)
    (disclose : Bool) :
    let next := state.complete (reveal who) (Kept.ready open_)
      (cast (congrArg EventField.Action (output_reveal who).symm) disclose)
      (cast (congrArg EventField.Value (output_reveal who).symm) value)
    Kept next ∧ result next.config = Function.update (result state.config) who (some value) := by
  intro next
  have same : result next.config who = some value := by
    change (Option.map _ ((state.config.complete (reveal who) _ _ _).outputs (reveal who))) = _
    rw [Config.complete_output_same, Option.map_some, cast_cast, cast_eq]
  have others (p : Player) (different : p ≠ who) :
      result next.config p = result state.config p := by
    change (Option.map _ ((state.config.complete (reveal who) _ _ _).outputs (reveal p))) = _
    rw [Config.complete_output_of_ne _ _ _ _ _ _ (reveal_injective.ne different)]
    rfl
  have update : result next.config = Function.update (result state.config) who (some value) := by
    funext p
    by_cases focal : p = who
    · rw [focal, same, Function.update_self]
    · rw [others p focal, Function.update_of_ne focal]
  have active : who ∉ state.config.disqualified := fun disqualified => by
    have failed := (kept.disqualified who).mp disqualified
    rw [open_] at failed
    cases failed
  have record := state.config.complete_disqualifications_of_code (reveal who) (Kept.ready open_)
    (output_reveal who) (instruction who) (code_reveal who) disclose value
  refine ⟨⟨kept.handle, kept.bit, fun p => ?_, fun p waiting => ?_, fun p => ?_⟩, update⟩
  · exact kept.stored p
  · have different : p ≠ who := fun focal => by
      rw [focal, same] at waiting
      cases waiting
    rw [others p different] at waiting
    have before := kept.entered p waiting
    have after : next.config.cut.Ready (reveal p) :=
      Kept.ready (state := next) ((others p different).trans waiting)
    change State.refreshActivated next.config state.clock state.activatedAt (reveal p) = some 0
    unfold State.refreshActivated
    rw [dite_eq_left after, actor_reveal, before]
    rfl
  · have disqualified : next.config.disqualified =
        if value.isFailure then insert who state.config.disqualified
        else state.config.disqualified := by
      change next.config.disqualifications.disqualified = _
      rw [show next.config.disqualifications = _ from record]
      have decided : (instruction who).actualDecision state.config.disqualified disclose =
          some disclose := ite_eq_right active
      rw [decided, Option.bind_some]
      cases value with
      | failure => exact Disqualifications.disqualified_record_some _ _
      | success => rfl
    rw [disqualified, update]
    by_cases focal : p = who
    · subst focal
      cases value <;> simp [PublicationResult.isFailure, active]
    · rw [Function.update_of_ne focal, ← kept.disqualified p]
      cases value <;> simp [PublicationResult.isFailure, focal]

/-! ## The steps of the ledger -/

/-- **An accepted packet publishes the bit of its sender**, who had no result before. -/
theorem native_handle {state next : EventGraphRuntime.State graph} (kept : Kept state)
    {message : Message Player (Payload graph)}
    (accepted : EventGraphRuntime.handle deadlines state message = some next) :
    result state.config message.sender = none ∧ Kept next ∧
      result next.config = Function.update (result state.config) message.sender
        (some (.success true)) := by
  rcases message with ⟨id, call⟩
  cases call with
  | malformed raw => simp [EventGraphRuntime.handle] at accepted
  | commitment event candidate =>
      obtain ⟨_, _, _, owner, payload, outputEq, codeEq, node, _⟩ :=
        (handle_commitment_iff deadlines state next id event candidate).mp accepted
      obtain ⟨who, rfl⟩ := reveal_surjective event
      rw [node_reveal who] at node
      cases node
  | opening event candidate raw =>
      obtain ⟨active, ready, _, owner, payload, binding, checks, outputEq, codeEq, value, found,
        node, sender, _, _, _, _, stored, resolved, same⟩ :=
          (handle_opening_iff deadlines state next id event candidate raw).mp accepted
      obtain ⟨who, rfl⟩ := reveal_surjective event
      rw [node_reveal who] at node
      injection node with ownerEq payloadEq bindingEq checksEq
      subst ownerEq payloadEq
      obtain rfl := eq_of_heq bindingEq
      obtain rfl := eq_of_heq checksEq
      obtain rfl := PublicationResult.success.inj (Option.some.inj
        ((kept.stored who).symm.trans stored))
      have found' : found = .success true := by
        unfold EventCode.resolveOutput? at resolved
        rw [kept.stored who] at resolved
        exact (Option.some.inj resolved).symm
      subst found'
      have open_ : result state.config who = none := (result_eq_none _ _).mpr ready.1
      change result state.config id.1 = none ∧ _ ∧ _ = Function.update _ id.1 _
      rw [sender]
      subst same
      exact ⟨open_, complete_result kept who open_ (.success true) true⟩

variable {leaks : Leaks}

/-- The same on the ledger. -/
theorem handle_result {state next : (app leaks).State} (kept : Kept state)
    {message : Message Player (app leaks).Payload}
    (accepted : (app leaks).handle state message = some next) :
    result state.config message.sender = none ∧ Kept next ∧
      result next.config = Function.update (result state.config) message.sender
        (some (.success true)) := by
  obtain ⟨_, native, handled, rfl⟩ :=
    reactiveApplication_handle_eq_some deadlines leaks state next message accepted
  obtain ⟨open_, after, update⟩ := native_handle kept handled
  rw [after.drain]
  exact ⟨open_, after, update⟩

/-- **After two ticks a player without a result gets a failure.** -/
theorem expire_result {state : (app leaks).State} (kept : Kept state) (who : Player)
    (open_ : result state.config who = none) (late : 2 ≤ state.clock) :
    ∃ next, (app leaks).environment state (.expire (reveal who)) = PMF.pure next ∧ Kept next ∧
      next.clock = state.clock ∧
      result next.config = Function.update (result state.config) who (some .failure) := by
  obtain ⟨after, update⟩ := complete_result kept who open_ .failure false
  refine ⟨_, ?_, after, rfl, update⟩
  change (environmentStep deadlines state (.expire (reveal who))).map State.drain = _
  rw [environmentStep_expire_resolve_eq deadlines state (reveal who) (Kept.ready open_) 0
    (kept.entered who open_) late who .bool (commitment who) [] (output_reveal who)
    (code_reveal who) (node_reveal who), PMF.pure_map]
  exact congrArg PMF.pure after.drain

/-- The time of a player with a result cannot run out. -/
theorem expire_over {state : (app leaks).State} (kept : Kept state) (who : Player)
    (over : result state.config who ≠ none) :
    (app leaks).environment state (.expire (reveal who)) = PMF.pure state := by
  have done : ¬ state.config.cut.Ready (reveal who) := fun ready =>
    over ((result_eq_none _ _).mpr ready.1)
  change (environmentStep deadlines state (.expire (reveal who))).map State.drain = _
  rw [environmentStep, EventGraphRuntime.expire, dite_eq_right done, PMF.pure_map, kept.drain]

theorem tick_result {state : (app leaks).State} (kept : Kept state) :
    (app leaks).environment state .advanceClock =
      PMF.pure { state with clock := state.clock + 1 } :=
  reactiveApplication_tick_eq_pure deadlines leaks state fun event automatic => by
    have still := state.drain_quiescent event
    rw [kept.drain] at still
    exact still automatic

/-- What a player does before its packet is in a block leaves the contract as it was. -/
theorem submit_result {state : (app leaks).State} (kept : Kept state) (who : Player)
    (material : (app leaks).Submission) :
    Kept ((app leaks).submit state who material) ∧
      ((app leaks).submit state who material).config = state.config := by
  have config : ((app leaks).submit state who material).config = state.config :=
    (submitStep_config _ who material.call.packet).trans
      (material.call.register_facts who state).1
  have view := (submitStep_publicView _ who material.call.packet).trans
    (material.call.register_facts who state).2
  have timers : ((app leaks).submit state who material).activatedAt = state.activatedAt :=
    congrArg PublicView.activatedAt view
  have accepted : ((app leaks).submit state who material).accepted = state.accepted :=
    congrArg PublicView.accepted view
  refine ⟨⟨fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_⟩, config⟩
  · rw [accepted]; exact kept.handle p
  · have fixed : state.candidates.lookup (p, .initial (sealed p)) ≠ .fresh := by
      rw [kept.bit p]
      exact fun impossible => by cases impossible
    have registered := material.call.register_lookup_of_not_fresh state who _ fixed
    exact ((submitStep_lookup_of_not_fresh _ who material.call.packet _
      (registered ▸ fixed)).trans registered).trans (kept.bit p)
  · rw [config]; exact kept.stored p
  · rw [config, timers]; exact kept.entered p
  · rw [config]; exact kept.disqualified p

end Vegas.Examples.WaitingGame
