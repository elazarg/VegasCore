module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.GuessingGame.Ledger
public import Vegas.Ledger.Execution.AssociationEvidence
public import Vegas.Ledger.Execution.SignedCommitments
public import Vegas.Ledger.Execution.StateInvariant

@[expose] public section

/-! # What the contract makes of a packet

The contract keeps a result for each commitment and for each reveal, once it is over. A packet can
only give a result to an event of its sender, and a reveal succeeds only with the committed value
(`Vegas.Examples.GuessingGame.handle_result`). When the time of an event is over, it gets a failure
(`Vegas.Examples.GuessingGame.expire_result`). When a player is disqualified, its reveal fails
without any packet (`Vegas.Examples.GuessingGame.Drained`). A result never changes.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

/-! ## Results -/

theorem value_eq (event : graph.EventId) :
    (graph.outputLayout event).Value = PublicationResult Bool := by
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · exact congrArg EventField.Value (output_commit who)
  · exact congrArg EventField.Value (output_reveal who)

/-- What the contract has recorded for an event. -/
def result (config : graph.Config) (event : graph.EventId) : Option (PublicationResult Bool) :=
  (config.outputs event).map (cast (value_eq event))

theorem result_eq_none {config : graph.Config} {event : graph.EventId} :
    result config event = none ↔ event ∉ config.cut.completed := by
  rw [result, Option.map_eq_none_iff, ← config.output_available, Option.not_isSome_iff_eq_none]

theorem result_ne_none {config : graph.Config} {event : graph.EventId} :
    result config event ≠ none ↔ event ∈ config.cut.completed := by
  rw [ne_eq, result_eq_none, not_not]

theorem result_complete (config : graph.Config) (event : graph.EventId)
    (ready : config.cut.Ready event) (action : graph.Action event)
    (value : (graph.outputLayout event).Value) :
    result (config.complete event ready action value) =
      Function.update (result config) event (some (cast (value_eq event) value)) := by
  funext other
  by_cases same : other = event
  · subst same
    rw [Function.update_self, result, Config.complete_output_same, Option.map_some]
  · rw [Function.update_of_ne same, result, Config.complete_output_of_ne _ _ _ _ _ _ same]
    rfl

theorem commit_injective : Function.Injective commit := by
  intro first second same
  exact Option.some.inj ((actor_commit first).symm.trans ((congrArg graph.actor? same).trans
    (actor_commit second)))

theorem reveal_injective : Function.Injective reveal := by
  intro first second same
  exact Option.some.inj ((actor_reveal first).symm.trans ((congrArg graph.actor? same).trans
    (actor_reveal second)))

theorem commit_ne_reveal (first second : Player) : commit first ≠ reveal second := by
  cases first <;> cases second <;> decide

theorem actor_event (event : graph.EventId) : ∃ who, graph.actor? event = some who := by
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · exact ⟨who, actor_commit who⟩
  · exact ⟨who, actor_reveal who⟩

/-! ## What always holds -/

/-- What holds of the state of the contract at any time. -/
structure Kept (state : EventGraphRuntime.State graph) : Prop where
  /-- The time for a commitment runs from the start. -/
  started : ∀ who, result state.config (commit who) = none →
    state.activatedAt (commit who) = some 0
  /-- The contract knows since when an event is ready. -/
  live : ∀ event, state.config.cut.Ready event → (state.activatedAt event).isSome
  /-- After two ticks no event becomes ready any more. -/
  timed : ∀ event time, state.activatedAt event = some time → time ≤ 2
  settled : 2 < state.clock → ∀ who, result state.config (commit who) ≠ none
  /-- A player is disqualified only after a failure. -/
  disqualified : ∀ who ∈ state.config.disqualified, result state.config (commit who) = some .failure
    ∨
    result state.config (reveal who) = some .failure
  /-- A published value is the committed value. -/
  faithful : ∀ who value, result state.config (reveal who) = some (.success value) →
    result state.config (commit who) = some (.success value)

theorem Kept.complete {state : EventGraphRuntime.State graph} (kept : Kept state)
    (event : graph.EventId) (ready : state.config.cut.Ready event) (action : graph.Action event)
    (value : (graph.outputLayout event).Value)
    (honest : ∀ who bit, event = reveal who → cast (value_eq event) value = .success bit →
      result state.config (commit who) = some (.success bit))
    (fault : ∀ who ∈ (state.complete event ready action value).config.disqualified,
      who ∈ state.config.disqualified ∨
        graph.actor? event = some who ∧ cast (value_eq event) value = .failure) :
    Kept (state.complete event ready action value) := by
  have update : result (state.complete event ready action value).config = _ :=
    result_complete state.config event ready action value
  have fresh : result state.config event = none := result_eq_none.mpr ready.1
  have keeps {other : graph.EventId} {known : PublicationResult Bool}
      (before : result state.config other = some known) :
      result (state.complete event ready action value).config other = some known := by
    rw [update, Function.update_of_ne]
    · exact before
    · rintro rfl
      cases fresh.symm.trans before
  have before {other : graph.EventId}
      (open_ : result (state.complete event ready action value).config other = none) :
      other ≠ event ∧ result state.config other = none := by
    rw [update] at open_
    by_cases same : other = event
    · subst same
      rw [Function.update_self] at open_
      cases open_
    · rw [Function.update_of_ne same] at open_
      exact ⟨same, open_⟩
  refine ⟨fun who open_ => ?_, fun other otherReady => ?_, fun other time activated => ?_,
    fun late who open_ => kept.settled late who (before open_).2,
    fun who disqualified => ?_, fun who bit known => ?_⟩
  · have after := commit_ready (result_eq_none.mp open_)
    change State.refreshActivated _ state.clock state.activatedAt (commit who) = some 0
    unfold State.refreshActivated
    split
    · rw [actor_commit, kept.started who (before open_).2]
      rfl
    · next closed => exact absurd after closed
  · change (State.refreshActivated _ state.clock state.activatedAt other).isSome
    unfold State.refreshActivated
    split
    · obtain ⟨who, acting⟩ := actor_event other
      rw [acting]
      cases state.activatedAt other <;> rfl
    · next closed => exact absurd otherReady closed
  · change State.refreshActivated _ state.clock state.activatedAt other = some time at activated
    unfold State.refreshActivated at activated
    split at activated
    · next otherReady =>
      split at activated
      · cases activated
      · cases prior : state.activatedAt other with
        | none =>
            rw [prior] at activated
            obtain rfl : state.clock = time := Option.some.inj activated
            refine not_lt.mp fun late => ?_
            have over := kept.settled late
            obtain ⟨who, rfl | rfl⟩ := event_cases other
            · exact over who (before (result_eq_none.mpr otherReady.1)).2
            · have ready' : state.config.cut.Ready (reveal who) :=
                reveal_ready (result_eq_none.mp (before (result_eq_none.mpr otherReady.1)).2)
                  fun p => result_ne_none.mp (over p)
              have known := kept.live _ ready'
              rw [prior] at known
              cases known
        | some earlier =>
            rw [prior] at activated
            cases activated
            exact kept.timed other time prior
    · cases activated
  · rcases fault who disqualified with old | ⟨acting, failed⟩
    · exact (kept.disqualified who old).imp keeps keeps
    · obtain ⟨owner, rfl | rfl⟩ := event_cases event
      · obtain rfl := Option.some.inj ((actor_commit owner).symm.trans acting)
        exact .inl (by rw [update, Function.update_self, failed])
      · obtain rfl := Option.some.inj ((actor_reveal owner).symm.trans acting)
        exact .inr (by rw [update, Function.update_self, failed])
  · by_cases same : reveal who = event
    · subst same
      rw [update, Function.update_self] at known
      exact keeps (honest who bit rfl (Option.some.inj known))
    · rw [update, Function.update_of_ne same] at known
      exact keeps (kept.faithful who bit known)

/-! ## Failures -/

theorem completeFailure_result (state : EventGraphRuntime.State graph) (event : graph.EventId)
    (ready : state.config.cut.Ready event) :
    ∃ action value, state.completeFailure event ready = state.complete event ready action value ∧
      cast (value_eq event) value = .failure := by
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · refine ⟨cast (congrArg EventField.Action (output_commit who).symm)
        (none : Option (PublicationResult Bool)),
      cast (congrArg EventField.Value (output_commit who).symm)
        (.failure : PublicationResult Bool), ?_, ?_⟩
    · unfold State.completeFailure
      rw [nodeView_eq_bind (output_commit who) (code_commit who)]
    · rw [cast_cast]
      rfl
  · refine ⟨cast (congrArg EventField.Action (output_reveal who).symm) false,
      cast (congrArg EventField.Value (output_reveal who).symm)
        (.failure : PublicationResult Bool), ?_, ?_⟩
    · unfold State.completeFailure
      rw [nodeView_eq_resolve (output_reveal who) (code_reveal who)]
    · rw [cast_cast]
      rfl

/-- An event whose time is over, or whose owner is disqualified, gets a failure. -/
theorem Kept.completeFailure {state : EventGraphRuntime.State graph} (kept : Kept state)
    (event : graph.EventId) (ready : state.config.cut.Ready event) :
    Kept (state.completeFailure event ready) ∧
      (state.completeFailure event ready).clock = state.clock ∧
      result (state.completeFailure event ready).config =
        Function.update (result state.config) event (some .failure) := by
  obtain ⟨owner, acting⟩ := actor_event event
  have faults := state.completeFailure_disqualified event ready owner acting
  obtain ⟨action, value, same, failed⟩ := completeFailure_result state event ready
  rw [same] at faults ⊢
  refine ⟨kept.complete event ready action value (fun _ _ _ success => ?_) fun who disqualified =>
    ?_,
    rfl, ?_⟩
  · cases failed.symm.trans success
  · rw [faults] at disqualified
    rcases Finset.mem_insert.mp disqualified with same | old
    · exact .inr ⟨by rw [same]; exact acting, failed⟩
    · exact .inl old
  · rw [← failed]
    exact result_complete ..

/-- The contract has only closed reveals of players whose commitment has failed. -/
structure Drained (before after : graph.EventId → Option (PublicationResult Bool)) : Prop where
  commits : ∀ who, after (commit who) = before (commit who)
  reveals : ∀ who, after (reveal who) = before (reveal who) ∨
    before (reveal who) = none ∧ after (reveal who) = some .failure ∧
      before (commit who) = some .failure

theorem Drained.refl (before : graph.EventId → Option (PublicationResult Bool)) :
    Drained before before := ⟨fun _ => rfl, fun _ => .inl rfl⟩

/-- A result stays when failures of reveals are added. -/
theorem Drained.keeps {before after : graph.EventId → Option (PublicationResult Bool)}
    (drained : Drained before after) {event : graph.EventId} {value : PublicationResult Bool}
    (known : before event = some value) : after event = some value := by
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · exact (drained.commits who).trans known
  · rcases drained.reveals who with same | ⟨open_, _⟩
    · exact same.trans known
    · cases open_.symm.trans known

/-- No player that is disqualified has an event left. -/
def Quiet (state : EventGraphRuntime.State graph) : Prop := ∀ event, ¬ state.AutomaticReady event

/-- When a player is disqualified, the contract closes its reveal. -/
theorem Kept.drain {state : EventGraphRuntime.State graph} (kept : Kept state) :
    Kept state.drain ∧ Quiet state.drain ∧ state.drain.clock = state.clock ∧
      Drained (result state.config) (result state.drain.config) := by
  have both := State.drainFuel_induction (fun current : EventGraphRuntime.State graph =>
      Kept current ∧ current.clock = state.clock ∧
        Drained (result state.config) (result current.config))
    (fun before event eligible valid => by
      obtain ⟨kept, clock, drained⟩ := valid
      obtain ⟨after, same, update⟩ := kept.completeFailure event eligible.1
      refine ⟨after, same.trans clock, ?_⟩
      change Drained _ (result (before.completeFailure event eligible.1).config)
      rw [update]
      obtain ⟨owner, acting, disqualified⟩ := eligible.owned
      have fresh : result before.config event = none := result_eq_none.mpr eligible.1.1
      obtain ⟨who, rfl | rfl⟩ := event_cases event
      · have own : who = owner := Option.some.inj ((actor_commit who).symm.trans acting)
        exfalso
        rcases kept.disqualified who (own ▸ disqualified) with failed | failed
        · cases fresh.symm.trans failed
        · have over := result_ne_none.mp (failed ▸ Option.some_ne_none _)
          exact eligible.1.1 (before.config.cut.predecessor_closed over
            ((mem_reveal_predecessors who _).mpr ⟨who, rfl⟩))
      · have own : who = owner := Option.some.inj ((actor_reveal who).symm.trans acting)
        refine ⟨fun p => ?_, fun p => ?_⟩
        · rw [Function.update_of_ne (commit_ne_reveal p who)]
          exact drained.commits p
        · by_cases same : p = who
          · subst same
            rw [Function.update_self]
            refine .inr ⟨?_, rfl, ?_⟩
            · rcases drained.reveals p with unchanged | ⟨open_, _⟩
              · exact unchanged.symm.trans fresh
              · exact open_
            · refine (drained.commits p).symm.trans
                ((kept.disqualified p (own ▸ disqualified)).resolve_right ?_)
              exact fun failed => nomatch fresh.symm.trans failed
          · rw [Function.update_of_ne (reveal_injective.ne same)]
            exact drained.reveals p)
    state.config.remaining state ⟨kept, rfl, .refl _⟩
  exact ⟨both.1, state.drain_quiescent, both.2⟩

/-! ## Packets -/

theorem node_commit (who : Player) : nodeView graph (commit who) =
    .bind who .bool (output_commit who) (code_commit who) := nodeView_eq_bind _ _

theorem node_reveal (who : Player) : nodeView graph (reveal who) =
    .resolve who .bool (commitment who) [] (output_reveal who) (code_reveal who) :=
  nodeView_eq_resolve _ _

theorem stored_eq (config : graph.Config) (who : Player) :
    (commitment who).get? config.store = result config (commit who) := by
  unfold result FieldRef.get?
  change _ = Option.map _ (config.outputs (commit who))
  change cast _ (config.outputs (commit who)) = _
  generalize config.outputs (commit who) = value
  cases who <;> cases value <;> rfl

/-- What an accepted packet of a player does: it commits, or it publishes the committed value. -/
inductive Effect (state : EventGraphRuntime.State graph) (who : Player) :
    Payload graph → graph.EventId → PublicationResult Bool → Prop
  | commit (handle : Handle graph) :
      Effect state who (.commitment (commit who) handle) (commit who)
        (state.bindingResult handle .bool)
  | reveal (handle : Handle graph) (value : Bool)
      (committed : result state.config (GuessingGame.commit who) = some (.success value)) :
      Effect state who (.opening (reveal who) handle ⟨.bool, value⟩) (reveal who) (.success value)

theorem Effect.cases {state : EventGraphRuntime.State graph} {who : Player}
    {payload : Payload graph} {event : graph.EventId} {value : PublicationResult Bool}
    (effect : Effect state who payload event value) :
    (event = GuessingGame.commit who ∧ ∃ handle, payload = .commitment event handle ∧
      value = state.bindingResult handle .bool) ∨
    event = GuessingGame.reveal who ∧ ∃ handle bit, payload = .opening event handle ⟨.bool, bit⟩ ∧
      value = .success bit ∧
        result state.config (GuessingGame.commit who) = some (.success bit) := by
  cases effect with
  | commit handle => exact .inl ⟨rfl, handle, rfl, rfl⟩
  | reveal handle bit committed => exact .inr ⟨rfl, handle, bit, rfl, rfl, committed⟩

theorem native_handle {state next : EventGraphRuntime.State graph} (kept : Kept state)
    {message : Message Player (Payload graph)}
    (accepted : EventGraphRuntime.handle deadlines state message = some next) :
    ∃ event value, Effect state message.sender message.payload event value ∧
      result state.config event = none ∧ Kept next ∧ next.clock = state.clock ∧
      result next.config = Function.update (result state.config) event (some value) := by
  rcases message with ⟨id, call⟩
  cases call with
  | malformed raw => simp [EventGraphRuntime.handle] at accepted
  | commitment event candidate =>
      obtain ⟨active, ready, _, owner, payload, outputEq, codeEq, node, sender, _, _, _, same⟩ :=
        (handle_commitment_iff deadlines state next id event candidate).mp accepted
      obtain ⟨who, rfl | rfl⟩ := event_cases event
      swap
      · rw [node_reveal who] at node
        cases node
      rw [node_commit who] at node
      injection node with ownerEq payloadEq
      subst ownerEq payloadEq
      obtain rfl : id.1 = who := sender
      subst same
      refine ⟨commit id.1, _, .commit candidate, result_eq_none.mpr ready.1, ?_, rfl, ?_⟩
      · have after := kept.complete (commit id.1) ready
          (cast (congrArg EventField.Action outputEq.symm)
            (some (state.bindingResult candidate .bool)))
          (cast (congrArg EventField.Value outputEq.symm) (state.bindingResult candidate .bool))
          (fun p _ impossible => absurd impossible (commit_ne_reveal _ _)) fun p disqualified => by
            left
            change p ∈ (state.config.complete (commit id.1) ready _
              _).disqualifications.disqualified
              at disqualified
            rw [Config.complete_disqualifications,
              state.config.completion_bind_some_newlyDisqualified
              (commit id.1) id.1 .bool outputEq codeEq, Disqualifications.disqualified_record_none]
              at disqualified
            exact disqualified
        exact ⟨after.started, after.live, after.timed, after.settled, after.disqualified,
          after.faithful⟩
      · refine (result_complete state.config (commit id.1) ready _ _).trans ?_
        rw [cast_cast]
        rfl
  | opening event candidate raw =>
      obtain ⟨active, ready, _, owner, payload, binding, checks, outputEq, codeEq, value, found,
        node, sender, _, _, rawEq, _, stored, resolved, same⟩ :=
          (handle_opening_iff deadlines state next id event candidate raw).mp accepted
      obtain ⟨who, rfl | rfl⟩ := event_cases event
      · rw [node_commit who] at node
        cases node
      rw [node_reveal who] at node
      injection node with ownerEq payloadEq bindingEq checksEq
      subst ownerEq payloadEq
      obtain rfl := eq_of_heq bindingEq
      obtain rfl := eq_of_heq checksEq
      obtain rfl : id.1 = who := sender
      have found' : found = .success value := by
        unfold EventCode.resolveOutput? at resolved
        rw [stored] at resolved
        exact (Option.some.inj resolved).symm
      subst found' same rawEq
      have committed := (stored_eq state.config id.1).symm.trans stored
      refine ⟨reveal id.1, _, .reveal candidate value committed, result_eq_none.mpr ready.1, ?_,
        rfl, ?_⟩
      · refine kept.complete (reveal id.1) ready _ _ (fun p bit same success => ?_)
          fun p disqualified => ?_
        · obtain rfl := reveal_injective same
          rw [cast_cast] at success
          exact (committed.trans (congrArg some success))
        · left
          change p ∈ (state.config.complete (reveal id.1) ready _ _).disqualifications.disqualified
            at disqualified
          rw [Config.complete_disqualifications, state.config.completion_resolve_newlyDisqualified
            (reveal id.1) id.1 .bool (commitment id.1) [] outputEq codeEq, ite_eq_right active,
            ite_eq_right (by simp [PublicationResult.isFailure]),
            Disqualifications.disqualified_record_none] at disqualified
          exact disqualified
      · refine (result_complete state.config (reveal id.1) ready _ _).trans ?_
        rw [cast_cast]
        rfl

variable {leaks : Leaks}

/-- **The contract accepts a packet only for an open event of its sender.** -/
theorem handle_result {state next : (app leaks).State} (kept : Kept state)
    {message : Message Player (app leaks).Payload}
    (accepted : (app leaks).handle state message = some next) :
    ∃ event value, Effect state message.sender message.payload.call event value ∧
      result state.config event = none ∧ Kept next ∧ Quiet next ∧ next.clock = state.clock ∧
      Drained (Function.update (result state.config) event (some value))
        (result next.config) := by
  obtain ⟨_, native, handled, rfl⟩ :=
    reactiveApplication_handle_eq_some deadlines leaks state next message accepted
  obtain ⟨event, value, effect, open_, after, clock, update⟩ := native_handle kept handled
  obtain ⟨last, quiet, still, drained⟩ := after.drain
  exact ⟨event, value, effect, open_, last, quiet, still.trans clock, update ▸ drained⟩

/-- **When the time of an open event is over, it gets a failure.** -/
theorem expire_result {state : (app leaks).State} (kept : Kept state) (event : graph.EventId)
    (ready : state.config.cut.Ready event)
    (late : ∀ time, state.activatedAt event = some time →
      deadlines.duration event ≤ state.clock - time) :
    ∃ next, (app leaks).environment state (.expire event) = PMF.pure next ∧ Kept next ∧
      Quiet next ∧ next.clock = state.clock ∧
      Drained (Function.update (result state.config) event (some .failure))
        (result next.config) := by
  obtain ⟨time, activated⟩ := Option.isSome_iff_exists.mp (kept.live event ready)
  obtain ⟨after, clock, update⟩ := kept.completeFailure event ready
  obtain ⟨last, quiet, still, drained⟩ := after.drain
  refine ⟨_, ?_, last, quiet, still.trans clock, update ▸ drained⟩
  change (PMF.pure (EventGraphRuntime.expire deadlines state event)).map State.drain = _
  rw [PMF.pure_map]
  refine congrArg (fun next => PMF.pure (State.drain next)) ?_
  unfold EventGraphRuntime.expire
  rw [dite_eq_left ready]
  split
  · next missing => cases missing.symm.trans activated
  · next entered known =>
      rw [dite_eq_left (late entered known)]

/-- The time of an event that is over cannot run out. -/
theorem expire_over {state : (app leaks).State} (quiet : Quiet state) (event : graph.EventId)
    (over : result state.config event ≠ none) :
    (app leaks).environment state (.expire event) = PMF.pure state := by
  have done : ¬ state.config.cut.Ready event := fun ready => over (result_eq_none.mpr ready.1)
  change (environmentStep deadlines state (.expire event)).map State.drain = _
  rw [environmentStep, EventGraphRuntime.expire, dite_eq_right done, PMF.pure_map,
    state.drain_eq_of_clear quiet]

theorem tick_result {state : (app leaks).State} (quiet : Quiet state) :
    (app leaks).environment state .advanceClock =
      PMF.pure { state with clock := state.clock + 1 } :=
  reactiveApplication_tick_eq_pure deadlines leaks state quiet

/-- What a player does before its packet is in a block leaves the results as they were. -/
theorem submit_result {state : (app leaks).State} (kept : Kept state) (quiet : Quiet state)
    (who : Player) (material : (app leaks).Submission) :
    Kept ((app leaks).submit state who material) ∧
      Quiet ((app leaks).submit state who material) ∧
      ((app leaks).submit state who material).config = state.config ∧
      ((app leaks).submit state who material).publicView = state.publicView := by
  have config : ((app leaks).submit state who material).config = state.config :=
    (submitStep_config _ who material.call.packet).trans
      (material.call.register_facts who state).1
  have view : ((app leaks).submit state who material).publicView = state.publicView :=
    (submitStep_publicView _ who material.call.packet).trans
      (material.call.register_facts who state).2
  have timers : ((app leaks).submit state who material).activatedAt = state.activatedAt :=
    congrArg PublicView.activatedAt view
  have clock : ((app leaks).submit state who material).clock = state.clock :=
    congrArg PublicView.clock view
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, config, view⟩
  · rw [config, timers]; exact kept.started
  · rw [config, timers]; exact kept.live
  · rw [timers]; exact kept.timed
  · rw [clock, config]; exact kept.settled
  · rw [config]; exact kept.disqualified
  · rw [config]; exact kept.faithful
  · unfold Quiet State.AutomaticReady
    rw [config]
    exact quiet

end Vegas.Examples.GuessingGame
