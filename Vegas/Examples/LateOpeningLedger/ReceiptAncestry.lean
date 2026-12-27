module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.MatchingReceipt
public import Interaction.ReactiveRecallAncestry

@[expose] public section

/-! # Earlier sender decisions on arbitrary successful receipt histories -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
local notation "protocol" q => menu.protocol initial horizon (scheduler q)

/-- If the ledger has no receipt when Alice may first send late, then she was silent before. -/
theorem idle_origin (q : Chance) (e : app.Execution)
    (trace : (app.protocol initial horizon (scheduler q)).Trace (some ⟨23, none, e⟩))
    (empty : e.receipts = []) :
    ∃ bit label, e = firstLateIdle bit label := by
  let fallback : Player → app.Policy := fun _ _ _ => PMF.pure ⟨none⟩
  let p := ReactiveApplication.anchoredPolicy e fallback
  have path := (app.mem_roundsFrom_anchoredPolicy_of_trace initial horizon (scheduler q)
    fallback trace).2
  obtain ⟨s, init, run⟩ := (PMF.mem_support_bind_iff ..).1 path
  obtain ⟨src, valid, rfl⟩ := mem_serviceInitialDistribution.1 init
  obtain ⟨bit, label, rfl⟩ := (initialDistribution_support _).1 valid
  let start := initialExecution bit label
  let active := recorded start (.activate alice) start.application
  change e ∈ (app.runRounds (scheduler q) p 3 start).support at run
  obtain ⟨next, first, tail⟩ := (PMF.mem_support_bind_iff ..).1 run
  rw [fixed_round q p start active 0 (.activate alice) rfl rfl (recorded_activation start)]
    at first
  obtain ⟨⟨_ | material⟩, _, rfl⟩ := (PMF.mem_support_map_iff ..).1 first
  · let quiet := protectedSilent bit label
    let w := recorded quiet .wait quiet.application
    have wait := fixed_round q p quiet w 1 .wait rfl rfl (recorded_wait quiet)
    have tick := fixed_round q p w (firstLateIdle bit label) 2 (.application .advanceClock)
      rfl rfl (recorded_clock w rfl)
    change e ∈ (app.runRounds (scheduler q) p 2 quiet).support at tail
    change app.round (scheduler q) p quiet = PMF.pure w at wait
    change app.round (scheduler q) p w = PMF.pure (firstLateIdle bit label) at tick
    rw [ReactiveApplication.runRounds, wait, PMF.pure_bind, ReactiveApplication.runRounds,
      tick, PMF.pure_bind] at tail
    exact ⟨bit, label, (PMF.mem_support_pure_iff ..).1 tail⟩
  · let sent := active.respond app alice ⟨some material⟩
    let entry := (sent.logs alice).getLast (by simp [sent, ReactiveApplication.Execution.respond])
    have member : entry ∈ sent.logs alice := List.getLast_mem _
    let ok := fun z : app.Execution => entry ∈ z.logs alice
    have inv : app.PolicyInvariant p ok := by
      constructor
      · intro x i act valid _
        exact (app.respond_recall_prefix x i alice act).subset valid
      · intro x y cmd valid moved
        change entry ∈ y.logs alice
        rwa [app.environmentStep_recall x y cmd moved]
    have saved := inv.runRounds (scheduler q) 2 sent e member tail
    have emitted : entry.emitted = some _ := rfl
    have clock : entry.beforeView.application.publicView.clock = 0 := rfl
    have clk := clock_history q ⟨23, none, e⟩ trace
    have pos := command_budget q ⟨23, none, e⟩ trace
    change 23 + e.environmentRecall.length = 26 at pos
    change e.application.clock = clockAt e.environmentRecall.length at clk
    rw [show e.environmentRecall.length = 3 by omega] at clk
    obtain ⟨_, received⟩ := protected_submission_receipt q _ trace alice entry saved _ emitted
      (Or.inr clock) (by rw [clock]; exact clk.symm ▸ (by decide : 0 < clockAt 3))
    rw [empty] at received
    cases received

private theorem sender_origin (q : Chance) {s : app.ProtocolState} (t : (protocol q).Trace s)
    (e : app.Execution) (atTurn : s = some ⟨22, some alice, e⟩) (clear : e.receipts = []) :
    ∃ bit label, e = firstLateDecision bit label := by
  match s, t, atTurn with
  | _, .start, bad => cases bad
  | _, .extend (source := older) prior joint _ reached, eq =>
    subst eq
    obtain ⟨before, source, _, _⟩ := app.transition_decision_predecessor initial horizon
      (scheduler q) joint reached
    subst source
    have budget := command_budget q _ (menu.toRawTrace _ _ _ prior)
    change 23 + before.environmentRecall.length = 26 at budget
    have selected : scheduler q before.environmentRecall (before.observeEnvironment app) =
        PMF.pure (.activate alice) := by
      change command q before.environmentRecall.length _ = _
      rw [show before.environmentRecall.length = 3 by omega]; rfl
    change _ ∈ ((scheduler q before.environmentRecall _).bind _).support at reached
    rw [selected, PMF.pure_bind, recorded_activation, PMF.pure_map] at reached
    cases (PMF.mem_support_pure_iff ..).1 reached
    obtain ⟨b, l, rfl⟩ := idle_origin q before (menu.toRawTrace _ _ _ prior) clear
    exact ⟨b, l, rfl⟩

private theorem sender_ancestor (q : Chance) (leaf : (protocol q).History)
    (c : app.Control) (state : leaf.state = some c) (past : c.remaining ≤ 22) :
    ∃ root : (protocol q).History, ∃ e, (protocol q).HistoryReaches root leaf ∧
      root.state = some ⟨22, some alice, e⟩ := by
  let E := protocol q
  let wanted := ∃ root : E.History, ∃ e, E.HistoryReaches root leaf ∧
    root.state = some ⟨22, some alice, e⟩
  have find {s} (t : E.Trace s) : E.HistoryReaches ⟨s, t⟩ leaf → ∀ ctrl : app.Control,
      s = some ctrl → ctrl.remaining ≤ 22 → wanted := by
    induction t with
    | start => intro _ ctrl eq; cases eq
    | @extend source target prior joint legal reached ih =>
      intro tail ctrl eq below
      subst target
      have anc := ExecutionProtocol.HistoryReaches.step E (start := ⟨source, prior⟩)
        legal reached tail
      change some ctrl ∈ (app.transition initial horizon (scheduler q) source joint).support
        at reached
      cases source with
      | none =>
        obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff ..).1 reached
        cases Option.some.inj same
        exact (by decide : ¬ 26 ≤ 22) below |>.elim
      | some prev =>
        by_cases old : prev.remaining ≤ 22
        · exact ih anc prev rfl old
        rcases prev with ⟨n, actor, e⟩
        cases actor with
        | some who =>
          cases Option.some.inj ((PMF.mem_support_pure_iff ..).1 reached)
          exact (old below).elim
        | none =>
          cases n with
          | zero => exact (old (Nat.zero_le _)).elim
          | succ n =>
            obtain ⟨cmd, chosen, branch⟩ := (PMF.mem_support_bind_iff ..).1 reached
            obtain ⟨z, _, eq⟩ := (PMF.mem_support_map_iff ..).1 branch
            cases Option.some.inj eq
            change n ≤ 22 at below
            change ¬ n + 1 ≤ 22 at old
            obtain rfl : n = 22 := by omega
            have budget := command_budget q _ (menu.toRawTrace _ _ _ prior)
            change 23 + e.environmentRecall.length = 26 at budget
            change cmd ∈ (command q e.environmentRecall.length _).support at chosen
            rw [show e.environmentRecall.length = 3 by omega] at chosen
            obtain rfl := (PMF.mem_support_pure_iff ..).1 chosen
            exact ⟨_, z, tail, rfl⟩
  exact find leaf.trace (ExecutionProtocol.HistoryReaches.refl E _) c state past

private theorem ancestor_graph_steps (q : Chance) {x y : (protocol q).History} {fuel : Nat}
    (path : (protocol q).ReachesWithin fuel x y) (before after : app.Control)
    (starts : x.state = some before) (ends : y.state = some after) :
    Relation.ReflTransGen Config.Step before.execution.application.config
      after.execution.application.config := by
  induction path generalizing before with
  | refl => cases Option.some.inj (starts.symm.trans ends); exact .refl
  | @step n root leaf joint legal next moved tail ih =>
    have step := moved
    change next ∈ (app.transition initial horizon (scheduler q) root.state joint).support at step
    rw [starts] at step
    obtain ⟨middle, eq, _⟩ := app.transition_recall_prefix initial horizon (scheduler q)
      before next joint step
    rw [eq] at step
    exact (reactive_protocol_graph_steps deadlines leaks initial horizon (scheduler q) before
      middle joint step).trans (ih middle eq ends)

/-- Every raw history compatible with a successful receipt descends from the
canonical first late decision for its actual bit and private label. The statement
covers histories with zero limiting reach and arbitrary earlier response syntax. -/
theorem successful_receipt_ancestor (q : Chance) (bit : Bool) (rep : Fin 3) (slot : Fin 2)
    (site : (model q).InformationSite bob) (info : site.1 = some
      ([bobObservationRecord bit rep (slot == 0)], (afterExpiry bit rep slot true).observe app bob))
    (h : (model q).InformationHistory bob site.1) :
    ∃ root : (protocol q).History, (protocol q).HistoryReaches root h.1 ∧
      root.state = some ⟨22, some alice, firstLateDecision bit (stateLabel h.1.state)⟩ := by
  obtain ⟨before, _, view, logs, final, _⟩ := receiver_history_origin q bit rep slot true site
    info h
  let endExec := recorded before (.activate bob) before.application
  let last : app.Control := ⟨14, some bob, endExec⟩
  let entry := bobObservationRecord bit rep (slot == 0)
  have mem : entry ∈ last.execution.logs bob := by
    change entry ∈ before.logs bob
    rw [logs]; simp [entry]
  obtain ⟨interim, c, ⟨later, toLeaf⟩, stored, called, remembered⟩ :=
    menu.recorded_response_ancestor initial horizon (scheduler q) h.1 last final bob entry mem
  have raw := stored ▸ menu.toRawTrace initial horizon (scheduler q) interim.trace
  have budget := command_budget q c raw
  change c.remaining + c.execution.environmentRecall.length = 26 at budget
  have active := active_cursor q c raw bob called
  have past : c.remaining ≤ 22 := by
    rcases active with ⟨bad, _⟩ | ⟨_, pos | ⟨pos, _⟩⟩
    · cases bad
    · simp only [Finset.mem_insert, Finset.mem_singleton] at pos
      omega
    · omega
  obtain ⟨root, e, ⟨n, toBob⟩, starts⟩ := sender_ancestor q interim c stored past
  have empty := congrArg ReactiveApplication.PlayerView.receipts remembered
  change [] = c.execution.receipts at empty
  have receipts := app.reaches_receipts_prefix initial horizon (scheduler q)
    (menu.toRawReachesWithin initial horizon (scheduler q) toBob) _ _ starts stored
  change e.receipts <+: c.execution.receipts at receipts
  rw [← empty] at receipts
  obtain ⟨b, l, same⟩ := sender_origin q root.trace e starts (List.prefix_nil.mp receipts)
  subst e
  have ancestry := toBob.trans toLeaf
  have graph := ancestor_graph_steps q ancestry _ last starts final
  have keepBit := Config.Step.path_store_of_some graph (.inl aliceInput) (.success b) rfl
  have keepLabel := Config.Step.path_store_of_some graph (.inl labelInput) (labelValue l) rfl
  have showBit := congrArg (fun v : app.PlayerView =>
    v.application.publicView.observation.store (.inr aliceEvent)) view
  change nativeGraph.publicStore before.application.config.store (.inr aliceEvent) =
    nativeGraph.publicStore (afterExpiry bit rep slot true).application.config.store
      (.inr aliceEvent) at showBit
  rw [nativeGraph.publicStore_of_public _ _ (by decide),
    nativeGraph.publicStore_of_public _ _ (by decide)] at showBit
  have published := showBit.trans (expiry_publication bit rep slot true)
  have rawLast := final ▸ menu.toRawTrace initial horizon (scheduler q) h.1.trace
  obtain ⟨_, inv⟩ := (completion_phase_history q last rawLast).invariant
  have bound := inv.reachable.publication_binding aliceEvent alice .bool aliceBinding []
    rfl rfl bit published
  change last.execution.application.config.store (.inl aliceInput) = some (.success bit) at bound
  obtain rfl := PublicationResult.success.inj (Option.some.inj (bound.symm.trans keepBit))
  have label : stateLabel h.1.state = l := by
    rw [final]
    apply Fin.ext
    change (last.execution.application.config.inputs labelInput : Label).val.toNat = l.val
    have eq := congrArg (fun k : Label => k.val.toNat) (Option.some.inj keepLabel)
    simpa [labelValue] using eq
  exact ⟨root, ⟨_, ancestry⟩, label.symm ▸ starts⟩

end Vegas.Examples.LateOpeningLedger
