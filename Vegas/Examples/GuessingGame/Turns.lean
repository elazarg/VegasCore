module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveRoundTrace
public import Vegas.Examples.GuessingGame.Values
public import Vegas.Pending.ReactiveBoundedHandles
public import Vegas.Pending.ReactiveOpeningWindow
public import Vegas.Pending.ReactivePolicy
public import Vegas.Pending.ReactiveSelectionObservation

@[expose] public section

/-! # What a turn of a player achieves

If the next block takes the packet that a player sends, then the player knows what the contract
makes of it: this depends only on what the player has seen and done
(`Vegas.Examples.GuessingGame.settled_congr`). A player can commit to a bit at a turn in time
(`Vegas.Examples.GuessingGame.settled_commit`), and later it can open its commitment
(`Vegas.Examples.GuessingGame.settled_open`). The clients `plan` do just this: they are silent for
some turns, then they commit, and at the turns after that they open.
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks}

/-! ## A packet and the block that takes it -/

/-- The state of the contract once a player has responded and the next block has taken its
packet. -/
def settled (e : (app leaks).Execution) (who : Player) (action : (app leaks).Action) :
    EventGraphRuntime.State graph :=
  match action.transmission with
  | none => e.application
  | some material =>
      let state := (app leaks).submit e.application who material
      ((app leaks).handle state ⟨(who, e.network.nextSerial who),
        (app leaks).packet state who (e.network.known who) material⟩).getD state

/-- **The block after a response takes it**, if the player had no other packet waiting. -/
theorem block_settles {e next : (app leaks).Execution} (books : Books e) {who : Player}
    (clear : e.network.waiting who = 0) (action : (app leaks).Action)
    (moved : next ∈ ((e.respond (app leaks) who action).environmentStep (app leaks)
      ((app leaks).includeLatest who
        ((e.respond (app leaks) who action).observeEnvironment (app leaks)))).support) :
    next.application = settled e who action := by
  rcases action with ⟨_ | material⟩
  · rw [(app leaks).includeLatest_of_none (execution := e.respond (app leaks) who ⟨none⟩)
      (MessageNetwork.waiting_eq_zero.mp clear)] at moved
    simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at moved
    cases (PMF.mem_support_pure_iff _ _).mp moved
    rfl
  · rw [(app leaks).includeLatest_after_submit] at moved
    simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at moved
    cases (PMF.mem_support_pure_iff _ _).mp moved
    change ((e.respond (app leaks) who ⟨some material⟩).includePending (app leaks)
      (who, e.network.nextSerial who)).application = _
    have lookup := books.serials.lookup_submit who
      ((app leaks).packet ((app leaks).submit e.application who material) who
        (e.network.known who) material)
    change (e.respond (app leaks) who ⟨some material⟩).network.lookup _ = some _ at lookup
    unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
    simp only [lookup]
    rfl

/-- **A player knows what becomes of its packet.** -/
theorem settled_congr {e f : (app leaks).Execution} (first : Books e) (second : Books f)
    {who : Player} (logs : f.logs who = e.logs who)
    (view : f.observe (app leaks) who = e.observe (app leaks) who) (action : (app leaks).Action) :
    (settled f who action).playerView who = (settled e who action).playerView who := by
  have own : f.application.playerView who = e.application.playerView who :=
    congrArg ReactiveApplication.PlayerView.application view
  rcases action with ⟨_ | material⟩
  · exact own
  · have serial : f.network.nextSerial who = e.network.nextSerial who := by
      rw [second.serial who, first.serial who, logs]
    have known : f.network.known who = e.network.known who := by
      rw [(app leaks).known_from_recall f who second.inputs,
        (app leaks).known_from_recall e who first.inputs, logs]
      exact congrArg (fun messages : MessageNetwork.PlayerView Player (app leaks).Payload =>
        (app leaks).outputs (e.logs who) ++ messages.leaked ++ messages.ledger)
          (congrArg ReactiveApplication.PlayerView.messages view)
    have submitted := submit_playerView_congr deadlines leaks f.application e.application who
      material own
    have packet := packet_playerView_congr deadlines leaks f.application e.application who
      (e.network.known who) material own
    unfold settled
    simp only [serial, known]
    change State.playerView (Option.getD ((app leaks).handle _ ⟨_, _⟩) _) who = _
    rw [show (app leaks).packet ((app leaks).submit f.application who material) who
      (e.network.known who) material = _ from packet]
    generalize (app leaks).packet ((app leaks).submit e.application who material) who
      (e.network.known who) material = payload
    simp only [reactiveApplication_handle]
    split
    · have handled := handle_playerView_congr_of_sender deadlines _ _ who
        ⟨(who, e.network.nextSerial who), payload.call⟩ submitted rfl
      cases left : EventGraphRuntime.handle deadlines
          ((app leaks).submit f.application who material)
          ⟨(who, e.network.nextSerial who), payload.call⟩ <;>
        cases right : EventGraphRuntime.handle deadlines
          ((app leaks).submit e.application who material)
          ⟨(who, e.network.nextSerial who), payload.call⟩ <;>
        rw [left, right] at handled
      · exact submitted
      · cases handled
      · cases handled
      · exact State.drain_playerView_congr _ _ who (Option.some.inj handled)
    · exact submitted

/-- What a player can tell from its view of the contract. -/
theorem view_facts {first second : EventGraphRuntime.State graph} {who : Player}
    (same : first.playerView who = second.playerView who) :
    result first.config (commit who) = result second.config (commit who) ∧
      (∀ p, result first.config (reveal p) = result second.config (reveal p)) ∧
      (∀ event, result first.config event = none ↔ result second.config event = none) ∧
      (who = bob → bitOf first.config = bitOf second.config) := by
  have observed := first.playerView_observation_eq second who same
  have store : graph.playerStore who first.config.store =
      graph.playerStore who second.config.store :=
    congrArg EventPlayerObservation.store observed
  have cells (field : graph.Field) (visible : graph.fieldVisibleTo who field) :
      first.config.store field = second.config.store field :=
    (graph.playerStore_of_visible who first.config.store field visible).symm.trans
      ((congrFun store field).trans
        (graph.playerStore_of_visible who second.config.store field visible))
  have cut := cut_eq_of_completionOrder_eq first.config second.config
    (congrArg EventPlayerObservation.completionOrder observed)
  refine ⟨?_, fun p => ?_, fun event => ?_, ?_⟩
  · exact congrArg (Option.map (cast (value_eq (commit who)))) (cells (.inr (commit who))
      (by cases who <;> decide))
  · exact congrArg (Option.map (cast (value_eq (reveal p)))) (cells (.inr (reveal p))
      (by cases who <;> cases p <;> decide))
  · rw [result_eq_none, result_eq_none, cut]
  · rintro rfl
    exact Option.some.inj (cells (.inl bitInput) (by decide))

/-! ## The histories of the ledger -/

/-- The game tree of the ledger. -/
abbrev tree (risk : Set.Icc (0 : ℝ) 1) (leaks : Leaks) :=
  (menu leaks).protocol (initial leaks) horizon (scheduler risk leaks)

/-- The situations that the players can reach. -/
abbrev Legal (risk : Set.Icc (0 : ℝ) 1) (control : (app leaks).Control) : Prop :=
  Nonempty ((tree risk leaks).Trace (some control))

theorem Legal.onSchedule {control : (app leaks).Control} (legal : Legal risk control) :
    OnSchedule control :=
  legal.elim fun trace => (GuessingGame.onSchedule (risk := risk)).history (initial leaks) horizon
    (fun state member => by
      rw [initial_eq] at member
      obtain ⟨bit, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp member
      exact onSchedule_begin bit) ((menu leaks).toRawTrace _ _ _ trace) control rfl

/-- The handles that the contract knows are within the bounds of the menu. -/
theorem Legal.handles {control : (app leaks).Control} (legal : Legal risk control) :
    bounds.AcceptedHandles control.execution.application :=
  legal.elim fun trace => (bounds.executionHandles_raw_history deadlines leaks
    (setup.initialDistribution.map setup.eventInputs) horizon (scheduler risk leaks)
    ((congrArg (fun law => ((menu leaks).protocol law horizon (scheduler risk leaks)).Trace
      (some control)) (PMF.map_comp _ _ _).symm).mp trace)).1

/-- At its turn a player has no packet waiting. -/
theorem Legal.clear {remaining : ℕ} {who : Player} {e : (app leaks).Execution}
    (legal : Legal risk ⟨remaining, some who, e⟩) : e.network.waiting who = 0 :=
  Nat.le_zero.mp ((legal.onSchedule.waiting who).trans (ite_eq_left rfl).le)

/-! ## Clients that commit once and then open -/

/-- Commit to a bit. -/
def commitAction (who : Player) (view : (app leaks).PlayerView) (bit : Bool) :
    (app leaks).Action :=
  match reactiveFreshSlot view.application with
  | some serial => reactiveBinding deadlines leaks who (commit who) .bool (.success bit) serial
  | none => ⟨none⟩

/-- Open the commitment that the contract knows. -/
def openAction (who : Player) (view : (app leaks).PlayerView) : (app leaks).Action :=
  match view.application.publicView.accepted (.inr (commit who)),
      (commitment who).get? view.application.observation.store with
  | some handle, some (.success bit) =>
      windowOpening deadlines leaks (reveal who) handle ⟨.bool, bit⟩
  | _, _ => ⟨none⟩

/-- A player that is silent for `start` turns, commits to a bit at the next one, and opens at the
turns after that. -/
def plan (who : Player) (start : ℕ) (guess : (app leaks).PlayerView → Bool) :
    (app leaks).Policy := fun past view =>
  PMF.pure (if past.length < start then ⟨none⟩
    else if past.length = start then commitAction who view (guess view) else openAction who view)

theorem accepted_result {state next : (app leaks).State} (kept : Kept state)
    {message : Message Player (app leaks).Payload} {event : graph.EventId}
    (accepted : (app leaks).handle state message = some next)
    (named : message.payload.call.event? graph = some event) :
    ∃ value, Effect state message.sender message.payload.call event value ∧
      result next.config event = some value := by
  obtain ⟨actual, value, effect, _, _, _, _, update⟩ := handle_result kept accepted
  have same : actual = event := by
    rcases effect.cases with ⟨_, handle, call, _⟩ | ⟨_, handle, bit, call, _⟩ <;>
      · rw [call] at named
        exact Option.some.inj named
  subst same
  exact ⟨value, effect, update.keeps (Function.update_self ..)⟩

/-- **A commitment in time is accepted.** -/
theorem settled_commit {e : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) (books : Books e) {who : Player}
    (open_ : result e.application.config (commit who) = none) (early : e.application.clock < 2)
    (bit : Bool) : result (settled e who
      (commitAction who (e.observe (app leaks) who) bit)).config (commit who) =
        some (.success bit) := by
  obtain ⟨serial, _, chosen⟩ := reactiveFreshSlot_le_recall deadlines leaks e who books.slots
  have fresh : e.application.candidates.lookup (who, .prepared serial) = .fresh :=
    reactiveFreshSlot_spec _ serial chosen
  have action : commitAction who (e.observe (app leaks) who) bit =
      reactiveBinding deadlines leaks who (commit who) .bool (.success bit) serial := by
    unfold commitAction
    rw [show reactiveFreshSlot (e.observe (app leaks) who).application = _ from chosen]
  rw [action]
  let material : (app leaks).Submission :=
    bindingSubmission who (commit who) .bool (.success bit) serial
  obtain ⟨kept', _, config, view⟩ := submit_result kept quiet who material
  let state := (app leaks).submit e.application who material
  let message : Message Player (app leaks).Payload := ⟨(who, e.network.nextSerial who),
    (app leaks).packet state who (e.network.known who) material⟩
  have ready : e.application.config.cut.Ready (commit who) :=
    commit_ready (result_eq_none.mp open_)
  have call : message.payload.call = .commitment (commit who) (who, .prepared serial) := rfl
  have valid : message.payload.tokenValid = true :=
    (WitnessedPacket.tokenValid_iff _).mpr ⟨commit who, rfl,
      (reactiveApplication_packet_token deadlines leaks e.application who
        (e.network.known who) material).trans
        (PublicView.tokenFor_of_eventReady _ _ (commit who) rfl
          ((State.publicView_eventReady _ _).mpr ready))⟩
  have active : who ∉ state.config.defaulted := by
    intro excluded
    rcases kept'.excluded who excluded with failed | failed
    · rw [config, open_] at failed
      cases failed
    · rw [config] at failed
      have over := result_ne_none.mp (failed ▸ Option.some_ne_none _)
      exact result_eq_none.mp open_ (e.application.config.cut.predecessor_closed over
        ((mem_reveal_predecessors who _).mpr ⟨who, rfl⟩))
  have tables : state.accepted = e.application.accepted := congrArg PublicView.accepted view
  have vacant : state.accepted (.inr (commit who)) = none := by
    rw [tables]
    cases installed : e.application.accepted (.inr (commit who)) with
    | none => rfl
    | some handle =>
        exact absurd (books.binding.toAssociationInvariant.accepted_complete _ handle installed)
          (result_eq_none.mp open_)
  have unused : state.HandleUnused (who, .prepared serial) := by
    intro field installed
    rw [tables] at installed
    exact books.binding.accepted_fixed field _ installed fresh
  have timely : state.WithinDeadline deadlines (commit who) := by
    unfold State.WithinDeadline
    rw [kept'.started who (by rw [config]; exact open_)]
    have clock : state.clock = e.application.clock := congrArg PublicView.clock view
    change state.clock - 0 < _
    rw [clock]
    have two : deadlines.duration (commit who) = 2 := by cases who <;> rfl
    omega
  have native := handle_commitment_eq deadlines state (who, e.network.nextSerial who) (commit who)
    (who, .prepared serial) who .bool (output_commit who) (code_commit who) (node_commit who)
    (by rw [config]; exact ready) timely active rfl rfl vacant unused
  obtain ⟨next, accepted⟩ : ∃ next, (app leaks).handle state message = some next := by
    rw [reactiveApplication_handle_of_tokenValid deadlines leaks state message valid]
    exact ⟨_, congrArg (Option.map State.drain) native⟩
  obtain ⟨value, effect, known⟩ := accepted_result kept' accepted (event := commit who) rfl
  change result ((app leaks).handle state message |>.getD state).config _ = _
  rw [accepted, Option.getD_some, known]
  rcases effect.cases with ⟨_, handle, called, same⟩ | ⟨impossible, _⟩
  · cases called
    rw [same]
    exact congrArg some (submit_commitment_bindingResult e.application who (commit who) .bool
      (.success bit) serial fresh)
  · exact absurd impossible (commit_ne_reveal _ _)

/-- **A player can open its commitment** once all commitments are over. -/
theorem settled_open {e : (app leaks).Execution} (kept : Kept e.application)
    (quiet : Quiet e.application) (books : Books e) {who : Player} {bit : Bool}
    (committed : result e.application.config (commit who) = some (.success bit))
    (all : ∀ p, result e.application.config (commit p) ≠ none)
    (open_ : result e.application.config (reveal who) = none) (early : e.application.clock ≤ 2) :
    result (settled e who (openAction who (e.observe (app leaks) who))).config (reveal who) =
      some (.success bit) := by
  have stored := (stored_eq e.application.config who).trans committed
  obtain ⟨handle, installed, owner, prepared⟩ :=
    books.binding.success_provenance (commitment who) bit stored
  have action : openAction who (e.observe (app leaks) who) =
      windowOpening deadlines leaks (reveal who) handle ⟨.bool, bit⟩ := by
    have seen : (commitment who).get? (e.observe (app leaks) who).application.observation.store =
        some (.success bit) :=
      (FieldRef.get?_playerStore (commitment who) who _ rfl).trans stored
    unfold openAction
    rw [seen, show (e.observe (app leaks) who).application.publicView.accepted
      (.inr (commit who)) = some handle from installed]
  rw [action]
  let material : (app leaks).Submission :=
    disclosureSubmission (.opening (reveal who) handle ⟨.bool, bit⟩)
  obtain ⟨kept', _, config, view⟩ := submit_result kept quiet who material
  let state := (app leaks).submit e.application who material
  let message : Message Player (app leaks).Payload := ⟨(who, e.network.nextSerial who),
    (app leaks).packet state who (e.network.known who) material⟩
  have ready : e.application.config.cut.Ready (reveal who) :=
    reveal_ready (result_eq_none.mp open_) fun p => result_ne_none.mp (all p)
  have valid : message.payload.tokenValid = true :=
    (WitnessedPacket.tokenValid_iff _).mpr ⟨reveal who, rfl,
      (reactiveApplication_packet_token deadlines leaks e.application who
        (e.network.known who) material).trans
        (PublicView.tokenFor_of_eventReady _ _ (reveal who) rfl
          ((State.publicView_eventReady _ _).mpr ready))⟩
  have active : who ∉ state.config.defaulted := by
    intro excluded
    rcases kept'.excluded who excluded with failed | failed
    · rw [config, committed] at failed
      cases failed
    · rw [config, open_] at failed
      cases failed
  have tables : state.accepted = e.application.accepted := congrArg PublicView.accepted view
  have timely : state.WithinDeadline deadlines (reveal who) := by
    unfold State.WithinDeadline
    obtain ⟨time, activated⟩ := Option.isSome_iff_exists.mp
      (kept'.live (reveal who) (by rw [config]; exact ready))
    rw [activated]
    have clock : state.clock = e.application.clock := congrArg PublicView.clock view
    change state.clock - time < _
    rw [clock]
    have three : deadlines.duration (reveal who) = 3 := by cases who <;> rfl
    omega
  have native := handle_opening_eq deadlines state (who, e.network.nextSerial who) (reveal who)
    handle who .bool (commitment who) [] (output_reveal who) (code_reveal who) (node_reveal who)
    (by rw [config]; exact ready) timely active rfl owner (by rw [tables]; exact installed) bit
    prepared (by rw [config]; exact stored) (.success bit) (by
      unfold EventCode.resolveOutput?
      rw [config, stored]
      rfl)
  obtain ⟨next, accepted⟩ : ∃ next, (app leaks).handle state message = some next := by
    rw [reactiveApplication_handle_of_tokenValid deadlines leaks state message valid]
    exact ⟨_, congrArg (Option.map State.drain) native⟩
  obtain ⟨value, effect, known⟩ := accepted_result kept' accepted (event := reveal who) rfl
  change result ((app leaks).handle state message |>.getD state).config _ = _
  rw [accepted, Option.getD_some, known]
  rcases effect.cases with ⟨impossible, _⟩ | ⟨_, _, actual, _, same, bound⟩
  · exact absurd impossible.symm (commit_ne_reveal _ _)
  · rw [config] at bound
    rw [same]
    exact bound.symm.trans committed

end Vegas.Examples.GuessingGame
