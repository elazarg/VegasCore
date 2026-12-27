module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.WaitingGame.Values
public import Vegas.Ledger.Response.OpeningWindow
public import Interaction.MessageRetention
public import Interaction.ReactiveOwnerSelection

@[expose] public section

/-! # Clients that send only their opening

`openFrom t` is silent for `t` turns, and then sends the opening of its commitment once. Its
deposit is safe, and the contract accepts its opening as soon as it is in a block
(`Vegas.Examples.WaitingGame.include_opening`). The client `answer t policy` follows a given policy
until the other player has published, and then it opens. All four deviations in the analysis of the
waiting game are of these two forms.
-/

noncomputable section

namespace Vegas.Examples.WaitingGame

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

variable {leaks : Leaks}

abbrev handle (who : Player) : Handle graph := (who, .initial (sealed who))

/-- A player's opening of its commitment. -/
def opening (who : Player) : (app leaks).Action :=
  windowOpening deadlines leaks (reveal who) (handle who) ⟨.bool, true⟩

/-- The first packet of a player, if it is the opening. -/
def openingMessage (who : Player) : Message Player (app leaks).Payload :=
  ⟨(who, 0), ⟨.opening (reveal who) (handle who) ⟨.bool, true⟩,
    some ⟨handle who, ⟨.bool, true⟩⟩, some ⟨reveal who⟩⟩⟩

theorem opening_packet {state : (app leaks).State} (kept : Kept state) (who : Player)
    (known : List (Message Player (app leaks).Payload)) :
    (app leaks).packet state who known
      (disclosureSubmission (.opening (reveal who) (handle who) ⟨.bool, true⟩)) =
      (openingMessage (leaks := leaks) who).payload := by
  rw [windowOpening_packet deadlines leaks who (reveal who) (handle who) _ _ known rfl
    (kept.bit who), PublicView.tokenFor_eq_some _ _ (reveal who) rfl fun prior member => by
      rw [reveal_predecessors] at member
      exact absurd member (Finset.notMem_empty _)]
  rfl

/-- The contract accepts the opening of a player without a result. -/
theorem handle_openingMessage {state : (app leaks).State} (kept : Kept state) (who : Player)
    (open_ : result state.config who = none) (timely : state.clock < 2) :
    ((app leaks).handle state (openingMessage who)).isSome := by
  rw [reactiveApplication_handle_of_tokenValid deadlines leaks _ _ (by cases who <;> rfl)]
  have active : who ∉ state.config.disqualified := fun disqualified => by
    have failed := (kept.disqualified who).mp disqualified
    rw [open_] at failed
    cases failed
  have within : state.WithinDeadline deadlines (reveal who) := by
    unfold State.WithinDeadline
    rw [kept.entered who open_]
    exact timely
  change ((EventGraphRuntime.handle deadlines state
    ⟨(who, 0), .opening (reveal who) (handle who) ⟨.bool, true⟩⟩).map State.drain).isSome
  rw [handle_opening_eq deadlines state (who, 0) (reveal who) (handle who) who .bool
    (commitment who) [] (output_reveal who) (code_reveal who) (node_reveal who)
    (Kept.ready open_) within active rfl rfl (kept.handle who) true (kept.bit who)
    (kept.stored who) (.success true) (by
      unfold EventCode.resolveOutput?
      rw [kept.stored who]
      rfl)]
  rfl

/-- A player that is silent for `t` turns, and then sends its opening once. -/
def openFrom (who : Player) (t : ℕ) : (app leaks).Policy := fun past _ =>
  PMF.pure (if t ≤ past.length ∧ (app leaks).outputs past = [] then opening who else ⟨none⟩)

/-- A player that follows a policy until the other player has published, and then plays the
client `openFrom`. -/
def answer (who : Player) (t : ℕ) (policy : (app leaks).Policy) : (app leaks).Policy :=
    fun past view =>
  if reveal (!who) ∈ view.application.observation.completionOrder then openFrom who t past view
  else policy past view

theorem untried_iff {e : (app leaks).Execution} (recorded : e.InputRecall (app leaks))
    (who : Player) : Untried e who ↔ (app leaks).outputs (e.logs who) = [] := by
  rw [← recorded who, List.filter_eq_nil_iff]
  simp [Untried]

/-- A block either leaves a waiting opening where it is, or it gives the player a result. -/
theorem include_opening {e : (app leaks).Execution} (kept : Kept e.application) (who : Player)
    (open_ : result e.application.config who = none) (timely : e.application.clock < 2)
    (waiting : openingMessage who ∈ e.network.pending) (id : MessageId Player) :
    openingMessage who ∈ (e.includePending (app leaks) id).network.pending ∨
      result (e.includePending (app leaks) id).application.config who ≠ none := by
  unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
  cases found : e.network.lookup id with
  | none => exact .inl waiting
  | some message =>
      rcases MessagePool.mem_removeFirst_or_found id _ _ waiting with stays | chosen
      · exact .inl stays
      · obtain rfl : message = openingMessage who := Option.some.inj (found.symm.trans chosen)
        obtain ⟨next, accepted⟩ := Option.isSome_iff_exists.mp
          (handle_openingMessage kept who open_ timely)
        obtain ⟨_, _, update⟩ := handle_result kept accepted
        right
        simp only [accepted, Option.getD_some]
        rw [update]
        exact fun missing => Option.some_ne_none _
          ((Function.update_self (openingMessage (leaks := leaks) who).sender ..).symm.trans
            missing)

/-- What a player adds to the network with its first packet, the opening. -/
theorem respond_opening {e : (app leaks).Execution} (kept : Kept e.application) (who : Player)
    (first : e.network.nextSerial who = 0) :
    (e.respond (app leaks) who (opening who)).network.inputs =
        e.network.inputs ++ [openingMessage who] ∧
      (e.respond (app leaks) who (opening who)).network.pending =
        e.network.pending ++ [openingMessage who] := by
  have packet := opening_packet (submit_result kept who
    (disclosureSubmission (.opening (reveal who) (handle who) ⟨.bool, true⟩))).1 who
      (e.network.known who)
  have message : (⟨(who, e.network.nextSerial who), (app leaks).packet
      ((app leaks).submit e.application who
        (disclosureSubmission (.opening (reveal who) (handle who) ⟨.bool, true⟩))) who
      (e.network.known who)
      (disclosureSubmission (.opening (reveal who) (handle who) ⟨.bool, true⟩))⟩ :
        Message Player (app leaks).Payload) = openingMessage who := by
    rw [packet, first]
    rfl
  exact ⟨congrArg (e.network.inputs ++ [·]) message, congrArg (e.network.pending ++ [·]) message⟩

/-- What holds at each step for a player with a client `openFrom`, whatever the other one does. -/
structure Clean (who : Player) (t : ℕ) (c : (app leaks).Control) : Prop where
  schedule : OnSchedule c
  recorded : c.execution.InputRecall (app leaks)
  only : ∀ message ∈ c.execution.network.inputs, message.sender = who →
    message = openingMessage who
  waiting : ¬ Untried c.execution who → openingMessage who ∈ c.execution.network.pending ∨
    result c.execution.application.config who ≠ none
  sent : t < (c.execution.logs who).length → ¬ Untried c.execution who
  fresh : (c.execution.logs who).length ≤ t → Untried c.execution who

/-- The turns of one player are played by a client `openFrom`. -/
def PlaysOpenFrom (who : Player) (t : ℕ) (p : Player) (e : (app leaks).Execution)
    (action : (app leaks).Action) : Prop :=
  p = who → action = if t ≤ (e.logs who).length ∧ (app leaks).outputs (e.logs who) = [] then
    opening who else ⟨none⟩

theorem respond_inputs_silent (e : (app leaks).Execution) (who : Player) :
    (e.respond (app leaks) who ⟨none⟩).network = e.network ∧
      (e.respond (app leaks) who ⟨none⟩).application = e.application := ⟨rfl, rfl⟩

theorem clean (who : Player) (t : ℕ) :
    (app leaks).TurnInvariant (scheduler leaks) (PlaysOpenFrom who t) (Clean who t) where
  respond remaining p e action valid plays := by
    have schedule := onSchedule.respond remaining p e action valid.schedule trivial
    have recorded := (app leaks).respond_inputRecall e p action valid.recorded
    have config := (respond_kept valid.schedule.kept p action).2
    by_cases own : p = who
    · subst own
      have chosen := plays rfl
      split at chosen
      · next first =>
          have fresh : Untried e p := (untried_iff valid.recorded p).mpr first.2
          have serial := (valid.schedule.untried p fresh).1
          subst chosen
          obtain ⟨inputs, pending⟩ := respond_opening valid.schedule.kept p serial
          have added : openingMessage p ∈ e.network.inputs ++ [openingMessage p] :=
            List.mem_append_right _ (List.mem_singleton_self _)
          have tried : ¬ Untried (e.respond (app leaks) p (opening p)) p := fun quiet =>
            quiet (openingMessage p) (inputs ▸ added) rfl
          refine ⟨schedule, recorded, fun m member owned => ?_, fun _ => .inl ?_, fun _ => tried,
            fun short => ?_⟩
          · change m ∈ (e.respond (app leaks) p (opening p)).network.inputs at member
            rw [inputs] at member
            rcases List.mem_append.mp member with earlier | added
            · exact (fresh m earlier owned).elim
            · exact List.mem_singleton.mp added
          · change _ ∈ (e.respond (app leaks) p (opening p)).network.pending
            rw [pending]
            exact List.mem_append_right _ (List.mem_singleton_self _)
          · change ((e.respond (app leaks) p (opening p)).logs p).length ≤ t at short
            rw [respond_logs_length, ite_eq_left rfl] at short
            exact absurd first.1 (by omega)
      · next later =>
          subst chosen
          have count := respond_logs_length e p p ⟨none⟩
          rw [ite_eq_left rfl] at count
          refine ⟨schedule, recorded, valid.only, valid.waiting, fun long quiet => ?_,
            fun short => valid.fresh ?_⟩
          · have before : Untried e p := quiet
            refine later ⟨?_, (untried_iff valid.recorded p).mp before⟩
            change t < ((e.respond (app leaks) p ⟨none⟩).logs p).length at long
            omega
          · change ((e.respond (app leaks) p ⟨none⟩).logs p).length ≤ t at short
            change (e.logs p).length ≤ t
            omega
    · have other : who ≠ p := fun same => own same.symm
      have still : Untried (e.respond (app leaks) p action) who → Untried e who := by
        rcases action with ⟨_ | material⟩
        · exact id
        · exact fun quiet m member => quiet m (List.mem_append_left _ member)
      have more : Untried e who → Untried (e.respond (app leaks) p action) who := by
        rcases action with ⟨_ | material⟩
        · exact id
        · intro quiet m member
          rcases List.mem_append.mp member with earlier | added
          · exact quiet m earlier
          · obtain rfl := List.mem_singleton.mp added
            exact own
      have count := respond_logs_length e p who action
      rw [ite_eq_right other, Nat.add_zero] at count
      refine ⟨schedule, recorded, fun m member owned => ?_, fun tried => ?_, fun long quiet => ?_,
        fun short => more (valid.fresh ?_)⟩
      · rcases action with ⟨_ | material⟩
        · exact valid.only m member owned
        · rcases List.mem_append.mp member with earlier | added
          · exact valid.only m earlier owned
          · obtain rfl := List.mem_singleton.mp added
            exact (own owned).elim
      · change _ ∨ result (e.respond (app leaks) p action).application.config who ≠ none
        rw [config]
        rcases valid.waiting (fun quiet => tried (more quiet)) with waiting | over
        · exact .inl ((app leaks).respond_pending_mono e p action waiting)
        · exact .inr over
      · refine valid.sent ?_ (still quiet)
        change t < ((e.respond (app leaks) p action).logs who).length at long
        rwa [count] at long
      · change ((e.respond (app leaks) p action).logs who).length ≤ t at short
        rwa [count] at short
  environment remaining e next cmd valid chosen moved := by
    have schedule := onSchedule.environment remaining e next cmd valid.schedule chosen moved
    have inputs := (app leaks).environmentStep_inputs e next cmd moved
    have logs := (app leaks).environmentStep_recall e next cmd moved
    have same : Untried next who ↔ Untried e who := by unfold Untried; rw [inputs]
    refine ⟨schedule, (app leaks).environment_inputRecall e next cmd valid.recorded moved,
      fun m member => valid.only m (by rw [← inputs]; exact member), fun tried => ?_,
      fun long quiet => valid.sent (by rw [← logs]; exact long) (same.mp quiet),
      fun short => same.mpr (valid.fresh (by rw [← logs]; exact short))⟩
    change openingMessage who ∈ next.network.pending ∨ result next.application.config who ≠ none
    cases known : result e.application.config who with
    | some value =>
        have kept := ((lasting who value).environment remaining e next cmd
          ⟨valid.schedule, known⟩ chosen moved).2
        exact .inr (by rw [show result next.application.config who = _ from kept]
                       exact Option.some_ne_none _)
    | none =>
        have waiting := (valid.waiting fun quiet => tried (same.mpr quiet)).resolve_right
          (fun over => over known)
        rcases step_cases valid.schedule chosen moved with ⟨_, _, _, block⟩ | ⟨_, _, network, _⟩
        · obtain ⟨middle, reached, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
          cases cmd with
          | wait =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              exact .inl waiting
          | activate p =>
              obtain ⟨selected, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
              exact .inl waiting
          | «include» id =>
              cases (PMF.mem_support_pure_iff _ _).mp reached
              have position := block id.1 id.2 rfl
              refine include_opening valid.schedule.kept who known ?_ waiting id
              rw [show e.application.clock = _ from valid.schedule.clock]
              change hour e.environmentRecall.length < 2
              unfold Block at position
              split at position <;> rcases position with place | place <;> rw [place] <;> decide
          | application change =>
              obtain ⟨state, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp reached
              exact .inl waiting
        · rw [network]
          exact .inl waiting

/-- The deposit of a player with such a client is safe. -/
theorem Clean.no_charge {who : Player} {t : ℕ} {e : (app leaks).Execution}
    (clean : Clean who t ⟨0, none, e⟩)
    (trace : ((app leaks).protocol (initial leaks) horizon (scheduler leaks)).Trace
      ((app leaks).finished e)) :
    TerminalAudit.charge (app leaks).stateTraffic
      (countAudit deadlines leaks fun actual => PMF.pure actual) ((app leaks).finished e) who =
        0 := by
  have inputs := (app leaks).stateTraffic_inputs (initial leaks) horizon (scheduler leaks) trace
  change ((app leaks).stateTraffic ((app leaks).finished e)).map
    ReactiveApplication.TrafficRecord.envelope = e.network.inputs at inputs
  apply (app leaks).sampledTrafficAudit_sound _ _ _ _ _ who
  · intro observed supported
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp supported
    exact List.Subset.refl _
  · intro record present owned
    change countPermits _ record.envelope = true
    have member := List.mem_map_of_mem (f := ReactiveApplication.TrafficRecord.envelope) present
    rw [inputs] at member
    rw [clean.only record.envelope member owned, countPermits_eq_true_iff]
    refine ⟨by cases who <;> rfl, ?_, fun previous earlier => (Nat.not_lt_zero _ earlier.2.2).elim⟩
    refine ⟨(certifiedOpening_iff _).mpr ⟨_, _, _, _, rfl⟩, ?_⟩
    cases who <;> exact ⟨rfl, rfl, rfl⟩

end Vegas.Examples.WaitingGame
