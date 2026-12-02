module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.PeriodicServiceClock
public import Vegas.Pending.PeriodicServiceCapacity
public import Vegas.Pending.ReactiveServiceOpportunity

@[expose] public section

/-! # Owner opportunities in every raw periodic-service history -/

noncomputable section

namespace Vegas.EventGraphRuntime.PeriodicService

open EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

variable {graph : EventGraph Player L} {roster : Bool ≃ Player}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph)}
  {inputLaw : PMF graph.Inputs}

local notation "app" => (reactiveApplication (timeouts graph)) leaks
local notation "deadlines" => timeouts graph
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks
local notation "selectedCommand" => command graph roster leaks

def ownerSlot (owner : Player) : Nat := if roster.symm owner then packetBudget + 1 else
  packetBudget

omit [DecidableEq Player] in
theorem ownerSlot_bounds (owner : Player) : ownerSlot (roster := roster) owner < width := by
  unfold ownerSlot
  split_ifs <;> decide

theorem owner_command (cycle : Nat) (owner : Player) (view : (app).EnvironmentView)
    (odd : cycle % 2 = 1) :
    selectedCommand (cycle * width + ownerSlot (roster := roster) owner) view = .activate owner
      := by
  obtain ⟨bit, rfl⟩ := roster.surjective owner
  cases bit with
  | false => simpa only [ownerSlot, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte]
      using first_activation cycle view odd
  | true => simpa only [ownerSlot, Equiv.symm_apply_apply, ↓reduceIte]
      using second_activation cycle view odd

private theorem activation_cursor (cursor : Nat) (view : (app).EnvironmentView)
    (owner : Player) (active : (selectedCommand cursor view).actor? app = some owner) :
    ∃ cycle, cycle % 2 = 1 ∧ cursor = cycle * width + ownerSlot (roster := roster) owner := by
  let cycle := cursor / width
  let slot := cursor % width
  have splitCursor : cursor = cycle * width + slot := by
    simpa only [cycle, slot, Nat.mul_comm] using (Nat.div_add_mod cursor width).symm
  have inside : slot < width := Nat.mod_lt _ (by decide)
  rw [splitCursor] at active
  by_cases evenSlot : slot = packetBudget
  · rw [evenSlot] at active
    by_cases oddCycle : cycle % 2 = 1
    · rw [first_activation cycle view oddCycle] at active
      change some (roster false) = some owner at active
      cases active
      exact ⟨cycle, oddCycle, by
        rw [splitCursor, evenSlot]
        simp [ownerSlot]⟩
    · have none : selectedCommand (cycle * width + packetBudget) view = .wait := by
        have facts := cursor_arithmetic cycle packetBudget (by decide)
        simp [command, calendarCommand, facts.1, facts.2, oddCycle]
      rw [none] at active
      cases active
  · by_cases oddSlot : slot = packetBudget + 1
    · rw [oddSlot] at active
      by_cases oddCycle : cycle % 2 = 1
      · rw [second_activation cycle view oddCycle] at active
        change some (roster true) = some owner at active
        cases active
        exact ⟨cycle, oddCycle, by
          rw [splitCursor, oddSlot]
          simp [ownerSlot]⟩
      · have none : selectedCommand (cycle * width + (packetBudget + 1)) view = .wait := by
          have facts := cursor_arithmetic cycle (packetBudget + 1) (by decide)
          simp [command, calendarCommand, facts.1, facts.2, oddCycle]
        rw [none] at active
        cases active
    · have facts := cursor_arithmetic cycle slot inside
      have outside : ¬ (packetBudget ≤ slot ∧ slot < packetBudget + 2) :=
        fun atSlot => by omega
      rw [command_no_actor_outside _ view (by rwa [facts.2])] at active
      cases active

/-- Every active legal history is at the owner's actual odd-cycle callback.
The environment log has already recorded that callback. -/
theorem active_callback (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (owner : Player) (active : control.actor = some owner) :
    ∃ cycle, cycle % 2 = 1 ∧ control.execution.application.clock = cycle ∧
      control.execution.environmentRecall.length = cycle * width +
        ownerSlot (roster := roster) owner + 1 := by
  have provenance : ∀ {state} (_trace : ((app).protocol startLaw horizon schedule).Trace state),
      ∀ current : (app).Control, state = some current → current.actor = some owner →
      ∃ cycle, cycle % 2 = 1 ∧ current.execution.environmentRecall.length =
        cycle * width + ownerSlot (roster := roster) owner + 1 := by
    intro state history current eq acting
    cases history with
    | start => cases eq
    | @extend source target first joint legal reached =>
      cases eq
      change some current ∈ ((app).transition startLaw horizon schedule source joint).support
        at reached
      cases source with
      | none =>
        obtain ⟨x, _, output⟩ := PMF.support_map .. ▸ reached
        cases output
        cases acting
      | some before =>
        rcases before with ⟨remaining, actor, execution⟩
        cases actor with
        | some who =>
          have output := (PMF.mem_support_pure_iff ..).mp reached
          cases output
          cases acting
        | none =>
          cases remaining with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ remaining =>
            obtain ⟨selected, supported, moved⟩ :=
              Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
            obtain ⟨next, observed, output⟩ := PMF.support_map .. ▸ moved
            change some (⟨remaining, selected.actor? app, next⟩ : (app).Control) =
              some current at output
            cases output
            have chosen : selected = selectedCommand execution.environmentRecall.length
                (execution.observeEnvironment app) := (PMF.mem_support_pure_iff ..).mp supported
            have who : selected.actor? app = some owner := acting
            rw [chosen] at who
            obtain ⟨cycle, oddCycle, cursor⟩ := activation_cursor _ _ owner who
            refine ⟨cycle, oddCycle, ?_⟩
            rw [(app).environmentStep_environmentRecall execution next selected observed,
              List.length_append, List.length_singleton, cursor]
  obtain ⟨cycle, offered, cursor⟩ := provenance trace control rfl active
  refine ⟨cycle, offered, ?_, cursor⟩
  rw [clock_history control trace, cursor, Nat.add_assoc]
  apply (cursor_arithmetic cycle (ownerSlot (roster := roster) owner + 1) _).1
  unfold ownerSlot
  split_ifs <;> decide

/-- The last odd cycle whose next processing block is strictly before the
expiration clock. This formula is used when at least one such cycle exists. -/
def lastTimelyCycle (deadline : Nat) : Nat :=
  2 * ((deadline - 3) / 2) + 1

theorem lastTimelyCycle_odd (deadline : Nat) : lastTimelyCycle deadline % 2 = 1 := by
  unfold lastTimelyCycle
  omega

theorem lastTimelyCycle_includes (deadline : Nat) (room : 3 ≤ deadline) :
    lastTimelyCycle deadline + 1 < deadline := by
  unfold lastTimelyCycle
  omega

theorem callback_timely_iff (deadline cycle : Nat) (offered : cycle % 2 = 1) :
    cycle + 1 < deadline ↔ cycle ≤ lastTimelyCycle deadline ∧ 3 ≤ deadline := by
  unfold lastTimelyCycle
  omega

theorem activation_lt_lastTimelyCycle (activation duration : Nat) (room : 4 ≤ duration) :
    activation < lastTimelyCycle (activation + duration) := by
  unfold lastTimelyCycle
  omega

def RecordedOffers (execution : (app).Execution) : Prop :=
  ∀ event owner entered cycle, graph.actor? event = some owner →
    execution.application.activatedAt event = some entered →
    entered < cycle → cycle % 2 = 1 →
    cycle * width + ownerSlot (roster := roster) owner < execution.environmentRecall.length →
    ∃ entry ∈ execution.environmentRecall, entry.command = .activate owner ∧
      entry.beforeView.application.activatedAt event = some entered ∧
      entry.beforeView.application.EventReady event ∧
      entry.beforeView.application.clock = cycle

omit [DecidableEq Player] in
private theorem cycle_le_before_offer (owner : Player) (cycle cursor : Nat)
    (earlier : cycle * width + ownerSlot (roster := roster) owner < cursor + 1) : cycle ≤ cursor
      / width := by
  have positive : 0 < width := by decide
  apply (Nat.le_div_iff_mul_le positive).mpr
  omega

theorem recorded_offers_invariant (inputs : graph.Inputs) :
    (app).ServiceInvariant schedule (fun execution =>
      ClockAligned inputs 0 execution ∧ RecordedOffers (roster := roster) execution) where
  respond execution who action valid := by
    refine ⟨(clock_aligned_invariant (roster := roster) inputs 0).respond execution who action
      valid.1, ?_⟩
    intro event owner entered cycle acting activated older odd earlier
    rw [(app).respond_environmentRecall] at earlier ⊢
    have beforeCycle : cycle ≤ execution.application.clock := by
      rw [valid.1.clock, Nat.zero_add]
      exact cycle_le_before_offer owner cycle execution.environmentRecall.length (by omega)
    have progress := reactive_respond_progress deadlines leaks inputs execution who action
      valid.1.valid
    have ready := ((progress.invariant.activated_iff event).mp (by
      rw [activated]; rfl)).1
    have origin := reactive_respond_activationOrigin deadlines leaks execution who action
      event entered activated ready.1
    rcases origin with retained | fresh
    · exact valid.2 event owner entered cycle acting retained older odd earlier
    · omega
  environment execution next selected valid supported moved := by
    refine ⟨(clock_aligned_invariant (roster := roster) inputs 0).environment execution next
      selected valid.1
      supported moved, ?_⟩
    intro event owner entered cycle acting activated older odd earlier
    have recallEq := (app).environmentStep_environmentRecall execution next selected moved
    have lengthEq : next.environmentRecall.length = execution.environmentRecall.length + 1 := by
      rw [recallEq, List.length_append, List.length_singleton]
    have beforeCycle : cycle ≤ execution.application.clock := by
      rw [valid.1.clock, Nat.zero_add]
      apply cycle_le_before_offer owner cycle execution.environmentRecall.length
      omega
    have progress := reactive_environment_progress deadlines leaks inputs execution next selected
      valid.1.valid moved
    have ready := ((progress.invariant.activated_iff event).mp (by
      rw [activated]; rfl)).1
    have origin := reactive_environmentStep_activationOrigin deadlines leaks execution next
      selected moved event entered activated ready.1
    have prior : execution.application.activatedAt event = some entered := by
      rcases origin with retained | fresh
      · exact retained
      · omega
    by_cases old : cycle * width + ownerSlot (roster := roster) owner <
      execution.environmentRecall.length
    · obtain ⟨entry, member, chosen, stamp, wasReady, clock⟩ :=
        valid.2 event owner entered cycle acting prior older odd old
      refine ⟨entry, ?_, chosen, stamp, wasReady, clock⟩
      rw [recallEq]
      exact List.mem_append_left _ member
    · have current : execution.environmentRecall.length = cycle * width + ownerSlot (roster :=
      roster) owner := by
        omega
      have chosen : selected = selectedCommand execution.environmentRecall.length
          (execution.observeEnvironment app) := (PMF.mem_support_pure_iff _ _).mp supported
      rw [current, owner_command cycle owner _ odd] at chosen
      refine ⟨⟨execution.observeEnvironment app, selected⟩, ?_, chosen, prior, ?_, ?_⟩
      · rw [recallEq]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      · exact (execution.application.publicView_eventReady event).mpr
          ((valid.1.valid.activated_iff event).mp (by rw [prior]; rfl)).1
      · change execution.application.clock = cycle
        rw [valid.1.clock, current, Nat.zero_add]
        exact (cursor_arithmetic cycle (ownerSlot (roster := roster) owner) (ownerSlot_bounds
          owner)).1

/-- All periodic offers during the current activation episode occur in actual
environment recall at their advertised clocks. -/
theorem recorded_offers_history (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control)) :
    RecordedOffers (roster := roster) control.execution := by
  have invariant : (app).ServiceInvariant schedule (fun execution =>
      ∃ inputs, ClockAligned inputs 0 execution ∧ RecordedOffers (roster := roster) execution) := {
    respond := by
      intro execution who action valid
      obtain ⟨inputs, valid⟩ := valid
      exact ⟨inputs, (recorded_offers_invariant (roster := roster) inputs).respond execution who
        action valid⟩
    environment := by
      intro execution next selected valid supported moved
      obtain ⟨inputs, valid⟩ := valid
      exact ⟨inputs, (recorded_offers_invariant (roster := roster) inputs).environment execution
        next selected
        valid supported moved⟩ }
  have state := invariant.history startLaw horizon (by
    intro state initialized
    rw [initial, PMF.support_map] at initialized
    obtain ⟨input, _, rfl⟩ := initialized
    refine ⟨input, ?_, ?_⟩
    · exact ⟨State.initial_invariant _, by
        simp [ReactiveApplication.Execution.initial, State.initial]⟩
    · intro event owner entered cycle _ _ _ _ impossible
      change _ < 0 at impossible
      omega) trace
  exact state.choose_spec.2

/-- Every elapsed odd cycle strictly after activation offered the ready event
to its owner, including the final cycle permitting timely inclusion. -/
theorem recorded_offer_of_elapsed (control : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some control))
    (event : graph.EventId) (owner : Player) (entered cycle : Nat)
    (acting : graph.actor? event = some owner)
    (activated : control.execution.application.activatedAt event = some entered)
    (older : entered < cycle) (odd : cycle % 2 = 1)
    (beforeClock : cycle < control.execution.application.clock) :
    ∃ entry ∈ control.execution.environmentRecall, entry.command = .activate owner ∧
      entry.beforeView.application.activatedAt event = some entered ∧
      entry.beforeView.application.EventReady event ∧
      entry.beforeView.application.clock = cycle := by
  have divided : control.execution.application.clock =
      control.execution.environmentRecall.length / width := clock_history control trace
  have earlier : cycle * width + ownerSlot (roster := roster) owner <
    control.execution.environmentRecall.length := by
    have slotBound := ownerSlot_bounds (roster := roster) owner
    have mulBound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt beforeClock)
    change (cycle + 1) * width ≤ control.execution.application.clock * width at mulBound
    have cursorBound := Nat.div_mul_le_self control.execution.environmentRecall.length width
    rw [← divided] at cursorBound
    have rightBound : cycle * width + ownerSlot (roster := roster) owner < (cycle + 1) * width
      := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    omega
  exact recorded_offers_history control trace event owner entered cycle acting activated
    older odd earlier

theorem opportunity :
    Opportunity deadlines leaks startLaw horizon schedule (fun _ => 3) := by
  intro control trace event owner entered acting ready activated elapsed
  let cycle := if (entered + 1) % 2 = 1 then entered + 1 else entered + 2
  have odd : cycle % 2 = 1 := by dsimp [cycle]; split_ifs <;> omega
  have older : entered < cycle := by dsimp [cycle]; split_ifs <;> omega
  have beforeClock : cycle < control.execution.application.clock := by
    change entered + 3 < control.execution.application.clock at elapsed
    dsimp [cycle]
    split_ifs <;> omega
  obtain ⟨entry, member, chosen, stamp, wasReady, _⟩ :=
    recorded_offer_of_elapsed control trace event owner entered cycle acting activated older odd
      beforeClock
  exact ⟨entry, member, chosen, stamp, wasReady⟩



end Vegas.EventGraphRuntime.PeriodicService
