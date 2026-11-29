module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerProgress
public import GameTheory.Protocol.BehavioralTerminal

@[expose] public section

/-! # Total typed settlement despite omission and censorship -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

local notation "App" => EventGraphRuntime.State graph

/-- Enough slots to cover the largest owned-event timeout and the next sweep. -/
def deadlineSpan (timeouts : EventTimeouts graph) : Nat :=
  (Finset.univ.sup timeouts.duration) + 1

theorem deadlineSpan_pos (timeouts : EventTimeouts graph) : 0 < deadlineSpan timeouts :=
  Nat.zero_lt_succ _

theorem duration_lt_deadlineSpan (timeouts : EventTimeouts graph) (event : graph.EventId) :
    timeouts.duration event < deadlineSpan timeouts :=
  Nat.lt_succ_of_le (Finset.le_sup (f := timeouts.duration) (Finset.mem_univ event))

variable [DecidableEq Player]

/-- Predecessors have lower numeric rank, so rank-based time budgets apply
also when several events are in flight or completed during the same slot. -/
structure CompletionSchedule (timeouts : EventTimeouts graph) (inputs : graph.Inputs)
    (state : App) : Prop where
  invariant : state.Invariant inputs
  completed : ∀ event : graph.EventId,
    (event.val + 1) * deadlineSpan timeouts ≤ state.clock → event ∈ state.config.cut.completed
  activation : ∀ (event : graph.EventId) entered,
    state.activatedAt event = some entered → entered ≤ event.val * deadlineSpan timeouts

theorem initial_completionSchedule (timeouts : EventTimeouts graph) (inputs : graph.Inputs) :
    CompletionSchedule timeouts inputs (EventGraphRuntime.State.initial inputs) := by
  have valid := EventGraphRuntime.State.initial_invariant inputs
  refine ⟨valid, ?_, ?_⟩
  · intro event late
    change (event.val + 1) * deadlineSpan timeouts ≤ 0 at late
    have positive := Nat.mul_pos (Nat.zero_lt_succ event.val) (deadlineSpan_pos timeouts)
    exact (Nat.not_le_of_lt positive late).elim
  · intro event entered present
    exact (valid.activated_le event entered present).trans (Nat.zero_le _)

theorem CompletionSchedule.ready {timeouts : EventTimeouts graph} {inputs : graph.Inputs}
    {state : App} (schedule : CompletionSchedule timeouts inputs state)
    (event : graph.EventId) (unfinished : event ∉ state.config.cut.completed)
    (earlyEnough : event.val * deadlineSpan timeouts ≤ state.clock) :
    state.config.cut.Ready event := by
  refine ⟨unfinished, ?_⟩
  intro dependency required
  have earlier := graph.order.predecessor_lt required
  exact schedule.completed dependency ((Nat.mul_le_mul_right (deadlineSpan timeouts)
    (Nat.succ_le_of_lt earlier)).trans earlyEnough)

variable {Builder Watcher : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

local notation "World" => TickLedger.State Player Builder Watcher (WireBody graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission graph)

theorem CompletionSchedule.tick {timeouts : EventTimeouts graph} {inputs : graph.Inputs}
    (initial : PMF App) (service : Ledger (Builder := Builder) (Watcher := Watcher) graph)
    (state next : World) (joint : Player → Move)
    (schedule : CompletionSchedule timeouts inputs state.app)
    (clock : state.app.clock = state.clock)
    (reached : next ∈ (TickLedger.tick service (contract initial timeouts) state joint).support) :
    CompletionSchedule timeouts inputs next.app := by
  have progress := tick_progress timeouts service initial state next joint inputs
    schedule.invariant clock reached
  refine ⟨progress.invariant, ?_, ?_⟩
  · intro event late
    by_cases done : event ∈ state.app.config.cut.completed
    · exact progress.completed done
    have previous : event.val * deadlineSpan timeouts ≤ state.app.clock := by
      rw [Nat.add_mul, Nat.one_mul, progress.clock] at late
      have := deadlineSpan_pos timeouts
      omega
    apply tick_completes timeouts service initial state next joint inputs schedule.invariant
      clock event (schedule.ready event done previous) _ reached
    intro owner owned
    have active := (schedule.invariant.activated_iff event).mpr
      ⟨schedule.ready event done previous, by simp [owned]⟩
    obtain ⟨entered, stamp⟩ := Option.isSome_iff_exists.mp active
    have started := schedule.activation event entered stamp
    have expires := duration_lt_deadlineSpan timeouts event
    refine ⟨entered, stamp, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, progress.clock, clock] at late
    omega
  · intro event entered stamp
    by_cases within : next.app.clock ≤ event.val * deadlineSpan timeouts
    · exact (progress.invariant.activated_le event entered stamp).trans within
    have previous : event.val * deadlineSpan timeouts ≤ state.app.clock := by
      rw [progress.clock] at within
      omega
    have present := (progress.invariant.activated_iff event).mp (by simp [stamp])
    have oldReady := schedule.ready event
      (fun done => present.1.1 (progress.completed done)) previous
    have existed := (schedule.invariant.activated_iff event).mpr ⟨oldReady, present.2⟩
    obtain ⟨old, oldStamp⟩ := Option.isSome_iff_exists.mp existed
    have kept := progress.activated event old oldStamp present.1.1
    have same := Option.some.inj (kept.symm.trans stamp)
    exact same ▸ schedule.activation event old oldStamp

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

local notation "machine" => TickLedger.protocol service (compiledContract setup timeouts)

theorem typed_completionSchedule (history : History setup timeouts service) :
    ∀ world, history.state = some world →
      ∃ inputs : setup.informationGraph.Inputs, CompletionSchedule timeouts inputs world.app := by
  rcases history with ⟨state, trace⟩
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal reached induction =>
      intro world same
      change after = some world at same
      subst after
      cases before with
      | none =>
          obtain ⟨app, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
          exact ⟨setup.eventInputs initial, initial_completionSchedule timeouts _⟩
      | some before =>
          obtain ⟨next, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨inputs, valid⟩ := induction before rfl
          exact ⟨inputs, valid.tick _ service before _ (fun who => (joint who).getD .wait)
            (typed_clock_eq setup timeouts service ⟨some before, prior⟩ before rfl) supported⟩

/-- Every legal settled history has a complete source configuration once
settlement leaves enough time for expiry, even when all blocks are absent. -/
theorem readout_isSome_of_terminal
    (enough : setup.informationGraph.order.eventCount * deadlineSpan timeouts ≤ service.settle)
    (history : History setup timeouts service) (stopped : (machine).terminal history.state) :
    (readout setup timeouts service history).isSome = true := by
  cases reached : history.state with
  | none => rw [reached] at stopped; exact stopped.elim
  | some world =>
      obtain ⟨inputs, schedule⟩ := typed_completionSchedule setup timeouts service history
        world reached
      have elapsed : service.settle ≤ world.clock := by
        rw [reached] at stopped
        exact stopped
      have applicationTime := typed_clock_eq setup timeouts service history world reached
      have done : world.app.config.cut.Terminal := Finset.eq_univ_of_forall fun event =>
        schedule.completed event (((Nat.mul_le_mul_right _ event.isLt).trans
          (enough.trans elapsed)).trans_eq applicationTime.symm)
      simp [readout, reached, readConfig, done]

theorem run_readout_isSome
    (enough : setup.informationGraph.order.eventCount * deadlineSpan timeouts ≤ service.settle)
    (profile : Profile (game setup timeouts service).behavioralSignature)
    (history : History setup timeouts service)
    (reached : history ∈ ((game setup timeouts service).runBehavioral profile
      (service.settle + 1)).support) : (readout setup timeouts service history).isSome = true := by
  let bounds := TickLedger.bounded service (compiledContract setup timeouts)
  let ends := bounds.wellFoundedHistories
  have same := InformationModel.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
    (game setup timeouts service) ends bounds profile (machine).initHistory
  have terminal := (game setup timeouts service).runBehavioralTerminalFrom_support_terminal
    ends profile (machine).initHistory history
  exact readout_isSome_of_terminal setup timeouts service enough history
    (terminal (same.symm ▸ reached))

end VegasExperiments.TickLedgerCompiler
