module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.Service
public import Vegas.Examples.OddsEvens.FirstInclusion
public import Interaction.ReactiveRawRoundTrace

@[expose] public section

/-! # The price of a certified venue commitment on the initialized periodic ledger -/

noncomputable section
namespace Vegas.Examples.CoordinationService
open EventGraphRuntime Interaction GameTheory.Math.Probability GameTheory.Enforcement
  OddsEvens OddsEvensService

local notation "aliceBind" => (⟨0, by decide⟩ : compiled.EventId)
local notation "operaHandle" => ((even, Slot.prepared 0) : Handle compiled)
local notation "rt" => OddsEvensService.timeouts

def certifiedBinding (bit : Bool) : app.Submission :=
  let raw : Raw simpleExpr := ⟨.bool, bit⟩
  ⟨⟨.commitment aliceBind operaHandle, some raw⟩, .owned ⟨operaHandle, raw⟩⟩

def bindingMessage (bit : Bool) : Message Player app.Payload :=
  let raw : Raw simpleExpr := ⟨.bool, bit⟩
  ⟨(even, 0), ⟨.commitment aliceBind operaHandle, some ⟨operaHandle, raw⟩, some ⟨aliceBind⟩⟩⟩

/-- Attach an opening certificate to Alice's first commitment, then resume the supplied
policy. All other players run their supplied policy throughout. -/
def discloseAtFirst (bit : Bool) (p : Player → app.Policy) : Player → app.Policy :=
  fun who past view => if who = even ∧ past = [] then PMF.pure ⟨some (certifiedBinding bit)⟩
    else p who past view

theorem disclose_admitted (bit : Bool) (p : Player → app.Policy)
    (allowed : ∀ i, (bounds.rawMenu rt leaks).Admissible initial horizon scheduler i (p i))
    (who : Player) : (bounds.rawMenu rt leaks).Admissible initial horizon scheduler who
      (discloseAtFirst bit p who) := by
  intro c trace acting x chosen
  unfold discloseAtFirst at chosen
  split at chosen
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 chosen
    rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    apply (bounds.submissions_mem ..).2
    have mem : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
      Finset.mem_image_of_mem _ (Finset.mem_univ bit)
    exact ⟨⟨by change 0 < 2; decide, mem⟩, by change 0 < 2; decide, mem⟩
  · exact allowed who c trace acting x chosen

def firstSenderView : app.PlayerView :=
  (ReactiveApplication.Execution.initial app
    { OddsEvensLedgerClient.startingApplication with clock := 1 }).observe app even

/-- Regardless of the continuation policies, the initialized periodic service has already
recorded the authentic disclosure at the end of round 136. -/
theorem certified_first_rounds (bit : Bool) :
    ∃ e, (∀ players : Player → app.Policy,
      players even [] firstSenderView = PMF.pure ⟨some (certifiedBinding bit)⟩ →
      app.roundsFrom initial scheduler players 136 = PMF.pure e) ∧
      e.network.pending = [bindingMessage bit] ∧ e.network.inputs = [bindingMessage bit] ∧
      e.environmentRecall.length = 136 ∧ e.network.ledger = [] ∧
      e.application.config = OddsEvensLedgerClient.startingApplication.config ∧
      e.application.publicView =
        ({OddsEvensLedgerClient.startingApplication with clock := 1} : app.State).publicView ∧
      e.application.candidates.lookup operaHandle = .openable ⟨.bool, bit⟩ ∧ e.logs odd = [] ∧
      e.logs even ≠ [] := by
  obtain ⟨before, prior, _⟩ := OddsEvensLedgerClient.periodic_first_activation
  obtain ⟨length, state, network, receipts, logs⟩ :=
    OddsEvensLedgerClient.periodic_before_first_activation before prior
  let busy : app.Execution := {before with environmentRecall := before.environmentRecall ++
    [⟨before.observeEnvironment app, .activate even⟩]}
  let e := busy.respond app even ⟨some (certifiedBinding bit)⟩
  have selected : scheduler before.environmentRecall (before.observeEnvironment app) =
      PMF.pure (.activate even) := by
    change PMF.pure (PeriodicService.command compiled (Equiv.refl Bool) leaks
      before.environmentRecall.length _) = _
    rw [length]
    rfl
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro players sends
    rw [ReactiveApplication.roundsFrom_succ,
      OddsEvensLedgerClient.periodic_first_activation_prior players before prior, PMF.pure_bind,
      ReactiveApplication.round, selected, PMF.pure_bind]
    have observation : app.observePending even (before.observationContext _) =
        PMF.pure (∅ : Finset (MessageId Player)) := rfl
    simp only [ReactiveApplication.dispatch, ReactiveApplication.Execution.environmentStep,
      ReactiveApplication.Command.actor?, observation, PMF.pure_map,
      MessageNetwork.learn_empty, PMF.pure_bind, ReactiveApplication.resume]
    change (players even (before.logs even) (before.observe app even)).map _ = _
    have view : before.observe app even = firstSenderView := by
      simp only [ReactiveApplication.Execution.observe, state, network, receipts]; rfl
    rw [logs, view, sends, PMF.pure_map]
  · simp only [e, busy, ReactiveApplication.Execution.respond, state, network]
    cases bit <;> rfl
  · simp only [e, busy, ReactiveApplication.Execution.respond, state, network]
    cases bit <;> rfl
  · change (before.environmentRecall ++ [_]).length = 136
    simp [length]
  · change before.network.ledger = []
    rw [network]; rfl
  · exact (reactive_respond_application rt leaks busy even _).1.trans (state ▸ rfl)
  · exact (reactive_respond_application rt leaks busy even _).2.trans (state ▸ rfl)
  · change (app.submit before.application even (certifiedBinding bit)).candidates.lookup _ = _
    rw [state]
    cases bit <;> rfl
  · exact (app.respond_recall_other busy even odd (by decide) _).trans (logs odd)
  · have size := app.respond_recall_length busy even even ⟨some (certifiedBinding bit)⟩
    intro empty
    change e.logs even = [] at empty
    change (e.logs even).length = _ at size
    simp [empty] at size

private theorem message_forbidden (bit : Bool) (traffic : List (Message Player app.Payload)) :
    countPermits traffic (bindingMessage bit) = false := by
  by_contra! ok
  have permitted := (countPermits_eq_true_iff ..).mp (Bool.eq_true_of_not_eq_false ok)
  have missing := permitted.2.1.2.1
  cases missing

/-- On every legal state carrying this certified commitment, the actual verdict charges
Alice with probability one quarter, including traffic containing additional violations. -/
theorem certified_binding_charge (bit : Bool) (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (sent : bindingMessage bit ∈ c.execution.network.inputs) :
    TerminalAudit.charge app.stateTraffic
      ((countAudit rt) leaks OddsEvensRaw.evidenceService.sample) (some c) even = 1 / 4 := by
  have inputs := app.stateTraffic_inputs initial horizon scheduler trace
  change (app.stateTraffic (some c)).map ReactiveApplication.TrafficRecord.envelope =
    c.execution.network.inputs at inputs
  rw [← inputs] at sent
  obtain ⟨r, member, msg⟩ := List.mem_map.mp sent
  have charge := thinnedCountAudit_charge_of_forbidden OddsEvensRaw.halfRate OddsEvensRaw.halfRate
    (rt) leaks (app.stateTraffic (some c)) r member (by rw [msg]; exact message_forbidden ..)
  have owner : r.envelope.sender = even := msg ▸ rfl
  rw [owner] at charge
  exact charge.trans (by norm_num [OddsEvensRaw.halfRate])

private theorem split_periodic_rounds (players : Player → app.Policy) (n k : Nat) :
    app.roundsFrom initial scheduler players (n + k) =
      (app.roundsFrom initial scheduler players n).bind (app.runRounds scheduler players k) := by
  unfold ReactiveApplication.roundsFrom
  simp only [PMF.bind_bind, app.runRounds_add]

/-- This initialized sender deviation pays exactly a quarter of its nominal deposit on
every terminal path, regardless of either player's subsequent packet decisions. -/
theorem disclosure_terminal_charge (bit : Bool) (p : Player → app.Policy)
    (final : app.Execution)
    (reached : final ∈ (app.roundsFrom initial scheduler (discloseAtFirst bit p) horizon).support) :
    TerminalAudit.charge app.stateTraffic
      ((countAudit rt) leaks OddsEvensRaw.evidenceService.sample) (app.finished final) even =
        1 / 4 := by
  have traceAt (n : Nat) (hn : n ≤ horizon)
      (hf : final ∈ (app.roundsFrom initial scheduler (discloseAtFirst bit p) n).support) :=
    app.raw_trace_roundsFrom initial horizon scheduler (discloseAtFirst bit p) n hn final hf
  obtain ⟨trace⟩ := traceAt horizon le_rfl reached
  rw [Nat.sub_self] at trace
  apply certified_binding_charge bit _ trace
  obtain ⟨e, issued, _, inputs, _⟩ := certified_first_rounds bit
  specialize issued (discloseAtFirst bit p) (by simp [discloseAtFirst])
  have full : app.roundsFrom initial scheduler (discloseAtFirst bit p) horizon = _ :=
    split_periodic_rounds (discloseAtFirst bit p) 136 2136
  rw [full, issued, PMF.pure_bind] at reached
  let carries := fun z : app.Execution => bindingMessage bit ∈ z.network.inputs
  have keep : app.PolicyInvariant (discloseAtFirst bit p) carries := by
    constructor
    · rintro z who ⟨_ | material⟩ member _
      · exact member
      · exact List.mem_append_left _ member
    · intro z next cmd member moved
      change bindingMessage bit ∈ next.network.inputs
      rwa [app.environmentStep_inputs z next cmd moved]
  apply keep.runRounds scheduler 2136 e final _ reached
  change _ ∈ e.network.inputs
  simp [inputs]

end Vegas.Examples.CoordinationService
