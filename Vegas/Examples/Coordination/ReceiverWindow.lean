module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.BindingRepair
public import Vegas.Examples.Coordination.SenderContinuation
public import Interaction.ReactiveRoundReachability

@[expose] public section

/-! # Payoffs at a receiver's first useful postcertificate turn -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime GameTheory GameTheory.Protocol GameTheory.Enforcement
  OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- Bob observes the disclosure while he can still bind and open a matching
venue. His earlier outgoing traffic is either empty or contains an inherently
forbidden packet. -/
structure ReceiverWindow (past : List app.PlayerEntry) (view : app.PlayerView) : Prop where
  posted : bindingMessage true ∈ view.messages.ledger
  accepted : view.application.publicView.accepted (venueBinding even).field =
    some (even, .prepared 0)
  ready : view.application.publicView.EventReady (bindingEvent odd)
  active : odd ∉ view.application.publicView.observation.disqualified
  fits : view.application.publicView.InclusionFitsDeadline rt (fun _ => 1) (bindingEvent odd)
  capacity : view.application.publicView.clock / 2 < 2
  earlier : app.outputs past = [] ∨ ∃ msg ∈ app.outputs past,
    ∀ traffic, countPermits traffic msg = false

private theorem receiver_charge (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c)) :
    TerminalAudit.charge app.stateTraffic (audit) (some c) odd =
      if ∀ msg ∈ app.outputs (c.execution.logs odd),
          countPermits (app.outputs (c.execution.logs odd)) msg = true then 0 else 1/4 := by
  classical
  have cost := thinnedCountAudit_charge_of_recall OddsEvensRaw.halfRate OddsEvensRaw.halfRate
    rt leaks initial horizon scheduler c trace odd
  convert cost using 2
  norm_num [OddsEvensRaw.halfRate]

open Classical in
/-- Either receiver continuation inherits the same existing violation.
Alice's assessed continuation publishes opera against both; the receiver's
gross payoff then depends only on his own final publication. -/
theorem ReceiverWindow.continuation {n : Nat} {e : app.Execution}
    (window : ReceiverWindow (e.logs odd) (e.observe app odd))
    (atTurn : ((raw).protocol initial horizon scheduler).Trace (some ⟨n, some odd, e⟩))
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (deposit : Player → ℝ) (a : (model).BehavioralAssessment)
    (rational : a.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
    (p : Player → app.Policy) (admitted : ∀ i, (raw).Admissible initial horizon scheduler i (p i))
    (sender : p even = (raw).decodeProfile initial horizon scheduler a.strategy even)
    (x : app.Action) (chosen : x ∈ (p odd (e.logs odd) (e.observe app odd)).support)
    (final : app.Execution) (reached : final ∈
      (app.runRounds scheduler p n (e.respond app odd x)).support) :
    ∃ b : PublicationResult Bool,
      final.application.config.outputs (publicationEvent odd) = some b ∧
      base (app.finished final) odd = publicationCash (.success true) b odd ∧
      TerminalAudit.charge app.stateTraffic (audit) (app.finished final) odd ≤ 1/4 ∧
      (app.outputs (e.logs odd) ≠ [] →
        TerminalAudit.charge app.stateTraffic (audit) (app.finished final) odd = 1/4) := by
  let c : app.Control := ⟨n, some odd, e⟩
  have initialTrace := (raw).toRawTrace initial horizon scheduler atTurn
  have ready := (e.application.publicView_eventReady _).mp window.ready
  have senderAt := certifiedSender_before_receiver true c initialTrace window.posted
    window.accepted ready.1
  have kept := senderAt.respond (who := odd) (x := x)
    (fun impossible => (by decide : odd ≠ even) impossible |>.elim)
  obtain ⟨legal⟩ := (raw).trace_respond initial horizon scheduler n e odd x atTurn
    (admitted odd c atTurn rfl x chosen)
  have certified := CertifiedSender.continue opening deposit a rational p admitted
    (fun past view _ => congrFun (congrFun sender past) view) 0 n _ final
    (by simpa only [Nat.zero_add] using legal) kept reached
  obtain ⟨later⟩ := (raw).trace_runRounds_of_admissible initial horizon scheduler p admitted
    0 n _ final (by simpa only [Nat.zero_add] using legal) reached
  let endState : app.Control := ⟨0, none, final⟩
  have trace := (raw).toRawTrace initial horizon scheduler later
  have publication := publication_of_last_responses endState trace ⟨rfl, rfl⟩ even
    (even, .prepared 0) true certified.associated certified.authentic certified.opened
  obtain ⟨left, right, alice, bob, paid⟩ := native_settlement endState trace ⟨rfl, rfl⟩
  cases Option.some.inj (alice.symm.trans publication)
  refine ⟨right, bob, paid odd, ?_, ?_⟩
  · change TerminalAudit.charge app.stateTraffic (audit) (some endState) odd ≤ 1 / 4
    rw [receiver_charge endState trace]
    split <;> norm_num
  · intro dirty
    obtain ⟨msg, earlier, forbidden⟩ := window.earlier.resolve_left dirty
    obtain ⟨entry, present, sent⟩ := List.mem_filterMap.mp earlier
    have logged := app.runRounds_recall_subset scheduler p n _ final reached odd
      (app.respond_recall_mono e odd odd x present)
    have included : msg ∈ app.outputs (endState.execution.logs odd) :=
      List.mem_filterMap.mpr ⟨entry, logged, sent⟩
    change TerminalAudit.charge app.stateTraffic (audit) (some endState) odd = 1 / 4
    rw [receiver_charge endState trace, ite_eq_right]
    intro all
    cases (all msg included).symm.trans (forbidden _)

end Vegas.Examples.CoordinationService
