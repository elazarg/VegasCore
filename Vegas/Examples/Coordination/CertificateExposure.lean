module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.BindingReceipt
public import Vegas.Pending.PeriodicLedgerRecall
public import Vegas.Pending.RecordedResponseOrigin
public import Interaction.ReactiveCommittedRecall
public import Interaction.ReactiveAnchoredTrace
public import Interaction.ReactiveOwnPlay
public import GameTheoryExtensions.Analysis.Protocol.ObservedFirstAction

@[expose] public section

/-! # What a cycle-three venue certificate reveals about the sender's first action -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open EventGraphRuntime Interaction OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler

def firstSenderView : app.PlayerView :=
  (ReactiveApplication.Execution.initial app
    { OddsEvensLedgerClient.startingApplication with clock := 1 }).observe app even

/-- Every legal first-cycle callback of Alice has the same private and public
view, an empty forwarding history and an initially fresh prepared catalogue. -/
theorem first_sender_state (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (acting : c.actor = some even) (clock : c.execution.application.clock = 1) :
    c.execution.observe app even = firstSenderView ∧ c.execution.logs even = [] ∧
      c.execution.network.known even = [] ∧
      c.execution.application.candidates.lookup (even, .prepared 0) = .fresh := by
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  obtain ⟨cycle, _, time, cursor⟩ := PeriodicService.active_callback (roster := Equiv.refl Bool)
    c (initEq ▸ trace) even acting
  rw [clock] at time
  subst cycle
  have length : c.execution.environmentRecall.length = 136 := cursor
  have budget := app.raw_trace_horizon initial horizon scheduler trace
  have before := (app.anchored_of_trace initial horizon scheduler c.execution
    (fun _ => app.silentPolicy) trace c rfl (fun _ => List.prefix_refl _)).2
  rw [acting] at before
  obtain ⟨_, prior, ran, cmd, _, actor, moved⟩ := before
  obtain ⟨start, root, _⟩ := OddsEvensLedgerClient.periodic_first_activation
  have count : horizon - c.remaining - 1 = 135 := by omega
  rw [count, OddsEvensLedgerClient.periodic_first_activation_prior _ start root] at ran
  cases (PMF.mem_support_pure_iff ..).mp ran
  have action : cmd = .activate even := by cases cmd <;> cases actor; rfl
  subst cmd
  rw [ReactiveApplication.Execution.activation_samples] at moved
  obtain ⟨chosen, observed, eq⟩ := (PMF.mem_support_map_iff ..).mp moved
  change chosen ∈ (PMF.pure (∅ : Finset (MessageId Player))).support at observed
  cases (PMF.mem_support_pure_iff ..).mp observed
  obtain ⟨_, state, network, receipts, logs⟩ :=
    OddsEvensLedgerClient.periodic_before_first_activation prior root
  rw [← eq]
  simp only [ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty,
    ReactiveApplication.Execution.observe, state, network, receipts, logs]
  exact ⟨rfl, trivial, rfl, rfl⟩

/-- The certificate at this clock authenticates the first native action itself.
Alice cannot produce it earlier using a forward, later in the current clock,
or with a different private registration. -/
theorem first_action_of_posted_certificate (bit : Bool) (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (clock : c.execution.application.clock = 3)
    (published : bindingMessage bit ∈ c.execution.network.ledger) :
    ∃ first later, c.execution.logs even = first :: later ∧
      first.beforeView = firstSenderView ∧ first.action = ⟨some (certifiedBinding bit)⟩ := by
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  obtain ⟨entry, recalled, sent, earlier⟩ := PeriodicService.ledger_emission_before_clock
    (roster := Equiv.refl Bool) c (initEq ▸ trace) (bindingMessage bit) published
  change entry ∈ c.execution.logs even at recalled
  obtain ⟨origin, ⟨legal⟩, acting, recorded, before⟩ := recorded_response_origin
    initial horizon scheduler c trace even entry recalled
  have viewed := congrArg ReactiveApplication.PlayerEntry.beforeView recorded
  change entry.beforeView = origin.execution.observe app even at viewed
  rw [viewed, clock] at earlier
  obtain ⟨cycle, odd, stamp, _⟩ := PeriodicService.active_callback (roster := Equiv.refl Bool)
    origin (initEq ▸ legal) even acting
  change origin.execution.application.clock < 3 at earlier
  have one : origin.execution.application.clock = 1 := by omega
  obtain ⟨view, empty, known, fresh⟩ := first_sender_state origin legal acting one
  obtain ⟨later, order⟩ := before
  rw [empty] at order
  refine ⟨entry, later, order.symm, viewed.trans view, ?_⟩
  have emitted := congrArg ReactiveApplication.PlayerEntry.emitted recorded
  rw [sent] at emitted
  cases action : entry.action with
  | mk transmission =>
    change some (bindingMessage bit) =
      entry.action.transmission.map (sentEnvelope rt leaks origin.execution even) at emitted
    rw [action] at emitted
    cases transmission with
    | none => cases emitted
    | some material =>
      have packet := Option.some.inj emitted.symm
      have call := congrArg (fun m : Message Player app.Payload => m.payload.call) packet
      have proof := congrArg (fun m : Message Player app.Payload => m.payload.evidence) packet
      change ((reactiveApplication rt leaks).packet _ even (origin.execution.network.known even)
        material).evidence = _ at proof
      rw [known] at proof
      have unique := submission_of_fresh_binding_certificate (timeouts := rt) (leaks := leaks)
        origin.execution.application even (OddsEvensLedgerClient.eventId 0) 0 ⟨.bool, bit⟩
        material fresh call proof
      cases unique
      rfl

def certifiedFirstChoice (bit : Bool) :
    (model).Choice even (some ([], firstSenderView)) := by
  let action : app.Action := ⟨some (certifiedBinding bit)⟩
  refine ⟨some action, action, ?_, rfl⟩
  rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  apply (bounds.submissions_mem ..).mpr
  have mem : (⟨.bool, bit⟩ : Raw simpleExpr) ∈ bounds.values :=
    Finset.mem_image_of_mem _ (Finset.mem_univ bit)
  exact ⟨⟨by change 0 < 2; decide, mem⟩, by change 0 < 2; decide, mem⟩

private theorem later_action_differs (record recent : List app.PlayerEntry)
    (nonempty : record ≠ []) (pair) (belongs : pair ∈ app.ownPlayFrom record recent) :
    pair.1 ≠ some ([], firstSenderView) := by
  induction recent generalizing record with
  | nil => cases belongs
  | cons entry rest ih =>
    rw [ReactiveApplication.ownPlayFrom] at belongs
    rcases List.mem_append.mp belongs with before | here
    · exact ih _ (by simp) before
    · cases List.mem_singleton.mp here
      intro eq
      exact nonempty (congrArg Prod.fst (Option.some.inj eq))

open Classical in
/-- Every hidden history compatible with Bob's cycle-three certificate
observation contains exactly the same initial sender choice. Forcing that
choice transfers reach from the disclosure deviation to positive assessed belief. -/
theorem belief_support_after_certificate (bit : Bool) (a : (model).BehavioralAssessment)
    (consistent : a.IsSequentiallyConsistent ((raw).decisionRecall initial horizon
      scheduler).decisionInformationAntichain) (site : (model).InformationSite odd)
    (past : List app.PlayerEntry) (view : app.PlayerView) (seen : site.1 = some (past, view))
    (clock : view.application.publicView.clock = 3)
    (published : bindingMessage bit ∈ view.messages.ledger)
    (h : (model).InformationHistory odd site.1)
    (possible : 0 < ((model).historyReachWeight
      (GameTheory.Profile.update (sig := (model).behavioralSignature) a.strategy even
        ((a.strategy even).commit (some ([], firstSenderView)) (certifiedFirstChoice bit)))
      h.1).toReal) :
    h ∈ (a.belief odd site).support := by
  apply (model).belief_support_of_observed_first_action _ a _ consistent odd site
    (some ([], firstSenderView)) (certifiedFirstChoice bit) ⟨some (certifiedBinding bit)⟩ rfl _
    h possible
  · let : Finite ((raw).protocol initial horizon scheduler).History := (raw).finite_history ..
    exact .of_finite_history
  · intro hidden
    obtain ⟨n, e, state, _, look⟩ := (raw).information_control initial horizon scheduler odd site
      past view seen hidden
    let c : app.Control := ⟨n, some odd, e⟩
    have legal := (raw).toRawTrace initial horizon scheduler (state ▸ hidden.1.trace)
    have posted : bindingMessage bit ∈ (e.observe app odd).messages.ledger := look ▸ published
    have now : (e.observe app odd).application.publicView.clock = 3 := look ▸ clock
    obtain ⟨first, later, log, observed, performed⟩ :=
      first_action_of_posted_certificate bit c legal now posted
    refine ⟨app.ownPlayFrom [first] later, ?_, fun pair member =>
      later_action_differs _ _ (by simp) pair member⟩
    change ((raw).signals initial horizon scheduler).ownPlay even hidden.1.trace = _
    rw [← (raw).ownPlay_toRawTrace, app.trace_ownPlay, state]
    change app.recallOwnPlay (e.logs even) = _
    change e.logs even = first :: later at log
    rw [log]
    simp only [ReactiveApplication.recallOwnPlay, ReactiveApplication.ownPlayFrom, List.nil_append,
      observed, performed]

end Vegas.Examples.CoordinationService
