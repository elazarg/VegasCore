module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.FinalDecision
public import Vegas.Examples.Coordination.BindingReceipt
public import Vegas.Pending.PeriodicExpiryRecall
public import Interaction.ReactiveLegalContinuation

@[expose] public section

/-! # The certified sender's publication under sequentially rational play -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime EventGraph GameTheory GameTheory.Protocol GameTheory.Enforcement
  OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample
local notation "candidate" => ((even, Slot.prepared 0) : Handle compiled)

theorem venue_checks_succeed : SuccessfulOpeningChecks compiled := by
  intro event who payload ref checks kind code value store stored
  have node := nodeView_eq_resolve kind code
  fin_cases event
  · cases kind
  · cases kind
  · have identified := (nodeView_eq_resolve (publicationLayout false)
        (publicationCode false)).symm.trans node
    cases identified
    unfold EventCode.resolveOutput?
    rw [stored]
    cases value <;> rfl
  · have identified := (nodeView_eq_resolve (publicationLayout true)
        (publicationCode true)).symm.trans node
    cases identified
    unfold EventCode.resolveOutput?
    rw [stored]
    cases value <;> rfl

def LastReady (who : Player) (view : app.PlayerView) : Prop :=
  view.application.publicView.EventReady (publicationEvent who) ∧
  ∃ entered, view.application.publicView.activatedAt (publicationEvent who) = some entered ∧
    view.application.publicView.clock = PeriodicService.lastTimelyCycle (entered + 6)

/-- After Alice's binding is public, her certificate and handle persist.
Every final useful reveal response already in her recall has sent its opening. -/
structure CertifiedSender (bit : Bool) (e : app.Execution) : Prop where
  sent : bindingMessage bit ∈ app.outputs (e.logs even)
  associated : e.application.accepted (venueBinding even).field = some candidate
  authentic : e.application.candidates.lookup candidate = .openable ⟨.bool, bit⟩
  opened : ∀ entry ∈ e.logs even, LastReady even entry.beforeView →
    FinalOpening even candidate bit entry.beforeView ∧
      ∃ msg, entry.emitted = some msg ∧
        msg.payload.call = .opening (publicationEvent even) candidate ⟨.bool, bit⟩ ∧
        msg.payload.token = some ⟨publicationEvent even⟩

private theorem CertifiedSender.environment {bit : Bool} {e next : app.Execution}
    {cmd : app.Command} (before : CertifiedSender bit e)
    (moved : next ∈ (e.environmentStep app cmd).support) : CertifiedSender bit next := by
  obtain ⟨sent, associated, authentic, opened⟩ := before
  have same := app.environmentStep_recall e next cmd moved
  exact ⟨same ▸ sent, CompletionStep.accepted_of_path
    (completionPath_reactive_environmentStep rt leaks _ _ _ moved) associated,
    (openingFactInvariant rt leaks ⟨candidate, ⟨.bool, bit⟩⟩).environmentStep e next cmd
      authentic moved, same ▸ opened⟩

private theorem CertifiedSender.respond {bit : Bool} {e : app.Execution} {who : Player}
    {x : app.Action} (before : CertifiedSender bit e)
    (opens : who = even → LastReady even (e.observe app even) → SendsOpening even candidate bit x) :
    CertifiedSender bit (e.respond app who x) := by
  obtain ⟨sent, associated, authentic, opened⟩ := before
  refine ⟨?_, CompletionStep.accepted_of_path
    ((reactiveApplication_completionPath rt leaks).respond e who x) associated,
    (openingFactInvariant rt leaks ⟨candidate, ⟨.bool, bit⟩⟩).respond e who x authentic, ?_⟩
  · obtain ⟨entry, member, emitted⟩ := List.mem_filterMap.mp sent
    exact List.mem_filterMap.mpr ⟨entry, app.respond_recall_mono e who even x member, emitted⟩
  · intro entry member last
    by_cases old : entry ∈ e.logs even
    · exact opened entry old last
    obtain ⟨rfl, _⟩ := (app.respond_entry_origin e who even x entry member).resolve_left old
    rw [respond_recall, ite_eq_left rfl] at member
    obtain rfl := List.mem_singleton.mp ((List.mem_append.mp member).resolve_left old)
    exact ⟨⟨rfl, last.1, associated, authentic, last.2⟩,
      (respondEntry_sends_iff e even x _ (publicationEvent even) rfl last.1).mpr
        (opens rfl last)⟩

/-- A default of the certified sender would require a missed final timely
response. This uses the native expiry record even if the receiver defaulted first. -/
theorem CertifiedSender.active {bit : Bool} (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (sender : CertifiedSender bit c.execution) :
    even ∉ c.execution.application.config.defaulted := by
  intro inactive
  have initEq : initial = PeriodicService.initial compiled leaks
      (setup.initialDistribution.map setup.eventInputs) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  obtain ⟨event, owned, failed, entry, member, ready, entered, stamp, time⟩ :=
    PeriodicService.expiry_response_of_default (roster := Equiv.refl Bool) venue_checks_succeed
      c (initEq ▸ trace) even inactive
  have events : event = bindingEvent even ∨ event = publicationEvent even := by
    fin_cases event <;> first | exact Or.inl rfl | exact Or.inr rfl | cases owned
  rcases events with rfl | rfl
  · rcases failed with missed | failed
    · have clear := c.execution.application.publicView.missedBinding_of_accepted
        (bindingEvent even) candidate sender.associated
      cases clear.symm.trans missed
    · exact Bool.noConfusion failed
  · obtain ⟨opens, sent⟩ := sender.opened entry member ⟨ready, entered, stamp, time⟩
    exact (survives_iff_final_opening c trace terminal even candidate bit rfl entry member
      ready opens.associated opens.known entered stamp time).mpr sent inactive

/-- While Bob's binding is incomplete, no earlier Alice response can have
seen her reveal ready. A public certified binding suffices to initialize the
continuation at all such legal histories. -/
theorem certifiedSender_before_receiver (bit : Bool) (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (posted : bindingMessage bit ∈ c.execution.network.ledger)
    (handle : c.execution.application.accepted (venueBinding even).field = some candidate)
    (unfinished : bindingEvent odd ∉ c.execution.application.config.cut.completed) :
    CertifiedSender bit c.execution := by
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  have facts := EventGraphRuntime.legalFacts rt leaks _ horizon scheduler c trace
  obtain ⟨entry, recalled, _, _, emit, _⟩ := facts.provenance.ledger (bindingMessage bit) posted
  refine ⟨List.mem_filterMap.mpr ⟨entry, recalled, emit⟩, handle, ?_, ?_⟩
  · exact facts.evidence.ledger (bindingMessage bit) posted ⟨candidate, ⟨.bool, bit⟩⟩
      (List.mem_singleton_self _)
  · intro prior logged reached
    have previous := reached.1.2 (bindingEvent odd) (by decide)
    exact (unfinished ((c.execution.application.config.history_exact _).mp
      ((facts.stable even prior logged).1.subset previous))).elim

/-- From any represented prefix with a certified sender, her assessed
continuation keeps all final opening responses successful against every
admissible receiver policy. -/
theorem CertifiedSender.continue {bit : Bool}
    (deposit : Player → ℝ) (assessment : (model).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i))
    (players : Player → app.Policy)
    (admitted : ∀ i, (raw).Admissible initial horizon scheduler i (players i))
    (follows : ∀ past view, bindingMessage bit ∈ app.outputs past →
      players even past view = (raw).decodeProfile initial horizon scheduler assessment.strategy
        even past view)
    (reserve count : Nat) (before final : app.Execution)
    (trace : ((raw).protocol initial horizon scheduler).Trace
      (some ⟨reserve + count, none, before⟩))
    (certified : CertifiedSender bit before)
    (reached : final ∈ (app.runRounds scheduler players count before).support) :
    CertifiedSender bit final := by
  apply (raw).runRounds_preserves_of_legal_callbacks initial horizon scheduler players admitted
    (CertifiedSender bit) _ (fun _ _ _ kept moved => kept.environment moved)
    reserve count before final trace certified reached
  intro n e who legal kept x chosen
  apply kept.respond
  rintro rfl last
  rw [follows _ _ kept.sent] at chosen
  obtain ⟨site, seen, choice, positive, acts⟩ := (raw).decoded_choice_at_callback initial horizon
    scheduler assessment.strategy even n e legal x chosen
  by_contra misses
  have opens : FinalOpening even candidate bit (e.observe app even) :=
    ⟨rfl, last.1, kept.associated, kept.authentic, last.2⟩
  exact final_disclosure_choice opens deposit assessment rational site (e.logs even) seen kept.sent
    choice x acts misses positive

/-- At a completed cut the surviving sender's Boolean publication is the
unique value authenticated by her immutable candidate. -/
theorem CertifiedSender.publication {bit : Bool} (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c))
    (sender : CertifiedSender bit c.execution) :
    c.execution.application.config.outputs (publicationEvent even) = some (.success bit) := by
  have active := sender.active c trace terminal
  have done := Finset.eq_univ_iff_forall.mp (contract.completes c trace terminal)
    (publicationEvent even)
  have available := (c.execution.application.config.output_available _).mpr done
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  obtain ⟨_, _, valid⟩ := reactive_history_invariant rt leaks _ horizon scheduler trace
  have facts := EventGraphRuntime.legalFacts rt leaks _ horizon scheduler c trace
  cases stored : (c.execution.application.config.outputs (publicationEvent even) :
      Option (PublicationResult Bool)) with
  | none => rw [stored] at available; cases available
  | some result =>
    cases result with
    | failure =>
      exfalso
      apply active
      apply (ExclusionEvidence.history_defaulted_iff rt leaks _ horizon scheduler trace even).mpr
      refine ⟨publicationEvent even, rfl, Or.inr ?_⟩
      rw [State.publicationFailed, nodeView_eq_resolve (publicationLayout even)
        (publicationCode even), stored]
      rfl
    | success value =>
      have actual := valid.reachable.publication_binding (publicationEvent even) even .bool
        (venueBinding even) (venueChecks even) (publicationLayout even) (publicationCode even)
        value stored
      have fixed := facts.binding.opening_stored (venueBinding even) candidate bit
        sender.associated sender.authentic
      cases PublicationResult.success.inj (Option.some.inj (actual.symm.trans fixed))
      rfl

/-- With any admissible receiver continuation, the certified initial deviation
followed by Alice's sequentially rational strategy surely publishes the
disclosed bit. This permits every nominal deposit and every receiver policy. -/
theorem disclosed_sender_publishes (bit : Bool) (deposit : Player → ℝ)
    (assessment : (model).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility (base) app.stateTraffic (audit) deposit h.state i))
    (p : Player → app.Policy) (admitted : ∀ who,
      (raw).Admissible initial horizon scheduler who (p who))
    (sender : p even = (raw).decodeProfile initial horizon scheduler assessment.strategy even)
    (final : app.Execution) (reached : final ∈
      (app.roundsFrom initial scheduler (discloseAtFirst bit p) horizon).support) :
    final.application.config.outputs (publicationEvent even) = some (.success bit) := by
  let players := discloseAtFirst bit p
  have covered := disclose_admitted bit p admitted
  have law : app.roundsFrom initial scheduler players horizon =
      (app.roundsFrom initial scheduler players 143).bind
        (app.runRounds scheduler players 2129) := by
    unfold ReactiveApplication.roundsFrom
    change initial.bind (fun s => app.runRounds scheduler players (143 + 2129) _) = _
    simp only [ReactiveApplication.runRounds_add, PMF.bind_bind]
  have traceAt (n : Nat) (bounded : n ≤ horizon)
      (inside : final ∈ (app.roundsFrom initial scheduler (discloseAtFirst bit p) n).support) :=
    app.raw_trace_roundsFrom initial horizon scheduler (discloseAtFirst bit p)
      n bounded final inside
  obtain ⟨trace⟩ := traceAt horizon le_rfl reached
  rw [Nat.sub_self] at trace
  dsimp only [players] at law
  rw [law] at reached
  obtain ⟨before, first, rest⟩ := (PMF.mem_support_bind_iff ..).mp reached
  obtain ⟨legal⟩ := (raw).trace_roundsFrom_of_admissible initial horizon scheduler players covered
    143 (by decide) before first
  have prior := (raw).toRawTrace initial horizon scheduler legal
  obtain ⟨_, stamp, ledger, _, associated⟩ := disclosed_binding_receipt bit p before first
  have start : CertifiedSender bit before := by
    apply certifiedSender_before_receiver bit _ prior
      (ledger ▸ List.mem_singleton_self _) associated
    have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
        (State.initial (graph := compiled)) :=
      serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
    rw [initEq] at prior
    obtain ⟨_, _, valid⟩ := reactive_history_invariant rt leaks _ horizon scheduler prior
    exact ((valid.activated_iff (bindingEvent odd)).mp
      (by change (before.application.activatedAt (OddsEvensLedgerClient.eventId 1)).isSome = true
          rw [stamp]; rfl)).1.1
  apply CertifiedSender.publication _ trace ⟨rfl, rfl⟩
  have follows : ∀ past view, bindingMessage bit ∈ app.outputs past →
      players even past view =
        (raw).decodeProfile initial horizon scheduler assessment.strategy even past view := by
    intro past view certified
    have nonempty : past ≠ [] := by rintro rfl; cases certified
    simp [players, discloseAtFirst, nonempty, sender]
  exact CertifiedSender.continue deposit assessment rational players covered follows
    0 2129 before final legal start (by
      dsimp only [players]
      exact rest)

end Vegas.Examples.CoordinationService
