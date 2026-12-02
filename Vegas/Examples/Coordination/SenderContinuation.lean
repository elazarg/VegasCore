module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.OpeningContinuation
public import Vegas.Examples.Coordination.BindingReceipt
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

/-- After Alice's binding is public, her certificate and handle persist.
Every final useful reveal response already in her recall has sent its opening. -/
structure CertifiedSender (bit : Bool) (e : app.Execution) : Prop where
  sent : bindingMessage bit ∈ app.outputs (e.logs even)
  associated : e.application.accepted (venueBinding even).field = some candidate
  authentic : e.application.candidates.lookup candidate = .openable ⟨.bool, bit⟩
  opened : OpenedAtLast even candidate bit e

private theorem CertifiedSender.environment {bit : Bool} {e next : app.Execution}
    {cmd : app.Command} (before : CertifiedSender bit e)
    (moved : next ∈ (e.environmentStep app cmd).support) : CertifiedSender bit next := by
  obtain ⟨sent, associated, authentic, opened⟩ := before
  have same := app.environmentStep_recall e next cmd moved
  refine ⟨same ▸ sent, CompletionStep.accepted_of_path
    (completionPath_reactive_environmentStep rt leaks _ _ _ moved) associated,
    (openingFactInvariant rt leaks ⟨candidate, ⟨.bool, bit⟩⟩).environmentStep e next cmd
      authentic moved, ?_⟩
  intro entry member
  exact opened entry (same ▸ member)

theorem CertifiedSender.respond {bit : Bool} {e : app.Execution} {who : Player}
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
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (deposit : Player → ℝ) (assessment : (model).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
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
  exact final_disclosure_choice opens opening deposit assessment rational site (e.logs even) seen
    kept.sent
    choice x acts misses positive

/-- With any admissible receiver continuation, the certified initial deviation
followed by Alice's sequentially rational strategy surely publishes the
disclosed bit. This permits every nominal deposit and every receiver policy. -/
theorem disclosed_sender_publishes (bit : Bool)
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (deposit : Player → ℝ)
    (assessment : (model).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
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
  obtain ⟨_, stamp, ledger, _, associated, _⟩ := disclosed_binding_receipt bit p before first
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
  have follows : ∀ past view, bindingMessage bit ∈ app.outputs past →
      players even past view =
        (raw).decodeProfile initial horizon scheduler assessment.strategy even past view := by
    intro past view certified
    have nonempty : past ≠ [] := by rintro rfl; cases certified
    simp [players, discloseAtFirst, nonempty, sender]
  have kept := CertifiedSender.continue opening deposit assessment rational players covered follows
    0 2129 before final legal start (by
      dsimp only [players]
      exact rest)
  exact publication_of_last_responses _ trace ⟨rfl, rfl⟩ even candidate bit
    kept.associated kept.authentic kept.opened

end Vegas.Examples.CoordinationService
