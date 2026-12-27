module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.LateOpeningLedger.SenderDecision
public import Interaction.Trace.ContinuationCongruence

@[expose] public section

/-! # The sender's available signals after protected silence -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph Ledger Interaction GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningSource

private theorem sender_names_event {traffic : List (Message Player (EnvelopeContent ledgerGraph))}
    {msg : Message Player (EnvelopeContent ledgerGraph)} (sender : msg.sender = alice)
    (allowed : CountPermits traffic msg) :
    msg.payload.packet.event? ledgerGraph = some aliceEvent ∧
      msg.payload.credential = some ⟨aliceEvent⟩ := by
  obtain ⟨event, named, credential⟩ := (EnvelopeContent.credentialValid_iff _).1 allowed.1
  have own := (allowed.2.1.actor named).trans (congrArg some sender)
  have only : ∀ e : ledgerGraph.EventId, ledgerGraph.actor? e = some alice → e = aliceEvent := by
    decide
  obtain rfl := only event own
  exact ⟨named, credential⟩

/-- With no known packets and her initial candidate still available, the sender can
transmit only its authentic bit under the count verdict. The raw private opening
field, which is discarded for an opening, can have any admissible value. -/
theorem sender_packet_of_empty_recall (past : List app.PlayerEntry) (view : app.PlayerView)
    (bit : Bool) (fresh : app.submissionCount past = 0)
    (unknown : ReactiveApplication.ResponseMenu.knownPackets past view = [])
    (fixed : view.application.candidates (.initial aliceInput) = .openable ⟨.bool, bit⟩)
    (material : app.Submission)
    (permits : countPermits (app.outputs past) (localEnvelope deadlines leaks alice past view
      material) = true) :
    localEnvelope deadlines leaks alice past view material = openingMessage bit := by
  let msg := localEnvelope deadlines leaks alice past view material
  have allowed : CountPermits (app.outputs past) msg := (countPermits_eq_true_iff ..).1 permits
  obtain ⟨named, credential⟩ := sender_names_event rfl allowed
  have lawful := allowed.2.1
  obtain ⟨⟨packet, privateValue⟩, request⟩ := material
  change packet.event? ledgerGraph = some aliceEvent at named
  unfold CountPacketCorrect at lawful
  cases packet with
  | malformed => cases named
  | commitment event candidate =>
    cases named
    cases (show false = true from lawful.1)
  | opening event candidate raw =>
    cases named
    have correct : candidate = aliceCandidate := lawful.2.2.2
    subst candidate
    obtain ⟨e, handle, value, _, eq⟩ := (certifiedOpening_iff _).1 lawful.1
    have call := congrArg EnvelopeContent.packet eq
    change Packet.opening aliceEvent aliceCandidate raw = .opening e handle value at call
    cases call
    have resolved := congrArg EnvelopeContent.certificate eq
    change request.resolve alice _ (ReactiveApplication.ResponseMenu.knownPackets past view) =
      some ⟨aliceCandidate, raw⟩ at resolved
    rw [unknown, PreparedPacket.candidateAfter_opening] at resolved
    have owned := CertificateRequest.resolve_owned_of_no_forward alice
      view.application.candidates [] request _ resolved rfl
    have same := owned.2.2
    change view.application.candidates (.initial aliceInput) = .openable raw at same
    cases CommitmentCandidate.openable.inj (same.symm.trans fixed)
    change view.application.publicView.credentialFor (.opening aliceEvent aliceCandidate
      ⟨.bool, bit⟩) = some ⟨aliceEvent⟩ at credential
    unfold localEnvelope openingMessage
    simp only [fresh, unknown, PreparedPacket.candidateAfter_opening, resolved, credential]

/-- Once the authentic packet is in the sender's own record, every subsequent
transmission violates the count verdict, regardless of the view or private alias. -/
theorem sender_duplicate_forbidden (past : List app.PlayerEntry) (view : app.PlayerView)
    (bit : Bool) (sent : openingMessage bit ∈ app.outputs past)
    (later : 0 < app.submissionCount past)
    (material : app.Submission) :
    countPermits (app.outputs past) (localEnvelope deadlines leaks alice past view material) =
      false := by
  by_contra! legal
  let msg := localEnvelope deadlines leaks alice past view material
  have allowed : CountPermits (app.outputs past) msg :=
    (countPermits_eq_true_iff ..).mp (Bool.eq_true_of_not_eq_false legal)
  have named := (sender_names_event rfl allowed).1
  exact allowed.2.2 (openingMessage bit) ⟨sent, rfl, later⟩ (by rw [named]; rfl)

local notation "model" q => menu.information initial horizon (builder q)

/-- After protected silence, every supported transmission at the actual first late
turn has exactly the canonical envelope. In particular Alice cannot also signal her
private label through a choice of certificate, identifier or credential. -/
theorem first_late_equilibrium_packet (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (builder q)) (menu.bounded initial horizon (builder q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) :
    let e := firstLateDecision bit label
    let p := menu.decodeProfile initial horizon (builder q) a.strategy
    ⟨some material⟩ ∈ (p alice (e.logs alice) (e.observe app alice)).support →
      localEnvelope deadlines leaks alice (e.logs alice) (e.observe app alice) material =
        openingMessage bit := by
  intro e p chosen
  obtain ⟨site, info⟩ := first_late_site q bit label
  apply sender_packet_of_empty_recall _ _ _ rfl rfl rfl
  apply sender_submission_permitted q reward forfeit deposit positive penalty strict a equilibrium
    site _ _ info _ material chosen
  intro msg impossible
  cases impossible

/-- Strict funding leaves only silence at any actual clean sender decision
following her authentic submission, including decisions unreached in equilibrium. -/
theorem equilibrium_silence_after_packet (q : Chance) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (strict : reward + 2 * forfeit < deposit alice) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (builder q)) (menu.bounded initial horizon (builder q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (site : (model q).InformationSite alice) (past : List app.PlayerEntry) (view : app.PlayerView)
    (info : site.1 = some (past, view))
    (clean : ∀ m ∈ app.outputs past, countPermits (app.outputs past) m = true)
    (bit : Bool) (sent : openingMessage bit ∈ app.outputs past)
    (later : 0 < app.submissionCount past) :
    menu.decodeProfile initial horizon (builder q) a.strategy alice past view =
      PMF.pure ⟨none⟩ := by
  apply pmf_eq_pure_of_support_subset_singleton
  rintro ⟨_ | m⟩ chosen
  · rfl
  · have legal := sender_submission_permitted q reward forfeit deposit positive penalty strict a
      equilibrium site past view info clean m chosen
    rw [sender_duplicate_forbidden past view bit sent later m] at legal
    cases legal

/-- After the sender's authentic submission, replacing her entire remaining strategy
by silence preserves the full execution law from every legal idle control that has
recorded just this one sender packet. The receiver's policy is arbitrary off path. -/
theorem equilibrium_rounds_after_packet (q : Chance) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (strict : reward + 2 * forfeit < deposit alice) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (builder q)) (menu.bounded initial horizon (builder q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (reserve count : Nat) (e : app.Execution)
    (history : (menu.protocol initial horizon (builder q)).Trace
      (some ⟨reserve + count, none, e⟩))
    (sent : e.network.inputs.filter (fun m => decide (m.sender = alice)) = [openingMessage bit]) :
    let p := menu.decodeProfile initial horizon (builder q) a.strategy
    app.runRounds (builder q) p count e =
      app.runRounds (builder q) (Function.update p alice app.silentPolicy) count e := by
  intro p
  let other := Function.update p alice app.silentPolicy
  have quiet : other alice = app.silentPolicy := Function.update_self ..
  have adm (i) : menu.Admissible initial horizon (builder q) i (other i) := by
    by_cases same : i = alice
    · subst i
      rw [quiet]
      intro c _ _ x member
      obtain rfl := app.mem_silentPolicy_support.mp member
      rw [menu, MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
      trivial
    · rw [show other i = p i from Function.update_of_ne same ..]
      exact menu.decodeProfile_admissible initial horizon (builder q) a.strategy i
  symm
  apply menu.runRounds_congr_of_trace initial horizon (builder q) other p adm
    (silent_policy_own_inputs other alice quiet [openingMessage bit]) _ reserve count e history sent
  intro n current who trace own
  by_cases same : who = alice
  · subst who
    rw [quiet]
    let h : (menu.protocol initial horizon (builder q)).History := ⟨_, trace⟩
    obtain ⟨site, seen⟩ := (model q).exists_informationSite_of_active alice h
      (by change ¬ (n = 0 ∧ (some alice : Option Player) = none); simp) rfl
    have recalled :=  countRecall_history deadlines leaks (menu.toRawTrace _ _ _ trace)
    have outputs := (recalled.1 alice).symm.trans own
    have mem : openingMessage bit ∈ current.network.inputs := by
      have included : openingMessage bit ∈ current.network.inputs.filter
          (fun m => decide (m.sender = alice)) := by rw [own]; simp
      exact (List.mem_filter.mp included).1
    have later := recalled.2.2.serial_lt mem
    rw [recalled.2.1] at later
    symm
    apply equilibrium_silence_after_packet q reward forfeit deposit positive penalty strict
      a equilibrium site _ _ (seen.trans (menu.info _ _ _ alice trace)) _ bit _ later
    · intro msg member
      rw [outputs] at member
      obtain rfl := List.mem_singleton.mp member
      apply permitted_opening
    · rw [outputs]
      simp
  · simp [other, Function.update_of_ne same]

end Vegas.Examples.LateOpeningLedger
