module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedgerSenderDecision

@[expose] public section

/-! # The sender's available signals after protected silence -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

private theorem sender_names_event {traffic : List (Message Player (WitnessedPacket nativeGraph))}
    {msg : Message Player (WitnessedPacket nativeGraph)} (sender : msg.sender = alice)
    (allowed : CountPermits traffic msg) :
    msg.payload.call.event? nativeGraph = some aliceEvent ∧
      msg.payload.token = some ⟨aliceEvent⟩ := by
  obtain ⟨event, named, token⟩ := (WitnessedPacket.tokenValid_iff _).1 allowed.1
  have own := (allowed.2.1.actor named).trans (congrArg some sender)
  have only : ∀ e : nativeGraph.EventId, nativeGraph.actor? e = some alice → e = aliceEvent := by
    decide
  obtain rfl := only event own
  exact ⟨named, token⟩

/-- With no known packets and her initial candidate still available, the sender can
transmit only its authentic bit under the count verdict. The raw private opening
field, which is discarded on an opening call, can have any admissible value. -/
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
  obtain ⟨named, token⟩ := sender_names_event rfl allowed
  have lawful := allowed.2.1
  obtain ⟨⟨packet, privateValue⟩, request⟩ := material
  change packet.event? nativeGraph = some aliceEvent at named
  unfold CountCallCorrect at lawful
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
    have call := congrArg WitnessedPacket.call eq
    change Payload.opening aliceEvent aliceCandidate raw = .opening e handle value at call
    cases call
    have resolved := congrArg WitnessedPacket.evidence eq
    change request.resolve alice _ (ReactiveApplication.ResponseMenu.knownPackets past view) =
      some ⟨aliceCandidate, raw⟩ at resolved
    rw [unknown, Submission.candidateAfter_opening] at resolved
    have owned := EvidenceRequest.resolve_owned_of_no_forward alice
      view.application.candidates [] request _ resolved rfl
    have same := owned.2.2
    change view.application.candidates (.initial aliceInput) = .openable raw at same
    cases CommitmentCandidate.openable.inj (same.symm.trans fixed)
    change view.application.publicView.tokenFor (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩) =
      some ⟨aliceEvent⟩ at token
    unfold localEnvelope openingMessage
    simp only [fresh, unknown, Submission.candidateAfter_opening, resolved, token]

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

local notation "model" q => menu.information initial horizon (scheduler q)

/-- After protected silence, every supported transmission at the actual first late
turn has exactly the canonical envelope. In particular Alice cannot also signal her
private label through a choice of evidence, identifier or token. -/
theorem first_late_equilibrium_packet (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ)
    (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit) (strict : reward + 2 * forfeit < deposit alice)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label : Fin 3) (material : app.Submission) :
    let e := firstLateDecision bit label
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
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
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (site : (model q).InformationSite alice) (past : List app.PlayerEntry) (view : app.PlayerView)
    (info : site.1 = some (past, view))
    (clean : ∀ m ∈ app.outputs past, countPermits (app.outputs past) m = true)
    (bit : Bool) (sent : openingMessage bit ∈ app.outputs past)
    (later : 0 < app.submissionCount past) :
    menu.decodeProfile initial horizon (scheduler q) a.strategy alice past view =
      PMF.pure ⟨none⟩ := by
  apply pmf_eq_pure_of_support_subset_singleton
  rintro ⟨_ | m⟩ chosen
  · rfl
  · have legal := sender_submission_permitted q reward forfeit deposit positive penalty strict a
      equilibrium site past view info clean m chosen
    rw [sender_duplicate_forbidden past view bit sent later m] at legal
    cases legal

end Vegas.Examples.LateOpeningLedger
