module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.DroppedOpening.Ledger
public import VegasExamples.LateOpeningLedger.OptimalGuess

@[expose] public section

/-! # What a player has seen matters after a failure

Bob gets a reward if his answer says Alice's bit. Alice sends her opening late, Bob sees it while it
is pending, and it expires. For the program Alice has failed, whatever her bit is, so Bob's view of
the program is the same for both bits. But he knows the bit, and in every sequential equilibrium of
the raw ledger his answer says it (`Vegas.Examples.DroppedOpening.answer_reads_expired_opening`).

Nobody has sent a forbidden packet, and Bob has not missed a chance to send. So a client that reads
only the program after a failure is not part of any sequential equilibrium here.
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram Interaction GameTheory GameTheory.Protocol LateOpeningSource LateOpeningLedger

local notation "raw" q => menu.information initial horizon (builder q)

/-- **After a failure Bob's answer depends on more than his view of the program.** There are two
decisions of Bob, one for each bit of Alice. Both arise without a forbidden packet, both are at his
first chance to send, and his view of the program is the same at both. In every sequential
equilibrium of the raw ledger his answers differ. -/
theorem answer_reads_expired_opening {q : Chance} (included : 0 < q.1) (dropped : q.1 < 1) :
    ∃ site : Bool → (raw q).InformationSite bob,
      (∀ bit, (∃ permitted : (ledgerInformation q).InformationSite bob,
          (site bit).1 = permitted.1) ∧ FirstActivation setup deadlines leaks bob (site bit).1) ∧
      projectView setup deadlines leaks bob (site false).1 =
        projectView setup deadlines leaks bob (site true).1 ∧
      ∀ (deposit : Player → ℝ), 0 ≤ deposit bob → ∀ assessment : (raw q).BehavioralAssessment,
        assessment.IsSequentialEquilibrium
          (menu.decisionInformationAntichain initial horizon (builder q))
          (menu.bounded initial horizon (builder q)).wellFoundedHistories
          (fun who final => payoff 0 0 deposit final.state who) →
        ∀ bit (h : (raw q).InformationHistory bob (site bit).1),
          ∀ final ∈ (app.finish initial horizon (builder q)
            (menu.decodeProfile initial horizon (builder q) assessment.strategy)
            h.1.state).support,
            publicAnswer final = .success (answerValue (if bit then 5 else 4)) := by
  have each (bit : Bool) : ∃ site : (raw q).InformationSite bob,
      site.1 = some ([bobObservationRecord bit 0 true],
        (afterExpiry bit 0 0 false).observe app bob) ∧
      (∃ permitted : (ledgerInformation q).InformationSite bob, site.1 = permitted.1) ∧
      FirstActivation setup deadlines leaks bob site.1 ∧
      projectView setup deadlines leaks bob site.1 =
        setup.protocolObserve bob (betState false 0 false) := by
    obtain ⟨permitted, here⟩ := exists_site included dropped bit 0 false
    obtain ⟨site, there⟩ := observed_expiry_site q dropped bit 0
    have same : site.1 = permitted.1 := by
      rw [there, here]
      exact congrArg (fun log => some (log, (afterExpiry bit 0 0 false).observe app bob))
        (expiry_bob_log bit 0 0 false).symm
    obtain ⟨h, _, _⟩ := permitted.2
    obtain ⟨_, current, _, _, placed⟩ := bet_root (h.2.trans here)
    obtain ⟨x, _, acts, _, state, first⟩ := bet_turn current placed
    have info : site.1 = (ledgerInformation q).infoOf bob h.1.trace := same.trans h.2.symm
    refine ⟨site, there, ⟨permitted, same⟩, info.symm ▸ first, ?_⟩
    rw [info]
    exact ((ledger_laws q).view_eq acts).trans <| (setup.offered_info bob x.trace).trans <|
      (congrArg (setup.protocolObserve bob) state).trans (bob_view 0 nofun)
  choose site there permitted first view using each
  exact ⟨site, fun bit => ⟨permitted bit, first bit⟩, (view false).trans (view true).symm,
    fun deposit funded assessment equilibrium bit =>
      answer_after_observed_expiry q bit 0 0 0 deposit le_rfl funded assessment equilibrium
        (site bit) (there bit)⟩

end Vegas.Examples.DroppedOpening
