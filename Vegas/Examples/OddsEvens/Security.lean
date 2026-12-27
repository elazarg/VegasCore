module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.FairValue
public import Vegas.Game.Ledger.DisqualificationPayoff

@[expose] public section

/-! # The value secured by a private fair commitment -/

noncomputable section
namespace Vegas.Examples.OddsEvens
open SourceProgram GameTheory.Math.Probability

private abbrev Binding := Option (PublicationResult Bool)
private abbrev Terminal := Config Bool simpleExpr setup.program.terminalCtx
private abbrev payouts := disqualificationTerminalUtility setup (fun _ => ()) sourceUtility
    (fun _ => 0)

private def boundPair (e o : Binding) :=
  commitSuccessor 1 (acceptGuard odd 1) (commitSuccessor 0 (acceptGuard even 0) firstConfig e) o

private def firstOpen (e o : Binding) (send : Bool) :=
  revealSuccessor 2 (.there .here) (boundPair e o) send

private def publishedPair (e o : Binding) (a b : Bool) : Terminal :=
  revealSuccessor 3 (.there .here) (firstOpen e o a) b

private def publicationRun (profile : BehavioralProfile program) (e o : Binding) :
    PMF Terminal := by
  let law := runFrom _ (afterCommit (afterCommit profile)) (boundPair e o)
  exact law

private def proposedBit (choice : Binding) := (choice.getD .failure).getD false

private def protectedCash (e o : Binding) (who : Bool) :=
  cash (.success (proposedBit e)) (.success (proposedBit o)) who

private def paid (s : Terminal) (who : Bool) : Int :=
  if who ∈ s.disqualified then 0
  else cash (s.state.get (.there .here)) (s.state.get .here) who

private theorem paid_eq (s : Terminal) (who : Bool) : payouts s who = (paid s who : ℝ) := by
  unfold payouts
  by_cases stopped : who ∈ s.disqualified
  · rw [disqualificationTerminalUtility_of_disqualified setup (fun _ => ()) sourceUtility
      (fun _ => 0)
      stopped, paid, ite_eq_left stopped]
    norm_num
  · rw [disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ()) sourceUtility
      (fun _ => 0)
      stopped, paid, ite_eq_right stopped]
    rfl

private theorem honestOpen_floor :
    ∀ (e o : Binding) (a b who : Bool),
      (if who then o else e) = some (.success (proposedBit (if who then o else e))) →
      (if who then b else a) = true →
      protectedCash e o who ≤ paid (publishedPair e o a b) who := by decide

private theorem payout_integrable (law : PMF Terminal) (who : Bool) :
    PayoffIntegrable law (payouts · who) := by
  apply payoffIntegrable_of_bounded (C := 200)
  intro terminal
  unfold payouts
  by_cases stopped : who ∈ terminal.disqualified
  · rw [disqualificationTerminalUtility_of_disqualified setup (fun _ => ()) sourceUtility
      (fun _ => 0) stopped]
    norm_num
  · rw [disqualificationTerminalUtility_of_not_disqualified setup (fun _ => ()) sourceUtility
      (fun _ => 0) stopped]
    obtain ⟨lo, hi⟩ := sourceUtility_bounds (setup.parameterOutcome (fun _ => ()) terminal) who
    rwa [abs_of_nonneg lo]

private theorem publication_of_honest (coins : PMF Bool) (profile : BehavioralProfile program)
    (who : Bool) (honest : profile who = sourceBitProfile coins coins who)
    (e o : Binding)
    (bound : (if who then o else e) = some (.success (proposedBit (if who then o else e))))
    (s : Terminal) (reached : s ∈ (publicationRun profile e o).support) :
    ∃ a b, s = publishedPair e o a b ∧ (if who then b else a) = true := by
  unfold publicationRun at reached
  erw [runFrom_reveal] at reached
  obtain ⟨a, first, rest⟩ := (PMF.mem_support_bind_iff ..).mp reached
  erw [runFrom_reveal] at rest
  obtain ⟨b, second, finished⟩ := (PMF.mem_support_bind_iff ..).mp rest
  change s ∈ (PMF.pure (publishedPair e o a b)).support at finished
  obtain rfl := (PMF.mem_support_pure_iff ..).mp finished
  refine ⟨a, b, rfl, ?_⟩
  cases who
  · have active : even ∉ (boundPair e o).disqualified := by
      change e = some (.success (proposedBit e)) at bound
      rw [bound]
      exact (show ∀ (x : Bool) (choice : Binding),
        even ∉ (boundPair (some (.success x)) choice).disqualified by decide) _ _
    rw [dite_eq_right active] at first
    change a ∈ ((profile even).2.2.1 rfl _ _).support at first
    rw [honest] at first
    exact (PMF.mem_support_pure_iff ..).mp first
  · have active : odd ∉ (firstOpen e o a).disqualified := by
      change o = some (.success (proposedBit o)) at bound
      rw [bound]
      exact (show ∀ (choice : Binding) (x send : Bool),
        odd ∉ (firstOpen choice (some (.success x)) send).disqualified by decide) _ _ _
    erw [dite_eq_right active] at second
    change b ∈ ((profile odd).2.2.2.1 rfl _ _).support at second
    rw [honest] at second
    exact (PMF.mem_support_pure_iff ..).mp second

private theorem publish_pointwise (profile : BehavioralProfile program) (who : Bool)
    (honest : profile who = sourceBitProfile (uniformLaw Bool) (uniformLaw Bool) who)
    (e o : Binding)
    (bound : (if who then o else e) = some (.success (proposedBit (if who then o else e))))
    (s : Terminal) (reached : s ∈ (publicationRun profile e o).support) :
    (protectedCash e o who : ℝ) ≤ payouts s who := by
  obtain ⟨a, b, rfl, opened⟩ := publication_of_honest _ profile who honest e o bound s reached
  rw [paid_eq]
  exact Int.cast_le.mpr (honestOpen_floor e o a b who bound opened)

private theorem publish_floor (profile : BehavioralProfile program) (who : Bool)
    (honest : profile who = sourceBitProfile (uniformLaw Bool) (uniformLaw Bool) who)
    (e o : Binding)
    (bound : (if who then o else e) = some (.success (proposedBit (if who then o else e)))) :
    (protectedCash e o who : ℝ) ≤ expect (publicationRun profile e o) (payouts · who) := by
  let law := publicationRun profile e o
  rw [← expect_constant law (protectedCash e o who : ℝ)]
  apply expect_mono _ (payoffIntegrable_constant ..) (payout_integrable _ who)
  exact publish_pointwise profile who honest e o bound

private def firstLaw (profile : BehavioralProfile program) : PMF Binding :=
  commitKernel profile (firstConfig.view even) (by decide)

private def secondLaw (profile : BehavioralProfile program) (e : Binding) : PMF Binding :=
  commitKernel (afterCommit profile)
    ((commitSuccessor 0 (acceptGuard even 0) firstConfig e).view odd)
    ((show ∀ choice : Binding,
      odd ∉ (commitSuccessor 0 (acceptGuard even 0) firstConfig choice).disqualified by decide) e)

private theorem run_bindings (profile : BehavioralProfile program) :
    setup.run profile = (firstLaw profile).bind fun e =>
      (secondLaw profile e).bind fun o => publicationRun profile e o := by
  change (PMF.pure (Env.empty (CellVal simpleExpr))).bind
    (fun initial => SourceProgram.run program profile initial) = _
  rw [PMF.pure_bind]
  change runFrom program profile firstConfig = _
  unfold program
  erw [runFrom_commit, dite_eq_right (show even ∉ firstConfig.disqualified by decide)]
  apply congrArg (PMF.bind (firstLaw profile))
  funext e
  erw [runFrom_commit, dite_eq_right ((show ∀ choice : Binding,
    odd ∉ (commitSuccessor 0 (acceptGuard even 0) firstConfig choice).disqualified by decide) e)]
  rfl

private theorem secondLaw_hidden (profile : BehavioralProfile program) (bit : Bool) :
    secondLaw profile (some (.success bit)) = secondLaw profile (some (.success false)) := by
  unfold secondLaw
  congr 1
  exact secondConfig_view bit

private def ownAndOther (who : Bool) (bit : Bool) (other : Binding) : Binding × Binding :=
  if who then (other, some (.success bit)) else (some (.success bit), other)

private theorem unilateral_run (coins : PMF Bool) (profile : BehavioralProfile program) (who : Bool)
    (honest : profile who = sourceBitProfile coins coins who) :
    ∃ other : PMF Binding, setup.run profile =
      other.bind fun choice => coins.bind fun bit =>
        let pair := ownAndOther who bit choice
        publicationRun profile pair.1 pair.2 := by
  rw [run_bindings]
  cases who
  · refine ⟨secondLaw profile (some (.success false)), ?_⟩
    have fair : firstLaw profile = coins.map (some ∘ PublicationResult.success) := by
      change ((profile even).1 rfl _ _) = _
      rw [honest]
      rfl
    rw [fair, PMF.bind_map]
    simp only [Function.comp_def, secondLaw_hidden]
    exact PMF.bind_comm _ _ _
  · refine ⟨firstLaw profile, ?_⟩
    apply congrArg (PMF.bind (firstLaw profile))
    funext e
    have fair : secondLaw profile e =
        coins.map (some ∘ PublicationResult.success) := by
      change ((profile odd).2.1 rfl _ _) = _
      rw [honest]
      rfl
    rw [fair, PMF.bind_map]
    rfl

/-- A player who binds a fixed bit and opens it obtains that publication and
remains active at every supported terminal, against every source opponent. -/
theorem fixed_bit_publication (bit who : Bool) (profile : BehavioralProfile program)
    (honest : profile who = sourceBitProfile (PMF.pure bit) (PMF.pure bit) who)
    (s : Config Bool simpleExpr setup.program.terminalCtx)
    (member : s ∈ (setup.run profile).support) :
    who ∉ s.disqualified ∧
      (if who then s.state.get .here else s.state.get (.there .here)) = .success bit := by
  obtain ⟨other, run⟩ := unilateral_run _ profile who honest
  rw [run] at member
  obtain ⟨choice, _, tail⟩ := (PMF.mem_support_bind_iff ..).mp member
  rw [PMF.pure_bind] at tail
  let pair := ownAndOther who bit choice
  obtain ⟨a, b, rfl, opened⟩ :=
    publication_of_honest _ profile who honest pair.1 pair.2 (by cases who <;> rfl) s tail
  exact (show ∀ (p v : Bool) (c : Binding) (a b : Bool), (if p then b else a) = true →
    let pair := ownAndOther p v c
    let final := publishedPair pair.1 pair.2 a b
    p ∉ final.disqualified ∧
      (if p then final.state.get .here else final.state.get (.there .here)) = .success v
    by decide) who bit choice a b opened

/-- Against every source opponent a fair opening always earns at least the losing
successful payment, even on an individual terminal execution. -/
theorem fair_bit_minimum (profile : BehavioralProfile program) (who : Bool)
    (honest : profile who = sourceBitProfile (uniformLaw Bool) (uniformLaw Bool) who)
    (s : Config Bool simpleExpr setup.program.terminalCtx)
    (member : s ∈ (setup.run profile).support) :
    74 ≤ disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0) s who := by
  obtain ⟨other, run⟩ := unilateral_run _ profile who honest
  rw [run] at member
  obtain ⟨choice, _, played⟩ := (PMF.mem_support_bind_iff ..).mp member
  obtain ⟨bit, _, reached⟩ := (PMF.mem_support_bind_iff ..).mp played
  let pair := ownAndOther who bit choice
  have clean := publish_pointwise profile who honest pair.1 pair.2 (by cases who <;> rfl) s reached
  have floor : ∀ (e o : Binding) (p : Bool), 74 ≤ protectedCash e o p := by decide
  exact (show (74 : ℝ) ≤ protectedCash pair.1 pair.2 who by exact_mod_cast floor ..).trans clean

/-- A fair private commitment followed by disclosure secures an expected 100 against
every behavioral source policy, including missed bindings and adaptive withholding. -/
theorem fair_bit_security (profile : BehavioralProfile program) (who : Bool)
    (honest : profile who = sourceBitProfile (uniformLaw Bool) (uniformLaw Bool) who) :
    100 ≤ expect (setup.run profile)
      (fun s => disqualificationTerminalUtility setup (fun _ => ()) sourceUtility (fun _ => 0) s
        who) := by
  obtain ⟨other, run⟩ := unilateral_run _ profile who honest
  rw [run]
  erw [expect_bind_tower _ _ _ (payout_integrable _ who), ← expect_constant other 100]
  apply expect_mono _ (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
  intro choice _
  rw [expect_bind_tower _ _ _ (payout_integrable _ who)]
  let cashFloor := fun bit =>
    let pair := ownAndOther who bit choice
    (protectedCash pair.1 pair.2 who : ℝ)
  have hundred : expect (uniformLaw Bool) cashFloor = 100 := by
    rw [expect_eq_sum, Fintype.sum_bool]
    have own (x : Bool) : proposedBit (some (.success x)) = x := rfl
    cases who <;> cases h : proposedBit choice <;>
      norm_num [cashFloor, protectedCash, ownAndOther, own, uniformLaw_apply, cash,
        even, odd, h]
  rw [← hundred]
  apply expect_mono _ (payoffIntegrable_of_finite ..) (payoffIntegrable_of_finite ..)
  intro bit _
  apply publish_floor profile who honest
  cases who <;> rfl

end Vegas.Examples.OddsEvens
