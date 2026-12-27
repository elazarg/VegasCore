module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Certified disclosure in the two-venue coordination game

The sender commits to a venue and chooses whether to disclose it. The recipient can condition
on silence or either certificate. The completed-round payouts are those of Coordination.vg.
-/

noncomputable section
namespace Vegas.Examples.CoordinationDisclosure

open GameTheory GameTheory.Math.Probability

/-- Alice's action specifies both her binding and whether to send its certificate. -/
structure Binding where
  opera : Bool
  disclose : Bool
  deriving DecidableEq, Fintype

def Binding.signal (a : Binding) : Option Bool := if a.disclose then some a.opera else none

abbrev Reply := Option Bool → PMF Bool

def play (sender : PMF Binding) (reply : Reply) : PMF (Binding × Bool) :=
  sender.bind fun a => (reply a.signal).map fun b => (a, b)

/-- False designates Alice and true designates Bob. -/
def game : GameForm Bool where
  sig := { Strategy := fun | false => PMF Binding | true => Reply, Outcome := Binding × Bool }
  play profile := play (profile false) (profile true)

def cash (result : Binding × Bool) (bob : Bool) : ℝ :=
  if result.1.opera = result.2 then (if result.2 = bob then 4 else 16) else 1

/-- Expected charge per disclosed certificate. Silence is free. -/
def payoff (charge : ℝ) (result : Binding × Bool) (bob : Bool) : ℝ :=
  cash result bob - if !bob && result.1.disclose then charge else 0

def silentSender : PMF Binding :=
  mix (5 / 6) (by norm_num) (by norm_num) (PMF.pure ⟨true, false⟩) (PMF.pure ⟨false, false⟩)

def mixedReply : PMF Bool :=
  mix (1 / 6) (by norm_num) (by norm_num) (PMF.pure true) (PMF.pure false)

def profile (sender : PMF Binding) (reply : Reply) : Profile game.sig
  | false => sender
  | true => reply

private theorem value (charge : ℝ) (sender : PMF Binding) (reply : Reply) (bob : Bool) :
    expect (play sender reply) (payoff charge · bob) =
      expect sender (fun a => expect (reply a.signal) (fun b => payoff charge (a, b) bob)) := by
  simp only [play, expect_bind_of_finite, expect_map, Function.comp_def]

private theorem sender_mixed_value (charge : ℝ) (a : Binding) :
    expect mixedReply (fun b => payoff charge (a, b) false) =
      7 / 2 - if a.disclose then charge else 0 := by
  rw [mixedReply, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
  rcases a with ⟨bit, disclose⟩
  cases bit <;> cases disclose <;> norm_num [payoff, cash] <;> ring

private theorem recipient_quiet_value (charge : ℝ) (reply : Reply) :
    expect (play silentSender reply) (payoff charge · true) = 7 / 2 := by
  rw [value, silentSender, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
  have mass := pmf_weight_tsum_one (reply none)
  rw [tsum_fintype, Fintype.sum_bool] at mass
  simp only [Binding.signal, Bool.false_eq_true, ↓reduceIte, expect_eq_sum, Fintype.sum_bool]
  norm_num [payoff, cash] at *
  linarith

def followCertificate : Reply
  | none => mixedReply
  | some venue => PMF.pure venue

private theorem sender_quiet_value (charge : ℝ) (reply : Reply) (silent : reply none = mixedReply) :
    expect (play silentSender reply) (payoff charge · false) = 7 / 2 := by
  rw [value, silentSender, expect_mix _ _ _ _ _ _ (payoffIntegrable_of_finite ..)
    (payoffIntegrable_of_finite ..), expect_pure, expect_pure]
  simp only [Binding.signal, Bool.false_eq_true, ↓reduceIte, silent, sender_mixed_value]
  norm_num

/-- The silent profile pays both players 7/2. Following a certificate is optimal
at both venues, including at a signal of zero probability. -/
theorem certificate_values (charge : ℝ) :
    (∀ who, expect (play silentSender followCertificate) (payoff charge · who) = 7 / 2) ∧
      ∀ venue (deviation : PMF Bool),
        expect deviation (fun b => payoff charge (⟨venue, true⟩, b) true) ≤
          expect (followCertificate (some venue))
            (fun b => payoff charge (⟨venue, true⟩, b) true) := by
  constructor
  · intro who
    cases who
    · exact sender_quiet_value charge _ rfl
    · exact recipient_quiet_value charge _
  · intro venue deviation
    rw [followCertificate, expect_pure]
    apply expect_le_const _ _ (payoffIntegrable_of_finite ..)
    intro b _
    cases venue <;> cases b <;> norm_num [payoff, cash]

/-- With an opponent who ignores certificates, the silent mixed profile is a Nash equilibrium
even when disclosure is free. Alice may correlate her venue and her disclosure decision. -/
theorem ignore_isNash :
    IsεNash game (payoff 0) 0 (profile silentSender (fun _ => mixedReply)) := by
  let : Finite game.sig.Outcome := inferInstanceAs (Finite (Binding × Bool))
  apply (isεNash_iff_expect_le_of_finite _).2
  intro who alternative
  cases who with
  | false =>
    change expect (play alternative (fun _ => mixedReply)) (payoff 0 · false) ≤
      expect (play silentSender (fun _ => mixedReply)) (payoff 0 · false) + 0
    rw [sender_quiet_value 0 (fun _ => mixedReply) rfl, value]
    simp [sender_mixed_value, expect_constant]
  | true =>
    change expect (play silentSender alternative) (payoff 0 · true) ≤
      expect (play silentSender (fun _ => mixedReply)) (payoff 0 · true) + 0
    rw [recipient_quiet_value, recipient_quiet_value, add_zero]

/-- Local optimality at a certified opera decision forces Bob to attend the opera, under
arbitrary beliefs and any charge to Alice. -/
theorem rational_opera_reply (reply : Reply) (charge : ℝ)
    (optimal : ∀ alternative : PMF Bool,
      expect alternative (fun b => payoff charge (⟨true, true⟩, b) true) ≤
        expect (reply (some true)) (fun b => payoff charge (⟨true, true⟩, b) true)) :
    reply (some true) = PMF.pure true := by
  have bound := optimal (PMF.pure true)
  have mass := pmf_weight_tsum_one (reply (some true))
  rw [tsum_fintype, Fintype.sum_bool] at mass
  rw [expect_pure, expect_eq_sum, Fintype.sum_bool] at bound
  norm_num [payoff, cash] at bound
  have pos := ENNReal.toReal_nonneg (a := reply (some true) false)
  have zero : (reply (some true) false).toReal = 0 := by linarith
  apply PMF.ext
  intro bit
  apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
  cases bit <;> simp [PMF.pure_apply, zero] at *; linarith

/-- For every profile giving Alice the intended payoff, sequentially optimizing Bob's
certified reply exposes a profitable root deviation whenever the expected charge is below
25/2. This applies also to profiles that randomize over disclosure on path. -/
theorem disclosure_obstruction (charge : ℝ) (cheap : charge < 25 / 2)
    (sender : PMF Binding) (reply : Reply)
    (intended : expect (play sender reply) (payoff charge · false) = 7 / 2)
    (optimal : ∀ alternative : PMF Bool,
      expect alternative (fun b => payoff charge (⟨true, true⟩, b) true) ≤
        expect (reply (some true)) (fun b => payoff charge (⟨true, true⟩, b) true)) :
    ¬ IsεNash game (payoff charge) 0 (profile sender reply) := by
  let : Finite game.sig.Outcome := inferInstanceAs (Finite (Binding × Bool))
  intro nash
  have bound := (isεNash_iff_expect_le_of_finite _).1 nash false (PMF.pure ⟨true, true⟩)
  change expect (play (PMF.pure ⟨true, true⟩) reply) (payoff charge · false) ≤
    expect (play sender reply) (payoff charge · false) + 0 at bound
  rw [intended, value, expect_pure] at bound
  have follows := rational_opera_reply reply charge optimal
  simp [Binding.signal, follows, expect_pure, payoff, cash] at bound
  linarith

/-- At the threshold, the same silent mixed play is Nash even with credible responses to
both certificates. Disclosing the preferred venue attains the binding incentive constraint. -/
theorem follow_isNash (charge : ℝ) (funded : 25 / 2 ≤ charge) :
    IsεNash game (payoff charge) 0 (profile silentSender followCertificate) := by
  let : Finite game.sig.Outcome := inferInstanceAs (Finite (Binding × Bool))
  apply (isεNash_iff_expect_le_of_finite _).2
  intro who alternative
  cases who with
  | true =>
    change expect (play silentSender alternative) (payoff charge · true) ≤
      expect (play silentSender followCertificate) (payoff charge · true) + 0
    rw [recipient_quiet_value, recipient_quiet_value, add_zero]
  | false =>
    change expect (play alternative followCertificate) (payoff charge · false) ≤
      expect (play silentSender followCertificate) (payoff charge · false) + 0
    rw [sender_quiet_value charge followCertificate rfl, value, add_zero]
    apply expect_le_const _ _ (payoffIntegrable_of_finite _ _)
    rintro ⟨venue, disclose⟩ _
    cases disclose with
    | false =>
      change expect mixedReply (fun b => payoff charge (⟨venue, false⟩, b) false) ≤ _
      rw [sender_mixed_value]
      simp
    | true =>
      cases venue <;> norm_num [Binding.signal, followCertificate, expect_pure, payoff, cash] <;>
        linarith

end Vegas.Examples.CoordinationDisclosure
