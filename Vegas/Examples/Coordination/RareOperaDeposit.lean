module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.RareOpera
public import Vegas.Examples.Coordination.DepositBound
public import Vegas.Game.Client.Deposit

@[expose] public section

/-! # Necessary collateral when the preferred venue is rare in the source -/

noncomputable section
namespace Vegas.Examples.CoordinationService

open SourceProgram Interaction EventGraphRuntime OddsEvens OddsEvensService
local notation "rt" => OddsEvensService.timeouts

private theorem rareOpera_default (t : ℝ) (a b : PublicationResult Bool) (i : Player)
    (failed : (if i then b else a) = .failure) : rareOperaCash t a b i = 0 := by
  cases i with
  | false => change a = .failure at failed; subst a; cases b <;> rfl
  | true => change b = .failure at failed; subst b; cases a <;> rfl

private def rareOperaOpening (t : Set.Ioo (0 : ℝ) 1) : SenderOpeningPayoff
    (disqualificationBase setup rt (fun _ => ()) (publicationUtility (rareOperaCash t))
      (fun _ => 0) leaks) where
  floor := 20 * t.val
  positive := mul_pos (by norm_num) t.property.1
  active c legal done alive := by
    obtain ⟨a, b, left, right, paid⟩ := publication_settlement _ (rareOpera_default t) c legal done
    have good := publication_ne_failure_of_active c legal even alive a b left right
    change a ≠ .failure at good
    rw [paid]
    rcases a with _ | a
    · exact (good rfl).elim
    · rcases b with _ | (_ | _) <;> dsimp [rareOperaCash, even] <;> linarith [t.property.2]
  disqualified c := disqualificationBase_of_disqualified setup rt (fun _ => ())
    (publicationUtility (rareOperaCash t)) (fun _ => 0) leaks c even

/-- Quarter coverage and a rare source choice force at least the squared
probability of the other venue times the certified deposit. -/
theorem rareOpera_deposit_le (t : Set.Ioo (0 : ℝ) 1) (deposit : Player → ℝ)
    (funded : ∀ i, 0 ≤ deposit i)
    (realizes : (rareOperaSpec t).ImplementsAtDeposit (rareOperaAssessment t) deposit) :
    80 * (1 - t.val)^2 ≤ deposit even := by
  obtain ⟨a, eq, read⟩ := realizes
  have receiver (s : app.ProtocolState) :
      disqualificationBase setup rt (fun _ => ()) (publicationUtility (rareOperaCash t))
        (fun _ => 0) leaks s odd =
      disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks s odd := by
    cases s with
    | none => rfl
    | some c =>
      unfold disqualificationBase disqualificationReadoutUtility
      cases sourceReadout setup rt leaks (some c) <;> rfl
  have gap := certified_match_gain_le_charge (rareOperaCash t) (rareOpera_default t)
    (rareOperaOpening t) receiver (rareOperaAssessment t) deposit funded a eq read
  rw [rareOpera_sender_mean] at gap
  change 20 - _ ≤ deposit even / 4 at gap
  nlinarith

end Vegas.Examples.CoordinationService
