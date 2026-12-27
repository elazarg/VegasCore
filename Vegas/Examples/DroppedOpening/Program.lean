module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Source
public import Vegas.Source.Language.IndependentInputs
public import Vegas.Game.Program.ExitPayoff
public import GameTheoryExtensions.Analysis.Protocol.Decisions.SequentialSupportInvariant
public import GameTheoryExtensions.Analysis.Protocol.Beliefs.CrossSiteBeliefs
public import GameTheory.Analysis.Protocol.BeliefTransport

@[expose] public section

/-! # A bet on a player that may leave

Alice has a private label. She opens her bit or leaves. Then Bob bets on the label, and may also
stay out of the bet. Alice wants to stay in the game if her label is good, and to leave if it is
bad. So in every sequential equilibrium she opens exactly if the label is good
(`Vegas.Examples.DroppedOpening.alice_opens`), and Bob bets on a good label if she has opened, and
on a bad one if she has left (`Vegas.Examples.DroppedOpening.bob_bets`).

The private inputs are independent (`Vegas.Examples.DroppedOpening.independentInputs`): only Alice
has any. But Bob's payoff depends on Alice's label also after she has left
(`Vegas.Examples.DroppedOpening.not_failedInputsIrrelevant`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability LateOpeningSource

/-- What a bet on Alice's label pays. The answer `1` says that the label is bad, which is label
`0`, and the answer `2` that it is good. Every other answer is no bet. -/
def bet (label : Fin 3) (answer : Answer) : ℝ :=
  if answer.val = 1 then (if label = 0 then 1 else -2)
  else if answer.val = 2 then (if label = 0 then -2 else 1) else 0

/-- Alice gets one if her label is good, and loses one if it is bad. Bob gets what his bet pays. -/
def utility (result : Parameter × PublicOutcome program) (who : Player) : ℝ :=
  if who = alice then if result.1.2 = 0 then -1 else 1
  else match bobResult result.2 with
    | .failure => 0
    | .success answer => bet result.1.2 answer

/-- Alice may leave for nothing. Bob loses two if he fails. -/
def exitPayoff (who : Player) : ℝ := if who = alice then 0 else -2

/-- The payoffs of the program. -/
abbrev pays : Player → (setup.offeredProtocol true).History → ℝ :=
  programPayoff parameter utility exitPayoff

section States

variable (bit : Bool) (label : Fin 3) (opens : Bool)

/-- Alice has opened her bit, or has left. It is Bob's turn to bet. -/
def betState : setup.ProtocolState := some (.inr (.inl (afterAliceConfig bit label opens)))

/-- Bob has bet, or has done nothing. -/
def sealedState (choice : Option (PublicationResult Answer)) : setup.ProtocolState :=
  some (.inr (.inr (.inl (commitSuccessor 3 answerGuard (afterAliceConfig bit label opens)
    choice))))

/-- How the game ends. -/
def overConfig (choice : Option (PublicationResult Answer)) (shown : Bool) :
    Config Player simpleExpr program.terminalCtx :=
  revealSuccessor 4 .here
    (commitSuccessor 3 answerGuard (afterAliceConfig bit label opens) choice) shown

/-- The game is over. -/
def overState (choice : Option (PublicationResult Answer)) (shown : Bool) : setup.ProtocolState :=
  some (.inr (.inr (.inr (overConfig bit label opens choice shown))))

/-- The states after Alice's decision. -/
def Later (state : setup.ProtocolState) : Prop :=
  state = betState bit label opens ∨ (∃ choice, state = sealedState bit label opens choice) ∨
    ∃ choice shown, state = overState bit label opens choice shown

/-- The states after Bob's bet. -/
def Sealed (choice : Option (PublicationResult Answer)) (state : setup.ProtocolState) : Prop :=
  state = sealedState bit label opens choice ∨
    ∃ shown, state = overState bit label opens choice shown

variable {bit label opens}

theorem drawn_step {joint} (legal : (setup.offeredProtocol true).Legal (drawnState bit label) joint)
    {target} (reached : target ∈ ((setup.offeredProtocol true).step (drawnState bit label)
      ⟨joint, legal⟩).support) :
    target = betState bit label (OwnAction.disclosure (joint alice)) := by
  change target ∈ ((PMF.pure _).map some).support at reached
  rw [PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

theorem bet_step {joint} (legal : (setup.offeredProtocol true).Legal (betState bit label opens)
      joint) {target} (reached : target ∈ ((setup.offeredProtocol true).step
      (betState bit label opens) ⟨joint, legal⟩).support) :
    target = sealedState bit label opens
      (OwnAction.binding (L := simpleExpr) bob 3 (.range 0 5) (joint bob)) := by
  change target ∈ (((PMF.pure _).map Sum.inr).map some).support at reached
  rw [PMF.pure_map, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

theorem sealed_step {choice joint}
    (legal : (setup.offeredProtocol true).Legal (sealedState bit label opens choice) joint)
    {target} (reached : target ∈ ((setup.offeredProtocol true).step
      (sealedState bit label opens choice) ⟨joint, legal⟩).support) :
    target = overState bit label opens choice (OwnAction.disclosure (joint bob)) := by
  change target ∈ ((((PMF.pure _).map Sum.inr).map Sum.inr).map some).support at reached
  rw [PMF.pure_map, PMF.pure_map, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

theorem over_terminal (choice : Option (PublicationResult Answer)) (shown : Bool) :
    (setup.offeredProtocol true).terminal (overState bit label opens choice shown) := trivial

theorem sealed_closed {choice : Option (PublicationResult Answer)} (state) (joint)
    (legal : (setup.offeredProtocol true).Legal state joint) (target)
    (inside : Sealed bit label opens choice state)
    (reached : target ∈ ((setup.offeredProtocol true).step state ⟨joint, legal⟩).support) :
    Sealed bit label opens choice target := by
  rcases inside with rfl | ⟨shown, rfl⟩
  · exact .inr ⟨_, sealed_step legal reached⟩
  · exact (legal.1 (over_terminal ..)).elim

theorem later_closed (state) (joint) (legal : (setup.offeredProtocol true).Legal state joint)
    (target) (inside : Later bit label opens state)
    (reached : target ∈ ((setup.offeredProtocol true).step state ⟨joint, legal⟩).support) :
    Later bit label opens target := by
  rcases inside with rfl | ⟨choice, rfl⟩ | ⟨choice, shown, rfl⟩
  · exact .inr (.inl ⟨_, bet_step legal reached⟩)
  · exact .inr (.inr ⟨_, _, sealed_step legal reached⟩)
  · exact (legal.1 (over_terminal ..)).elim

private theorem over_label (choice : Option (PublicationResult Answer)) (shown : Bool) :
    (setup.parameterOutcome parameter (overConfig bit label opens choice shown)).1.2 = label := by
  cases opens <;> rcases choice with _ | _ | answer <;> cases shown <;>
    exact congrArg Prod.snd (parameter_sourceInitial bit label)

private theorem alice_left (choice : Option (PublicationResult Answer)) (shown : Bool) :
    alice ∈ (overConfig bit label opens choice shown).disqualified ↔ opens = false := by
  cases opens
  · refine iff_of_true ?_ rfl
    rcases choice with _ | _ | answer <;> cases shown <;>
      first
      | exact (by decide : alice ∈ ({alice} : Finset Player))
      | exact (by decide : alice ∈ insert bob ({alice} : Finset Player))
  · refine iff_of_false ?_ nofun
    rcases choice with _ | _ | answer <;> cases shown <;>
      first
      | exact (by decide : alice ∉ (∅ : Finset Player))
      | exact (by decide : alice ∉ ({bob} : Finset Player))

private theorem bob_over (choice : Option (PublicationResult Answer)) (shown : Bool) :
    bob ∈ (overConfig bit label opens choice shown).disqualified ∨
      ∃ answer, choice = some (.success answer) ∧
        bobResult (setup.parameterOutcome parameter
          (overConfig bit label opens choice shown)).2 = .success answer := by
  cases opens <;> rcases choice with _ | _ | answer <;> cases shown <;>
    first
    | exact .inr ⟨answer, rfl, rfl⟩
    | exact .inl (by decide : bob ∈ ({bob} : Finset Player))
    | exact .inl (by decide : bob ∈ insert bob ({alice} : Finset Player))

/-- Alice's payoff depends only on her own decision and her label. -/
theorem alice_pays {final : (setup.offeredProtocol true).History}
    (ended : (setup.offeredProtocol true).terminal final.state)
    (inside : Later bit label opens final.state) :
    pays alice final = if opens then if label = 0 then -1 else 1 else 0 := by
  rcases inside with same | ⟨choice, same⟩ | ⟨choice, shown, same⟩
  · rw [same] at ended; exact ended.elim
  · rw [same] at ended; exact ended.elim
  · unfold pays programPayoff
    rw [same]
    change (if alice ∈ (overConfig bit label opens choice shown).disqualified then exitPayoff alice
      else if (setup.parameterOutcome parameter
        (overConfig bit label opens choice shown)).1.2 = 0 then -1 else 1) = _
    rw [over_label]
    cases opens <;> simp [alice_left, exitPayoff]

/-- Bob's payoff is what his bet pays, and `-2` if he has failed. -/
theorem bob_pays {choice : Option (PublicationResult Answer)}
    {final : (setup.offeredProtocol true).History}
    (ended : (setup.offeredProtocol true).terminal final.state)
    (inside : Sealed bit label opens choice final.state) :
    pays bob final = -2 ∨ ∃ answer, choice = some (.success answer) ∧
      pays bob final = bet label answer := by
  rcases inside with same | ⟨shown, same⟩
  · rw [same] at ended; exact ended.elim
  · unfold pays programPayoff
    rw [same]
    change (if bob ∈ (overConfig bit label opens choice shown).disqualified then (-2 : ℝ)
      else utility (setup.parameterOutcome parameter (overConfig bit label opens choice shown))
        bob) = -2 ∨ ∃ answer, _ ∧ (if bob ∈ (overConfig bit label opens choice shown).disqualified
          then (-2 : ℝ) else utility (setup.parameterOutcome parameter
            (overConfig bit label opens choice shown)) bob) = _
    by_cases failed : bob ∈ (overConfig bit label opens choice shown).disqualified
    · exact .inl (ite_eq_left failed)
    · obtain ⟨answer, sent, seen⟩ := (bob_over choice shown).resolve_left failed
      refine .inr ⟨answer, sent, (ite_eq_right failed).trans ?_⟩
      simp only [utility, show bob ≠ alice by decide, ↓reduceIte, seen, over_label]

/-- If Bob makes a bet and opens it, then he gets what it pays. -/
theorem bob_pays_opened {answer : Answer} {final : (setup.offeredProtocol true).History}
    (same : final.state = overState bit label opens (some (.success answer)) true) :
    pays bob final = bet label answer := by
  unfold pays programPayoff
  rw [same]
  have inside : bob ∉ (overConfig bit label opens (some (.success answer)) true).disqualified := by
    cases opens
    · exact (by decide : bob ∉ ({alice} : Finset Player))
    · exact (by decide : bob ∉ (∅ : Finset Player))
  have seen : bobResult (setup.parameterOutcome parameter
      (overConfig bit label opens (some (.success answer)) true)).2 = .success answer := by
    cases opens <;> rfl
  refine (ite_eq_right inside).trans ?_
  simp only [utility, show bob ≠ alice by decide, ↓reduceIte, seen, over_label]

end States

/-! ## The two conditions -/

/-- **The private inputs are independent.** Only Alice has any. -/
theorem independentInputs : setup.IndependentInputs := by
  have mine (first second : State simpleExpr initialCtx) :
      State.join alice first second = first := by
    funext name cell member
    cases member with
    | here => rfl
    | there member => cases member with
      | here => rfl
      | there member => cases member
  have others (first second : State simpleExpr initialCtx) :
      State.join bob first second = second := by
    funext name cell member
    cases member with
    | here => rfl
    | there member => cases member with
      | here => rfl
      | there member => cases member
  intro who first second _
  change Fin 2 at who
  fin_cases who
  · exact (congrArg₂ (fun x y => setup.initialDistribution x * setup.initialDistribution y)
      (mine first second) (mine second first)).symm
  · exact (mul_comm _ _).trans (congrArg₂ (fun x y => setup.initialDistribution x *
      setup.initialDistribution y) (others first second) (others second first)).symm

/-- **The inputs of a player that has left matter**: Bob still bets on Alice's label. -/
theorem not_failedInputsIrrelevant : ¬ setup.FailedInputsIrrelevant parameter utility := by
  intro irrelevant
  let final := overConfig true 0 false (some (.success (answerValue 1))) true
  have supported (label : Fin 3) : sourceInitial true label ∈ setup.initialDistribution.support :=
    (initialDistribution_support _).mpr ⟨_, _, rfl⟩
  have failed : (publicOutcome program final).disqualified = {alice} := rfl
  have result : bobResult (publicOutcome program final) = .success (answerValue 1) := rfl
  have same := irrelevant _ (supported 0) _ (supported 1) (publicOutcome program final) bob
    (failed ▸ by decide) fun other inside => by
      have here : other = bob := by
        rw [failed] at inside
        revert inside other
        decide
      subst here
      refine sourceObserve_congr bob _ _ ?_ ?_ ?_ ?_ <;> intro _ _ cell <;>
        (cases cell with | there cell => cases cell with | there cell => cases cell)
  have pays (label : Fin 3) : utility (parameter (sourceInitial true label),
      publicOutcome program final) bob = bet label (answerValue 1) := by
    unfold utility
    rw [result, ite_eq_right (by decide)]
    fin_cases label <;> rfl
  rw [pays, pays] at same
  norm_num [bet, answerValue] at same

end Vegas.Examples.DroppedOpening
