module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.StoppedTerminalBound
public import GameTheoryExtensions.Math.Probability.Expectation

@[expose] public section

/-! # One-sided comparison of continuations

Compare the deviator's continuation values across two executions. A proof
may close a pair immediately with a payoff bound, or couple later histories
with a well-founded progress argument and an expected slack budget.
Local couplings may advance the two executions by different amounts.
-/

noncomputable section

namespace GameTheory.Math.Probability

/-- Compare two value functions by induction on pairs. At a related pair,
either prove the payoff bound directly or take a coupled step with
progress and enough remaining expected slack. The two marginals may
come from different stepping or stopping rules. -/
theorem value_le_of_coupled_frontiers {A B : Type*}
    (candidate : A → ℝ) (reference : B → ℝ) (related : A × B → Prop)
    (progress : (A × B) → (A × B) → Prop) (terminates : WellFounded progress)
    (slack : A × B → ℝ)
    (step : ∀ pair, related pair →
      candidate pair.1 ≤ reference pair.2 + slack pair ∨
      ∃ joint : PMF (A × B),
        candidate pair.1 ≤ expect (joint.map Prod.fst) candidate ∧
        expect (joint.map Prod.snd) reference ≤ reference pair.2 ∧
        (∀ next ∈ joint.support, related next ∧ progress next pair) ∧
        expect joint slack ≤ slack pair ∧
        PayoffIntegrable joint (candidate ∘ Prod.fst) ∧
        PayoffIntegrable joint (reference ∘ Prod.snd) ∧ PayoffIntegrable joint slack) :
    ∀ pair, related pair → candidate pair.1 ≤ reference pair.2 + slack pair := by
  intro pair
  induction pair using terminates.induction with
  | h pair ih =>
    intro admitted
    rcases step pair admitted with direct |
      ⟨joint, first, second, advance, budget, firstIntegrable, secondIntegrable, slackIntegrable⟩
    · exact direct
    rw [expect_map] at first second
    have compared : expect joint (candidate ∘ Prod.fst) ≤
        expect joint (fun next => (reference ∘ Prod.snd) next + slack next) := by
      apply expect_mono _ firstIntegrable (payoffIntegrable_add secondIntegrable slackIntegrable)
      intro next reached
      obtain ⟨valid, smaller⟩ := advance next reached
      exact ih next smaller valid
    rw [expect_add secondIntegrable slackIntegrable] at compared
    exact first.trans (compared.trans (add_le_add second budget))

end GameTheory.Math.Probability

namespace GameTheory.Protocol.InformationModel

open GameTheory.Math.Probability

variable {Player Other : Type*} {E : ExecutionProtocol Player} {T : ExecutionProtocol Other}
  [E.FiniteMovers] [T.FiniteMovers] (M : InformationModel E) (N : InformationModel T)

/-- Terminal expected payoff is the average of the continuation value at an
arbitrary stopping frontier. -/
theorem expect_terminal_eq_expect_until (certificate : E.WellFoundedHistories)
    (profile : ∀ who, M.BehavioralPolicy who) (stopped : E.History → Prop)
    (start : E.History) (payoff : E.History → ℝ)
    (integrable : PayoffIntegrable (M.runBehavioralTerminalFrom certificate profile start) payoff) :
    expect (M.runBehavioralTerminalFrom certificate profile start) payoff =
      expect (M.runBehavioralUntil certificate profile stopped start) (fun history =>
        expect (M.runBehavioralTerminalFrom certificate profile history) payoff) := by
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil certificate profile stopped start]
    at integrable ⊢
  exact expect_bind_tower _ _ _ integrable

/-- At coupled stopping frontiers, a candidate upper bound and reference
lower bound suffice for one-sided terminal payoff transfer. Each frontier
can cut execution at different histories, including a nonterminal exit.
The bound on each side only needs to hold on its stopped support. -/
theorem expect_terminal_le_of_coupled_stops
    (candidateEnds : E.WellFoundedHistories) (referenceEnds : T.WellFoundedHistories)
    (candidate : ∀ who, M.BehavioralPolicy who) (reference : ∀ who, N.BehavioralPolicy who)
    (candidateStop : E.History → Prop) (referenceStop : T.History → Prop)
    (candidateStart : E.History) (referenceStart : T.History)
    (candidatePayoff : E.History → ℝ) (referencePayoff : T.History → ℝ)
    (joint : PMF (E.History × T.History))
    (candidateLaw : joint.map Prod.fst =
      M.runBehavioralUntil candidateEnds candidate candidateStop candidateStart)
    (referenceLaw : joint.map Prod.snd =
      N.runBehavioralUntil referenceEnds reference referenceStop referenceStart)
    (candidateIntegrable :
      PayoffIntegrable (M.runBehavioralTerminalFrom candidateEnds candidate candidateStart)
        candidatePayoff)
    (referenceIntegrable :
      PayoffIntegrable (N.runBehavioralTerminalFrom referenceEnds reference referenceStart)
        referencePayoff)
    (upper : E.History → ℝ) (lower : T.History → ℝ) (slack : ℝ)
    (candidateBound : ∀ history ∈ (joint.map Prod.fst).support,
      expect (M.runBehavioralTerminalFrom candidateEnds candidate history) candidatePayoff ≤
        upper history)
    (referenceBound : ∀ history ∈ (joint.map Prod.snd).support,
      lower history ≤
        expect (N.runBehavioralTerminalFrom referenceEnds reference history) referencePayoff)
    (ordered : ∀ pair ∈ joint.support, upper pair.1 ≤ lower pair.2 + slack) :
    expect (M.runBehavioralTerminalFrom candidateEnds candidate candidateStart) candidatePayoff ≤
      expect (N.runBehavioralTerminalFrom referenceEnds reference referenceStart) referencePayoff +
        slack := by
  rw [M.expect_terminal_eq_expect_until candidateEnds candidate candidateStop candidateStart
      candidatePayoff candidateIntegrable, ← candidateLaw,
    N.expect_terminal_eq_expect_until referenceEnds reference referenceStop referenceStart
      referencePayoff referenceIntegrable, ← referenceLaw]
  rw [expect_map, expect_map]
  let candidateValue history :=
    expect (M.runBehavioralTerminalFrom candidateEnds candidate history) candidatePayoff
  let referenceValue history :=
    expect (N.runBehavioralTerminalFrom referenceEnds reference history) referencePayoff
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil candidateEnds candidate
    candidateStop candidateStart, ← candidateLaw] at candidateIntegrable
  rw [N.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil referenceEnds reference
    referenceStop referenceStart, ← referenceLaw] at referenceIntegrable
  have first : PayoffIntegrable joint (candidateValue ∘ Prod.fst) :=
    (payoffIntegrable_map_iff _ _ _).mp
      (payoffIntegrable_bind_conditionalExpectation _ _ _ candidateIntegrable)
  have second : PayoffIntegrable joint (referenceValue ∘ Prod.snd) :=
    (payoffIntegrable_map_iff _ _ _).mp
      (payoffIntegrable_bind_conditionalExpectation _ _ _ referenceIntegrable)
  have compared : expect joint (candidateValue ∘ Prod.fst) ≤
      expect joint (fun pair => (referenceValue ∘ Prod.snd) pair + (fun _ => slack) pair) := by
    apply expect_mono _ first
      (payoffIntegrable_add second (payoffIntegrable_constant joint slack))
    intro pair member
    have left := candidateBound pair.1 ((PMF.mem_support_map_iff _ _ _).mpr ⟨pair, member, rfl⟩)
    have right := referenceBound pair.2 ((PMF.mem_support_map_iff _ _ _).mpr ⟨pair, member, rfl⟩)
    exact left.trans ((ordered pair member).trans (add_le_add right le_rfl))
  rw [expect_add second (payoffIntegrable_constant joint slack), expect_constant] at compared
  exact compared

end GameTheory.Protocol.InformationModel
