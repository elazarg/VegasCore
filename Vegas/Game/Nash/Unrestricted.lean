module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Settlement
public import Vegas.Game.Nash.AdmittedOutcome
public import GameTheoryExtensions.Analysis.UtilityComparison

@[expose] public section

/-! # Nash equilibria of clients against every ledger policy

Clients that act at their first turn have the payoffs of the program. A deviating player that
sends any packets at any time has the payoff of a deviation in the program, less what an audit
charges. Hence a profile and its clients are Nash equilibria for the same errors
(`Vegas.LedgerSetup.isεNash_unrestrictedClients_iff`).

Clients that defer reach every state with nearly the same probability, whoever deviates. With
settled payoffs in an interval of length `R` they lose at most twice the deferral error times
`R` (`Vegas.LedgerSetup.isεNash_clients_of_source`).
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Finite Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) (admission : AdmissionRules ledger.setup.program)
  {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)

/-- The game with disqualification of the program, as a normal form. -/
abbrev disqualificationGame : GameForm Player :=
  (ledger.disqualificationModel admission).toBehavioralGameForm
    (instructionCount ledger.setup.program + 1)

/-- The payoffs of that game. -/
abbrev disqualificationGamePayoff (final : (ledger.disqualificationGame admission).sig.Outcome) :
    Player → ℝ :=
  ledger.programPayoff parameter utility final.state

/-- Approximate Nash equilibrium of the game with disqualification. -/
abbrev DisqualificationNash (ε : ℝ) (source : Profile (ledger.disqualificationModel
    admission).behavioralSignature) :
    Prop :=
  IsεNash (ledger.disqualificationGame admission) (ledger.disqualificationGamePayoff admission
    parameter utility) ε source

/-- The program has finitely many histories, so its payoffs are integrable. -/
theorem disqualificationGamePayoff_integrable
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    UtilityIntegrable (ledger.disqualificationGamePayoff admission parameter utility) who
      ((ledger.disqualificationGame admission).play source) :=
  have : Finite (ledger.disqualificationGame admission).sig.Outcome := ledger.setup.finite_history
    (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values) admission
  payoffIntegrable_of_finite _ _

variable
  (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)

local notation "base" => ledger.basePayoff parameter utility
local notation "payoff" => ledger.settledPayoff base sample deposit
local notation "worth" => ledger.disqualificationGamePayoff admission parameter utility

include authentic in
/-- First-turn clients have the payoffs of the program, also after settlement. -/
theorem unrestrictedClients_value (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    expect (ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns source))
        (payoff · who) =
      expect ((ledger.disqualificationGame admission).play source) (worth · who) := by
  refine (expect_congr_on_support fun state reached => ?_).trans
    (ledger.basePayoff_of_outcome_eq parameter utility _ _
      (ExecutionProtocol.History.state (E := ledger.setup.disqualificationProtocol admission))
      (ledger.clients_parameterOutcome_distribution admission parameter turns source) who).2
  change base state who - _ * _ = _
  rw [ledger.clients_charge_eq_zero admission sample authentic _ source state reached, zero_mul,
    sub_zero]

include nonnegative in
/-- **The deviation bound.** Whatever one player does on the ledger against first-turn clients,
some deviation in the program pays that player at least as much. The two have the same law of
initial parameter and public outcome, and charges only lower the payoff. -/
theorem firstTurn_deviation_bound (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player)
    (alternative : ledger.app.Policy) :
    let law := ledger.unrestrictedGame.play
      (Profile.update (ledger.unrestrictedClients admission turns source) who alternative)
    PayoffIntegrable law (payoff · who) ∧
      ∃ deviation : (ledger.disqualificationModel admission).BehavioralPolicy who,
        expect law (payoff · who) ≤
          expect ((ledger.disqualificationGame admission).play (Profile.update source who
            deviation)) (worth · who) := by
  intro law
  obtain ⟨deviation, same⟩ := ledger.deviation_parameterOutcome_distribution admission parameter
    turns source who alternative
  obtain ⟨integrable, value⟩ := ledger.basePayoff_of_outcome_eq parameter utility law _
    (ExecutionProtocol.History.state (E := ledger.setup.disqualificationProtocol admission))
      same who
  have gross := integrable.mpr (ledger.disqualificationGamePayoff_integrable admission parameter
    utility _ who)
  have charges := payoffIntegrable_const_mul (c := deposit who)
    (TerminalAudit.payoffIntegrable_charge law
      (auditObservation (ledgerDeadlines ledger.setup ledger.setup.programOrderDependencies
        ledger.duration) ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.programOrderDependencies ledger.duration
        ledger.leaks sample) who)
  simp only [mul_comm (deposit who)] at charges
  have net : PayoffIntegrable law (payoff · who) := payoffIntegrable_sub gross charges
  refine ⟨net, deviation, le_trans (expect_mono (fun state _ => ?_) net gross) value.le⟩
  exact sub_le_self _ (mul_nonneg (TerminalAudit.charge_mem_Icc _ _ state who).1
    (nonnegative who))

include nonnegative in
theorem firstTurn_integrable (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    UtilityIntegrable payoff who
      (ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns source)) := by
  have own := (ledger.firstTurn_deviation_bound admission parameter utility sample deposit
    nonnegative turns source who (ledger.unrestrictedClients admission turns source who)).1
  rwa [Profile.update_eq_self] at own

include authentic nonnegative in
/-- **Exact correspondence.** First-turn clients have the Nash error of their profile, for
settled payoffs and against every ledger policy, including one with infinitely many packets. -/
theorem isεNash_unrestrictedClients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame payoff ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.DisqualificationNash admission parameter utility ε source := by
  have value := ledger.unrestrictedClients_value admission parameter utility sample authentic
    deposit turns
  constructor
  · intro onLedger
    have reflected := GameForm.isεNash_of_compiled (form := ledger.disqualificationGame admission)
      (upper := worth) (error := 0) (ledger.unrestrictedClients admission turns)
      (ledger.clients_update admission _ source)
      (fun who _ => ledger.disqualificationGamePayoff_integrable admission parameter utility _ who)
      (ledger.firstTurn_integrable admission parameter utility sample deposit nonnegative turns)
      (fun strategies who => by rw [value, sub_self, abs_zero]) onLedger
    rwa [mul_zero, add_zero] at reflected
  · intro inProgram
    have preserved := GameForm.isεNash_of_expected_gain_coverage
      (target := ledger.unrestrictedGame) (targetUtility := payoff) (error := 0)
      (candidate := ledger.unrestrictedClients admission turns source)
      (fun who _ => ledger.disqualificationGamePayoff_integrable admission parameter utility _ who)
      (fun who alternative => (ledger.firstTurn_deviation_bound admission parameter utility
        sample deposit nonnegative turns source who alternative).1) inProgram
      fun who alternative => by
        obtain ⟨_, deviation, bound⟩ := ledger.firstTurn_deviation_bound admission parameter
          utility sample deposit nonnegative turns source who alternative
        refine ⟨deviation, ?_⟩
        rw [value, add_zero]
        exact sub_le_sub_right bound _
    rwa [add_zero] at preserved

/-- The same correspondence with no audit and no deposits. -/
theorem isεNash_unaudited_unrestrictedClients_iff (turns : Nat) (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame base ε (ledger.unrestrictedClients admission turns source) ↔
      ledger.DisqualificationNash admission parameter utility ε source := by
  have free : ledger.settledPayoff base (fun _ => PMF.pure []) (fun _ => 0) = base := by
    funext state who
    simp [settledPayoff, TerminalAudit.utility]
  rw [← ledger.isεNash_unrestrictedClients_iff admission parameter utility (fun _ => PMF.pure [])
    (fun _ observed member => by
      cases (PMF.mem_support_pure_iff _ _).mp member
      exact List.nil_subset _) (fun _ => 0) (fun _ => le_rfl) turns ε source, free]

/-! ## Clients that defer -/

section Deferral

variable {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
  {low : Player → ℝ} {width : ℝ}
  (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => width))

include within in
/-- Payoffs in an interval are integrable on every run. -/
theorem settledPayoff_integrable (players : Profile ledger.unrestrictedGame.sig) (who : Player) :
    UtilityIntegrable payoff who (ledger.unrestrictedGame.play players) :=
  payoffIntegrable_of_bounded_on_support _ _ (C := |low who| + |width|) fun state reached => by
    obtain ⟨lower, upper⟩ := within.bounded ledger players state reached who
    exact abs_le.mpr ⟨by linarith [neg_abs_le (low who), abs_nonneg width],
      by linarith [le_abs_self (low who), le_abs_self width]⟩

include authentic within in
/-- Deferring changes a client's payoff by at most the deferral error times the width. -/
theorem clients_value_close
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player) :
    |expect (ledger.unrestrictedGame.play (ledger.clients admission timing source))
        (payoff · who) -
      expect ((ledger.disqualificationGame admission).play source) (worth · who)| ≤
      timing.deferralError * width := by
  rw [← ledger.unrestrictedClients_value admission parameter utility sample authentic deposit
    turns source who]
  exact (ledger.clients_withinTV admission timing source).abs_expect_sub_le_interval _ (low who)
    width fun state reached => reached.elim (within.bounded ledger _ state · who)
      (within.bounded ledger _ state · who)

include authentic nonnegative within in
/-- **Deferring clients.** The clients of an `ε`-Nash equilibrium of the program have at most the
error `ε + 2 * δ * R` against every ledger policy, for the deferral error `δ` and settled
payoffs in an interval of length `R`. -/
theorem isεNash_clients_of_source (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (equilibrium : ledger.DisqualificationNash admission parameter utility ε source) :
    IsεNash ledger.unrestrictedGame payoff (ε + 2 * timing.deferralError * width)
      (ledger.clients admission timing source) := by
  have integrable := ledger.settledPayoff_integrable parameter utility sample deposit within
  have bounded (left right : Profile ledger.unrestrictedGame.sig) (who : Player) (state)
      (reached : state ∈ (ledger.unrestrictedGame.play left).support ∨
        state ∈ (ledger.unrestrictedGame.play right).support) :=
    reached.elim (within.bounded ledger _ state · who) (within.bounded ledger _ state · who)
  refine GameForm.isεNash_of_expected_gain_coverage (fun who _ => integrable _ who)
    (fun who _ => integrable _ who)
    ((ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic deposit
      nonnegative turns ε source).mpr equilibrium) fun who alternative => ⟨alternative, ?_⟩
  have honest := (ledger.clients_withinTV admission timing source).symm.expect_sub_le
    (payoff · who) (low who) width (bounded _ _ who)
  have deviating := (ledger.clients_update_withinTV admission timing source who
    alternative).expect_sub_le (payoff · who) (low who) width (bounded _ _ who)
  linarith only [honest, deviating]

end Deferral

end Vegas.LedgerSetup
