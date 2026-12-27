module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Unrestricted
public import Vegas.Game.Ledger.ClientPolicy

@[expose] public section

/-! # Nash equilibria of clients in a response menu

A response menu limits what a player can send. A Nash equilibrium against every ledger policy
stays one in every menu that admits it (`Vegas.LedgerSetup.isεNash_restrict`), and a Nash
equilibrium of clients in a menu comes from one of the program, because the menu contains the
clients of every deviation. So the correspondence with the program holds in every menu that
admits all clients.

The bounded raw menu (`Vegas.LedgerSetup.rawMenu`) contains every packet within the message
bounds, also packets that break the rules. It admits all clients
(`Vegas.LedgerSetup.rawMenu_admits`).
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Finite Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) (menu : ledger.app.ResponseMenu)

/-- A Nash equilibrium against every ledger policy stays one when a menu that admits it limits
the packets of all players. -/
theorem isεNash_restrict (utility : ledger.app.ProtocolState → Player → ℝ) {ε : ℝ}
    (players : Profile ledger.unrestrictedGame.sig)
    (covered : ledger.Admits menu players)
    (equilibrium : IsεNash ledger.unrestrictedGame utility ε players) :
    IsεNash (ledger.gameForm menu) (fun final => utility final.state) ε
      (ledger.restrict menu players) := by
  have honest := menu.run_restrict_eq_roundsFrom (initialDistribution ledger.setup)
    ledger.horizon ledger.builder players covered
  rw [isεNash_iff] at equilibrium ⊢
  intro who replacement
  have deviating := menu.run_restrict_update_eq_roundsFrom (initialDistribution ledger.setup)
    ledger.horizon ledger.builder players covered who replacement
  have compared := equilibrium who (ledger.app.decodePolicy (menu.embedPolicy _ _ _ who
    replacement))
  dsimp only [unrestrictedGame, Profile.update] at compared
  rw [← honest, ← deviating] at compared
  simpa only [UtilityHasExpectation, extendedExpectedUtility, extendedExpect_map,
    hasExpectation_map_iff, Function.comp_def] using compared

variable (admission : AdmissionRules ledger.setup.program)
  {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
  (covered : ledger.AdmitsClients admission menu timing)

variable {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ) (nonnegative : ∀ who, 0 ≤ deposit who)

local notation "payoff" =>
  ledger.settledPayoff (ledger.basePayoff parameter utility) sample deposit

include covered in
/-- A Nash equilibrium of clients in the menu comes from one of the program, up to twice the
error of the clients' values. This holds for any payoff of the final state. -/
private theorem source_of_clientProfile (settled : ledger.app.ProtocolState → Player → ℝ)
    {error : ℝ}
    (integrable : ∀ source who, PayoffIntegrable
      (ledger.unrestrictedGame.play (ledger.clients admission timing source)) (settled · who))
    (value : ∀ source who,
      |expect (ledger.unrestrictedGame.play (ledger.clients admission timing source))
          (settled · who) -
        expect ((ledger.disqualificationGame admission).play source)
          (ledger.disqualificationGamePayoff admission parameter utility · who)| ≤ error)
    {ε : ℝ} (source : Profile (ledger.disqualificationModel admission).behavioralSignature)
    (equilibrium : IsεNash (ledger.gameForm menu) (fun final => settled final.state) ε
      (ledger.clientProfile admission menu timing source)) :
    ledger.DisqualificationNash admission parameter utility (ε + 2 * error) source := by
  have run (strategies) : ((ledger.gameForm menu).play
      (ledger.clientProfile admission menu timing strategies)).map
        ExecutionProtocol.History.state =
      ledger.unrestrictedGame.play (ledger.clients admission timing strategies) :=
    ledger.run_restrict menu _ (covered strategies)
  have inMenu (strategies) (who : Player) :
      PayoffIntegrable ((ledger.gameForm menu).play
        (ledger.clientProfile admission menu timing strategies)) (settled ·.state who) := by
    have onLedger := integrable strategies who
    rw [← run] at onLedger
    exact (payoffIntegrable_map_iff _ _ _).mp onLedger
  have worth (strategies) (who : Player) :
      expect ((ledger.gameForm menu).play
        (ledger.clientProfile admission menu timing strategies)) (settled ·.state who) =
      expect (ledger.unrestrictedGame.play (ledger.clients admission timing strategies))
        (settled · who) := by
    rw [← run, expect_map]
    rfl
  exact GameForm.isεNash_of_compiled (form := ledger.disqualificationGame admission)
    (target := ledger.gameForm menu) (upper := ledger.disqualificationGamePayoff admission parameter
    utility) (targetUtility := fun final => settled final.state)
    (ledger.clientProfile admission menu timing)
    (ledger.clientProfile_update admission menu timing source)
    (fun who _ => ledger.disqualificationGamePayoff_integrable admission parameter
      utility _ who) inMenu
    (fun strategies who => (congrArg (|· - _|) (worth strategies who)).trans_le
      (value strategies who)) equilibrium

include authentic nonnegative in
/-- **Exact correspondence in a menu.** First-turn clients have the Nash error of their
profile. -/
theorem isεNash_firstTurnClientProfile_iff (turns : Nat)
    (covered : ledger.AdmitsClients admission menu (firstTurnTiming (turns := turns))) (ε : ℝ)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    IsεNash (ledger.gameForm menu) (fun final => payoff final.state) ε
        (ledger.clientProfile admission menu (firstTurnTiming (turns := turns)) source) ↔
      ledger.DisqualificationNash admission parameter utility ε source := by
  constructor
  · intro inMenu
    have reflected := ledger.source_of_clientProfile menu admission _ covered
      parameter utility payoff (error := 0)
      (ledger.firstTurn_integrable admission parameter utility sample deposit nonnegative turns)
      (fun strategies who => by
        rw [show expect (ledger.unrestrictedGame.play (ledger.clients admission _ strategies))
          (payoff · who) = _ from ledger.unrestrictedClients_value admission parameter utility
            sample authentic deposit turns strategies who, sub_self, abs_zero]) source inMenu
    rwa [mul_zero, add_zero] at reflected
  · intro inProgram
    exact ledger.isεNash_restrict menu payoff _ (covered source)
      ((ledger.isεNash_unrestrictedClients_iff admission parameter utility sample authentic
        deposit nonnegative turns ε source).mpr inProgram)

include authentic nonnegative covered in
/-- **Deferring clients in a menu.** Both directions hold up to `2 * δ * R`, for the deferral
error `δ` and settled payoffs in an interval of length `R`. -/
theorem isεNash_clientProfile_approximate (low : Player → ℝ) (width : ℝ)
    (within : ledger.SettlementRange parameter utility sample deposit low (fun _ => width))
    (ε : ℝ) (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    let clients := ledger.clientProfile admission menu timing source
    (ledger.DisqualificationNash admission parameter utility ε source →
      IsεNash (ledger.gameForm menu) (fun final => payoff final.state)
        (ε + 2 * timing.deferralError * width) clients) ∧
    (IsεNash (ledger.gameForm menu) (fun final => payoff final.state) ε clients →
      ledger.DisqualificationNash admission parameter utility (ε + 2 * timing.deferralError * width)
        source) := by
  refine ⟨fun inProgram => ledger.isεNash_restrict menu payoff _ (covered source)
    (ledger.isεNash_clients_of_source admission parameter utility sample authentic deposit
      nonnegative timing within ε source inProgram), fun inMenu => ?_⟩
  rw [mul_assoc]
  exact ledger.source_of_clientProfile menu admission timing covered parameter utility payoff
    (fun strategies who => ledger.settledPayoff_integrable parameter utility sample
      deposit within _ who)
    (ledger.clients_value_close admission parameter utility sample authentic deposit timing
      within) source inMenu

end Vegas.LedgerSetup
