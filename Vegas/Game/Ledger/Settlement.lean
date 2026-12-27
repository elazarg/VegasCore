module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Equilibrium.RestrictedContinuation
public import Vegas.Ledger.Audit.OwnerSettled
public import Vegas.Ledger.Client.TimingCoupling
public import Vegas.Game.Ledger.Setup
public import Vegas.Game.Ledger.FirstTurnCompletion
public import Vegas.Ledger.Audit.CollectedCharges
public import Interaction.Audit.Collection
public import GameTheoryExtensions.Math.Probability.TotalVariation

@[expose] public section

/-! # Payoffs and settlement on the ledger of a program

A run ends with a typed result: the final cells and the record of disqualifications. The
payoff of a result does not depend on the ledger. The audit then samples signed packets,
checks each against the settled record of the contract, and charges a deposit for a packet
that breaks the rules.

Clients never break the rules. So the clients that act at their first turn keep the joint law
of result and settled payoffs of the program, and clients that defer keep it up to their
deferral error.
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Authenticated audit evidence: the contract's settled record and one signed
packet. Neither the broadcaster nor the time of transmission is part of it. -/
abbrev SettledEvidence (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies := setup.informationDependencies) :=
  SettledRecord (compiledGraph setup deps) ×
    Message Player (WitnessedPacket (compiledGraph setup deps))

/-- A terminal audit of signed packets against the settled record. The sample is
authenticated separately; its verdict denotes an actually collected charge
under the declared inclusion and escrow timeliness contract. -/
def compiledAudit
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (compiledGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps))) :=
  (settledAudit (ledgerTimeouts setup deps duration)) leaks fun record =>
    (ledgerApplication setup deps duration leaks).sampledTrafficAudit
      (fun traffic => (record, traffic.envelope))
      (fun evidence => evidence.2.sender) (fun evidence => evidence.1.permits evidence.2) sample

namespace LedgerSetup

variable (ledger : LedgerSetup Player L)

/-! ## Payoffs -/

/-- The typed result of a finished run: the final cells and the disqualifications. -/
abbrev result (state : ledger.app.ProtocolState) :
    Option (State L ledger.setup.program.terminalCtx × Disqualifications Player) :=
  (ledgerReadout ledger.setup ledger.setup.informationDependencies ledger.duration ledger.leaks
    state).map fun final => (final.state, final.disqualifications)

/-- The payoff of the typed result, and zero for an unfinished run. -/
abbrev resultPayoff
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player →
      Player → ℝ) : ledger.app.ProtocolState → Player → ℝ :=
  ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration ledger.leaks
    fun final => utility (final.state, final.disqualifications)

/-- The realized payoffs after the audit has collected its charges. -/
abbrev settlement (base : ledger.app.ProtocolState → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (deposit : Player → ℝ) : ledger.app.ProtocolState → PMF (Player → ℝ) :=
  TerminalAudit.settlement base
    (auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration) ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration ledger.leaks
      sample) deposit

/-- The expected payoffs after the audit. -/
abbrev settledPayoff (base : ledger.app.ProtocolState → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (deposit : Player → ℝ) : ledger.app.ProtocolState → Player → ℝ :=
  TerminalAudit.utility base
    (auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
      ledger.duration) ledger.leaks)
    (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration ledger.leaks
      sample) deposit

section Utility

variable {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)

/-- The payoff on the ledger for a utility of initial parameter and public outcome. -/
abbrev basePayoff : ledger.app.ProtocolState → Player → ℝ :=
  ledgerBaseUtility ledger.setup ledger.setup.informationDependencies ledger.duration ledger.leaks
    fun final => utility (ledger.setup.parameterOutcome parameter final)

/-- The payoff in the game of the program, for the same utility. -/
abbrev programPayoff (state : ledger.setup.ProtocolState) (who : Player) : ℝ :=
  (ledger.setup.protocolReadout state).elim 0
    fun final => utility (ledger.setup.parameterOutcome parameter final) who

/-- If a law on the ledger and one in the program have the same initial parameter and public
outcome, they give each player the same payoff. -/
theorem basePayoff_of_outcome_eq {History : Type*} (onLedger : PMF ledger.app.ProtocolState)
    (inProgram : PMF History) (state : History → ledger.setup.ProtocolState)
    (same : onLedger.map (fun final =>
        (sourceReadout ledger.setup ⟨ledger.duration⟩ ledger.leaks final).map
          (ledger.setup.parameterOutcome parameter)) =
      inProgram.map (fun final => (ledger.setup.protocolReadout (state final)).map
        (ledger.setup.parameterOutcome parameter))) (who : Player) :
    (PayoffIntegrable onLedger (ledger.basePayoff parameter utility · who) ↔
      PayoffIntegrable inProgram fun final =>
        ledger.programPayoff parameter utility (state final) who) ∧
    expect onLedger (ledger.basePayoff parameter utility · who) =
      expect inProgram fun final => ledger.programPayoff parameter utility (state final) who := by
  let value := fun outcome : Option (Parameter × PublicOutcome ledger.setup.program) =>
    outcome.elim 0 (utility · who)
  have onRead : (ledger.basePayoff parameter utility · who) = value ∘ fun final =>
      (sourceReadout ledger.setup ⟨ledger.duration⟩ ledger.leaks final).map
        (ledger.setup.parameterOutcome parameter) := by
    funext final
    simp only [value, Function.comp_apply, Option.elim_map]
    rfl
  have inRead : (fun final => ledger.programPayoff parameter utility (state final) who) =
      value ∘ fun final => (ledger.setup.protocolReadout (state final)).map
        (ledger.setup.parameterOutcome parameter) := by
    funext final
    simp only [value, Function.comp_apply, Option.elim_map]
    rfl
  rw [onRead, inRead, ← payoffIntegrable_map_iff, ← payoffIntegrable_map_iff, ← expect_map,
    ← expect_map, same]
  exact ⟨Iff.rfl, rfl⟩

end Utility

/-! ## Settled payoffs lie in an interval -/

/-- Supported realized settlement payoffs at initialized raw protocol histories
lie in the declared player-specific intervals. -/
def SettlementRange {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
    (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
    (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
    (deposit low width : Player → ℝ) : Prop :=
  ∀ control, (ledger.app.protocol (initialDistribution ledger.setup) ledger.horizon
      ledger.builder).Trace (some control) →
    ∀ payoffs ∈ (ledger.settlement (ledger.basePayoff parameter utility) sample deposit
      (some control)).support, ∀ who, low who ≤ payoffs who ∧ payoffs who ≤ low who + width who

/-- At the end of every run the expected payoffs lie in the same intervals. -/
theorem SettlementRange.bounded [Finite Player] {Parameter : Type}
    {parameter : State L ledger.setup.context → Parameter}
    {utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ}
    {sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup))}
    {deposit low width : Player → ℝ}
    (within : ledger.SettlementRange parameter utility sample deposit low width)
    (players : Profile ledger.unrestrictedGame.sig) (state : ledger.app.ProtocolState)
    (reached : state ∈ (ledger.unrestrictedGame.play players).support) (who : Player) :
    low who ≤ ledger.settledPayoff (ledger.basePayoff parameter utility) sample deposit state who ∧
      ledger.settledPayoff (ledger.basePayoff parameter utility) sample deposit state who ≤
        low who + width who := by
  obtain ⟨execution, ran, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨trace⟩ := ledger.app.raw_trace_roundsFrom _ _ _ players _ le_rfl execution ran
  rw [Nat.sub_self] at trace
  let law := ledger.settlement (ledger.basePayoff parameter utility) sample deposit
    (ledger.app.finished execution)
  have integrable : PayoffIntegrable law (· who) :=
    (payoffIntegrable_map_iff _ _ _).mpr (payoffIntegrable_of_finite _ _)
  have bounds := within _ trace
  rw [show ledger.settledPayoff (ledger.basePayoff parameter utility) sample deposit
    (ledger.app.finished execution) who = expect law (· who) from
      (TerminalAudit.settlement_expect ..).symm]
  refine ⟨?_, expect_le_const law _ integrable _ fun payoffs supported =>
    (bounds payoffs supported who).2⟩
  rw [← expect_constant law (low who)]
  exact expect_mono (fun payoffs supported => (bounds payoffs supported who).1)
    (payoffIntegrable_constant _ _) integrable

/-! ## Runs of the clients -/

variable (admission : CommitmentInterface ledger.setup.program)

/-- Clients that defer reach every state with nearly the same probability as clients that act
at their first turn. -/
theorem clients_withinTV {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    PMF.WithinTV timing.deferralError
      (ledger.unrestrictedGame.play (ledger.clients admission timing source))
      (ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns source)) := by
  dsimp only [unrestrictedGame, unrestrictedClients, clients]
  rw [compiledClient_roundsFrom, compiledClient_roundsFrom]
  have close := turnPolicy_roundsFrom_bind_within (leaks := ledger.leaks)
    (initialDistribution ledger.setup) ledger.builder ledger.horizon ledger.bound timing
    (compileEventProfile ledger.setup.program (normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source))) (PMF.pure ∘ ledger.app.finished)
  simp only [PMF.bind_pure_comp] at close
  exact close

/-- The same when one player deviates. -/
theorem clients_update_withinTV {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) (who : Player)
    (alternative : ledger.app.Policy) :
    PMF.WithinTV timing.deferralError
      (ledger.unrestrictedGame.play
        (Profile.update (ledger.clients admission timing source) who alternative))
      (ledger.unrestrictedGame.play
        (Profile.update (ledger.unrestrictedClients admission turns source) who alternative)) := by
  dsimp only [unrestrictedGame, unrestrictedClients, clients, Profile.update]
  rw [compiledClient_deviation_roundsFrom, compiledClient_deviation_roundsFrom]
  have close := turnPolicy_update_roundsFrom_bind_within (leaks := ledger.leaks)
    (initialDistribution ledger.setup) ledger.builder ledger.horizon ledger.bound timing
    (compileEventProfile ledger.setup.program (normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source))) who alternative
    (PMF.pure ∘ ledger.app.finished)
  simp only [PMF.bind_pure_comp] at close
  exact close

variable (sample : List (SettledEvidence ledger.setup) → PMF (List (SettledEvidence ledger.setup)))
  (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
  (deposit : Player → ℝ)

include authentic in
/-- An authentic audit never charges a client. Disqualifications are part of the game and
keep their declared payoff. -/
theorem clients_charge_eq_zero {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (state : ledger.app.ProtocolState)
    (reached : state ∈
      (ledger.unrestrictedGame.play (ledger.clients admission timing source)).support)
    (who : Player) :
    TerminalAudit.charge
      (auditObservation (ledgerTimeouts ledger.setup ledger.setup.informationDependencies
        ledger.duration) ledger.leaks)
      (compiledAudit ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks sample) state who = 0 := by
  obtain ⟨execution, ran, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  dsimp only [clients] at ran
  rw [compiledClient_roundsFrom] at ran
  change TerminalAudit.charge _ _ (some (⟨0, none, execution⟩ : ledger.app.Control)) who = 0
  have serial : ledger.setup.informationGraph.ActorSerial := fun event =>
    (ledger.setup.dataflowGraph.sequentialize_solitary event).ownerSolitary
  unfold compiledAudit
  rw [settledAudit_charge]
  apply ledger.app.sampledTrafficAudit_sound
  · exact authentic _
  · exact turnPolicy_owner_settled serial ledger.timely _ who timing _ rfl _ le_rfl execution ran

include authentic in
/-- **Settlement of the clients.** For every source profile, authentic audit and deposit, the
joint law of typed result and realized payoffs is the program's, up to the deferral error. -/
theorem clients_settlement_withinTV {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player →
      Player → ℝ) :
    PMF.WithinTV timing.deferralError
      ((ledger.unrestrictedGame.play (ledger.clients admission timing source)).bind fun state =>
        (ledger.settlement (ledger.resultPayoff utility) sample deposit state).map
          fun payoffs => (ledger.result state, payoffs))
      ((ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map fun final =>
        (some (final.state, final.disqualifications),
          utility (final.state, final.disqualifications))) := by
  have settled (state) (reached : state ∈
      (ledger.unrestrictedGame.play (ledger.clients admission timing source)).support) :
      (ledger.settlement (ledger.resultPayoff utility) sample deposit state).map
          (fun payoffs => (ledger.result state, payoffs)) =
        PMF.pure (ledger.result state, ledger.resultPayoff utility state) := by
    rw [settlement, TerminalAudit.settlement_clean _ _ _ _ _ (ledger.clients_charge_eq_zero
      admission sample authentic timing source state reached), PMF.pure_map]
  let observe := fun outcome : Option (State L ledger.setup.program.terminalCtx ×
      Disqualifications Player) => (outcome, fun who => outcome.elim 0 (utility · who))
  have read (state) : (ledger.result state, ledger.resultPayoff utility state) =
      observe (ledger.result state) :=
    Prod.ext rfl <| funext fun who => by
      simp only [observe, Option.elim_map]
      rfl
  have first := compiledClient_source_observation_distribution_eq (turns := turns)
    ⟨ledger.duration⟩ ledger.leaks ledger.builder ledger.delay ledger.bound
    (ledger.setup.decodeBehavioralProfile admission source) ledger.timely ledger.meets id
  rw [bind_congr_on_support _ settled]
  simp only [read]
  change PMF.WithinTV _ (PMF.bind _ (PMF.pure ∘ fun state => observe (ledger.result state))) _
  rw [PMF.bind_pure_comp]
  have observed : (ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns
      source)).map (fun state => observe (ledger.result state)) =
      (ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map fun final =>
        observe (some (final.state, final.disqualifications)) := by
    have mapped := congrArg (PMF.map observe) first
    simp only [PMF.map_comp] at mapped
    dsimp only [unrestrictedGame]
    rw [PMF.map_comp]
    exact mapped
  exact Eq.subst (motive := PMF.WithinTV timing.deferralError _) observed
    ((ledger.clients_withinTV admission timing source).map
      fun state => observe (ledger.result state))

include authentic in
/-- **Settlement in a response menu.** The same law for the clients as strategies of a menu
that admits them. -/
theorem clientProfile_settlement_withinTV [Finite Player] {turns : Nat}
    (timing : TurnTiming ledger.setup.informationGraph turns)
    (menu : ledger.app.ResponseMenu) (covered : ledger.AdmitsClients admission menu timing)
    (source : Profile (ledger.sourceModel admission).behavioralSignature)
    (utility : State L ledger.setup.program.terminalCtx × Disqualifications Player →
      Player → ℝ) :
    PMF.WithinTV timing.deferralError
      ((ledger.run menu (ledger.clientProfile admission menu timing source)).bind fun final =>
        (ledger.settlement (ledger.resultPayoff utility) sample deposit final.state).map
          fun payoffs => (ledger.result final.state, payoffs))
      ((ledger.setup.run (ledger.setup.decodeBehavioralProfile admission source)).map fun final =>
        (some (final.state, final.disqualifications),
          utility (final.state, final.disqualifications))) := by
  have states := ledger.run_restrict menu _ (covered source)
  have close := ledger.clients_settlement_withinTV admission sample authentic deposit timing
    source utility
  rwa [← states, PMF.bind_map] at close

end LedgerSetup

end Vegas
