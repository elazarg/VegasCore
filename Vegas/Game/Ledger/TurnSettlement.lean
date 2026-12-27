module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.TimingCoupling
public import Interaction.Equilibrium.RestrictedContinuation
public import Interaction.Policy.Recovery
public import Vegas.Source.Choice.DisclosureBehavioral
public import Vegas.Ledger.Audit.OwnerSettled
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Audit.CollectedCharges
public import Interaction.Audit.Collection

@[expose] public section

/-! # Settlement laws of turn-counted source clients

Authentic traffic from prescribed clients passes the protocol audit, including
source omissions and authentic openings whose public guards reject. Such source
disqualifications retain their declared game payoff. The first-turn source law therefore
preserves the joint source configuration and settlement law. Other turn timings
are within their product deferral error in total variation.
-/

noncomputable section

namespace Vegas

section

/-! ## Protocol audits of compiled source executions

The ledger samples authentic signed traffic and checks each packet against the
ledger contract's settled record. The resulting audit charges protocol
violations. Source omissions and authentic openings whose public guards reject
retain the game payoff declared for their record of disqualifications.
-/

open SourceProgram

open GameTheory.Math.Probability GameTheory.Protocol GameTheory.Enforcement
open Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- Authenticated audit evidence: the contract's settled record and one signed
packet. Neither the broadcaster nor the time of transmission is part of it. -/
abbrev SettledEvidence (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies := setup.informationDependencies) :=
  SettledRecord (compiledGraph setup deps) × Message Player (WitnessedPacket (compiledGraph setup
    deps))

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

end

section

section

/-! ## Settled packet soundness for one prescribed owner

Only the selected owner follows the turn-counted source policy. Every other
player may use arbitrary raw responses. Protected sole calls settle with the
content checked by the actual contract record, and their content persists
through later steps. No watcher sampling or collection assumption is
used. Silent deferrals may still cause public binding omissions.
-/

open SourceProgram
open GameTheory.Math.Probability GameTheory.Protocol Interaction Ledger EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}

/-- Owner-local verdict soundness at every supported completed builder round.
No assumption constrains another player's response policy. -/
theorem compiledTurnPolicy_owner_settled
    (serial : (compiledGraph setup deps).ActorSerial) {horizon : Nat}
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
        (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (players : Player → (ledgerApplication setup deps duration leaks).Policy) (who : Player)
    {turns : Nat} (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (follows : players who = compiledTurnPolicy setup deps duration leaks bound turns timing
        profile who)
    (count : Nat) (within : count ≤ horizon)
    (execution : (ledgerApplication setup deps duration leaks).Execution)
    (reached : execution ∈
        ((ledgerApplication setup deps duration leaks).roundsFrom
          (ledgerInitialDistribution setup deps)
        builder players count).support) :
    ∀ record ∈ (ledgerApplication setup deps duration leaks).executionTraffic execution,
      record.envelope.sender = who →
        ((settledRecord (ledgerTimeouts setup deps duration)) leaks execution).permits
        record.envelope = true := by
  exact turnPolicy_owner_settled serial timely players who timing
    (compileEventProfile setup.program profile) follows count within execution reached

end

section

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability GameTheory.Enforcement
open Interaction Ledger

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps)))

variable {setup} {leaks}
/-- Prescribed clients incur no protocol-audit charge under any turn timing.
Source disqualifications are game actions and retain their declared payoff. -/
theorem compiledTurnPolicy_charge_zero
    (serial : (compiledGraph setup deps).ActorSerial)
    {builder : (ledgerApplication setup deps duration leaks).Builder} {horizon turns : Nat}
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
        (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (count : Nat) (within : count ≤ horizon)
    (execution : (ledgerApplication setup deps duration leaks).Execution)
    (reached : execution ∈
        ((ledgerApplication setup deps duration leaks).roundsFrom
          (ledgerInitialDistribution setup deps)
        builder
        (compiledTurnPolicy setup deps duration leaks bound turns timing profile) count).support)
    (who : Player) : TerminalAudit.charge
    ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
    (compiledAudit setup deps duration leaks sample)
        ((ledgerApplication setup deps duration leaks).finished execution) who = 0 := by
  change TerminalAudit.charge _ _
    (some (⟨0, none, execution⟩ : (ledgerApplication setup deps duration leaks).Control)) who = 0
  unfold compiledAudit
  rw [(settledAudit_charge (ledgerTimeouts setup deps duration))]
  apply (ledgerApplication setup deps duration leaks).sampledTrafficAudit_sound
  · exact authentic _
  · intro record member owner
    exact compiledTurnPolicy_owner_settled serial timely
      (compiledTurnPolicy setup deps duration leaks bound turns timing profile) who
      timing profile rfl count within execution reached record member owner

end Generic

section Settlement

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (compiledGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}

/-- **The first-turn limit's exact settlement law.** If the builder
is timely, for every source profile whose
first-turn clients have its source outcome law, the first-turn profile's
executions after `horizon` rounds have the source joint law of typed outcome
and realized payoffs, for every authentic partial audit and every deposit. The supplied reader
replaces the ledger readout. -/
theorem firstTurn_settlement_distribution_readout
    (serial : (compiledGraph setup deps).ActorSerial)
    {builder : (ledgerApplication setup deps duration leaks).Builder}
    {horizon turns : Nat} {delay bound : (compiledGraph setup deps).EventId → Nat}
    (reader : (ledgerApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (profile : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon builder bound
      turns
      profile)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : Config Player L setup.program.terminalCtx → Player → ℝ) (deposit : Player → ℝ) :
    ((ledgerApplication setup deps duration leaks).roundsFrom
      (ledgerInitialDistribution setup deps)
        builder (compiledTurnPolicy setup deps duration leaks bound turns
          firstTurnTiming profile) horizon).bind (fun execution =>
        (TerminalAudit.settlement (readoutBaseUtility reader utility)
          ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
          (compiledAudit setup deps duration leaks sample) deposit
            ((ledgerApplication setup deps duration leaks).finished execution)).map
          fun payoffs => (reader
            ((ledgerApplication setup deps duration leaks).finished execution), payoffs)) =
      (setup.run profile).map (fun state => (some state, utility state)) := by
  let app := ledgerApplication setup deps duration leaks
  have clean : ∀ execution ∈ (app.roundsFrom (ledgerInitialDistribution setup deps) builder
      (compiledTurnPolicy setup deps duration leaks bound turns firstTurnTiming
        profile) horizon).support,
      (TerminalAudit.settlement (readoutBaseUtility reader utility)
          ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
          (compiledAudit setup deps duration leaks sample) deposit
            (app.finished execution)).map (fun payoffs =>
          (reader (app.finished execution), payoffs)) =
        PMF.pure (reader (app.finished execution),
          readoutBaseUtility reader utility (app.finished execution)) := by
    intro execution reached
    rw [TerminalAudit.settlement_clean (readoutBaseUtility reader utility) _ _
      deposit (app.finished execution)
      (compiledTurnPolicy_charge_zero serial timely firstTurnTiming
        profile
        sample authentic horizon le_rfl execution reached), PMF.pure_map]
  unfold FirstTurnReadoutAgreement at terminal
  have joint := (PMF.map_comp _ _ _).symm.trans ((congrArg (PMF.map
    (fun state : Option (Config Player L setup.program.terminalCtx) =>
      (state, fun who => state.elim 0 (fun final => utility final who)))) terminal).trans
    (PMF.map_comp _ _ _))
  exact (bind_congr_on_support _ clean).trans ((PMF.bind_pure_comp _ _).trans joint)

/-! ## The settlement law of the turn-counted policy -/

/-- **The turn-counted policy's settlement law on executions.** If the
builder is timely with `delay + bound < duration`, for every turn timing and
every source profile whose first-turn clients have its source outcome law, the
turn-counted profile's executions after `horizon`
rounds have the source joint law of typed outcome and realized payoffs within
the product deferral error in total variation, for every authentic partial audit
and every deposit. The supplied reader replaces the ledger readout. -/
theorem compiledTurnPolicy_execution_settlement_distributionError_readout
    (serial : (compiledGraph setup deps).ActorSerial)
    {builder : (ledgerApplication setup deps duration leaks).Builder} {horizon turns : Nat}
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (reader : (ledgerApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon builder bound
      turns
      profile)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : Config Player L setup.program.terminalCtx → Player → ℝ) (deposit : Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (((ledgerApplication setup deps duration leaks).roundsFrom
        (ledgerInitialDistribution setup deps)
        builder (compiledTurnPolicy setup deps duration leaks bound turns timing profile)
          horizon).bind
          (fun execution =>
            (TerminalAudit.settlement (readoutBaseUtility reader utility)
              ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
              (compiledAudit setup deps duration leaks sample) deposit
                ((ledgerApplication setup deps duration leaks).finished execution)).map
              fun payoffs => (reader
                ((ledgerApplication setup deps duration leaks).finished execution), payoffs)))
      ((setup.run profile).map (fun state => (some state, utility state))) := by
  rw [← firstTurn_settlement_distribution_readout serial reader timely profile
    terminal sample
    authentic utility deposit]
  exact turnPolicy_roundsFrom_bind_within (ledgerInitialDistribution setup deps) builder
    horizon
    bound timing (compileEventProfile setup.program profile) _

variable [Finite Player]

/-- **Honest execution of the client policies, for every source profile.**
If the builder is timely, for every turn
timing and every source profile whose clients' first-turn limit has its source
outcome law, the client policies of the profile's turn-counted clients, restricted to a response
menu that admits them, have the profile's source joint law of typed outcome and
realized payoffs within the product deferral error in total variation, for every
authentic partial audit and every deposit. The supplied reader replaces the ledger readout. -/
theorem compiledClients_clientPolicy_settlement_distributionError_readout
    {deps : setup.dataflowGraph.Dependencies} {duration : (compiledGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}
    {builder : (ledgerApplication setup deps duration leaks).Builder} {horizon turns : Nat}
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (serial : (compiledGraph setup deps).ActorSerial)
    (reader : (ledgerApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (original : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon builder bound
      turns
      (normalizeDisclosureProfile setup.program original))
    (menu : (ledgerApplication setup deps duration leaks).ResponseMenu)
    (covered : ∀ who, menu.Admissible (ledgerInitialDistribution setup deps) horizon builder who
      (compiledClient setup deps duration leaks bound turns timing
        (normalizeDisclosureProfile setup.program original) who))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    let settle := TerminalAudit.settlement
      (readoutBaseUtility reader
        (fun final => utility (final.state, final.disqualifications)))
      ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
      (compiledAudit setup deps duration leaks sample) deposit
    PMF.WithinTV timing.deferralError
      (((menu.information (ledgerInitialDistribution setup deps) horizon builder).runBehavioral
        (fun who => menu.restrictPolicy (ledgerInitialDistribution setup deps) horizon builder
          who
          (compiledClient setup deps duration leaks bound turns timing
            (normalizeDisclosureProfile setup.program original) who))
        (2 * horizon + 1)).bind (fun final =>
          (settle final.state).map fun payoffs =>
            ((reader final.state).map
              (fun terminal => (terminal.state, terminal.disqualifications)), payoffs)))
      ((setup.run original).map
        (fun final =>
          (some (final.state, final.disqualifications),
            utility (final.state, final.disqualifications)))) := by
  intro settle
  let app := ledgerApplication setup deps duration leaks
  let clients := normalizeDisclosureProfile setup.program original
  have states := menu.run_restrict_eq_roundsFrom (ledgerInitialDistribution setup deps) horizon
    builder (compiledClient setup deps duration leaks bound turns timing clients) covered
  have onLedger : ((menu.information (ledgerInitialDistribution setup deps) horizon
    builder).runBehavioral
      (fun who => menu.restrictPolicy (ledgerInitialDistribution setup deps) horizon builder who
        (compiledClient setup deps duration leaks bound turns timing clients who))
      (2 * horizon + 1)).bind (fun final =>
        (settle final.state).map fun payoffs =>
          (reader final.state, payoffs)) =
      (app.roundsFrom (ledgerInitialDistribution setup deps) builder
        (compiledClient setup deps duration leaks bound turns timing clients) horizon).bind
          (fun execution => (settle (app.finished execution)).map
            fun payoffs => (reader
              (app.finished execution), payoffs)) := by
    have joint := congrArg (fun law : PMF app.ProtocolState =>
      law.bind fun final =>
        (settle final).map fun payoffs =>
          (reader final, payoffs)) states
    simpa only [PMF.bind_map, Function.comp_def] using joint
  have compared :=
    (compiledTurnPolicy_execution_settlement_distributionError_readout serial reader timely
      timing
      clients terminal sample authentic
      (fun final => utility (final.state, final.disqualifications)) deposit).map
        (fun outcome => (outcome.1.map (fun final => (final.state, final.disqualifications)),
          outcome.2))
  rw [← compiledClient_roundsFrom] at compared
  have observedLedger := congrArg
    (PMF.map (fun outcome =>
      (outcome.1.map (fun final => (final.state, final.disqualifications)), outcome.2))) onLedger
  have normalizedLaw := congrArg
    (PMF.map (fun outcome => (some outcome, utility outcome)))
    (setup.run_normalizeDisclosures_eq original)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
    at compared observedLedger normalizedLaw
  rw [← observedLedger, normalizedLaw] at compared
  exact compared

/-- The ledger-reader instance of
`compiledClients_clientPolicy_settlement_distributionError_readout`. -/
theorem compiledClients_clientPolicy_settlement_distributionError
    {deps : setup.dataflowGraph.Dependencies} {duration : (compiledGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (compiledGraph setup deps))}
    {builder : (ledgerApplication setup deps duration leaks).Builder} {horizon turns : Nat}
    {delay bound : (compiledGraph setup deps).EventId → Nat}
    (serial : (compiledGraph setup deps).ActorSerial)
    (timely : TimelyBuilder (ledgerTimeouts setup deps duration) leaks
      (ledgerInitialDistribution setup deps) horizon builder delay bound)
    (timing : TurnTiming (compiledGraph setup deps) turns)
      (original : BehavioralProfile setup.program)
    (terminal : FirstTurnSourceAgreement setup deps duration leaks horizon builder bound turns
      (normalizeDisclosureProfile setup.program original))
    (menu : (ledgerApplication setup deps duration leaks).ResponseMenu)
    (covered : ∀ who, menu.Admissible (ledgerInitialDistribution setup deps) horizon builder who
      (compiledClient setup deps duration leaks bound turns timing
        (normalizeDisclosureProfile setup.program original) who))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    let settle := TerminalAudit.settlement
      (ledgerBaseUtility setup deps duration leaks
        (fun final => utility (final.state, final.disqualifications)))
      ((auditObservation (ledgerTimeouts setup deps duration)) leaks)
      (compiledAudit setup deps duration leaks sample) deposit
    PMF.WithinTV timing.deferralError
      (((menu.information (ledgerInitialDistribution setup deps) horizon builder).runBehavioral
        (fun who => menu.restrictPolicy (ledgerInitialDistribution setup deps) horizon builder
          who
          (compiledClient setup deps duration leaks bound turns timing
            (normalizeDisclosureProfile setup.program original) who))
        (2 * horizon + 1)).bind (fun final =>
          (settle final.state).map fun payoffs =>
            ((ledgerReadout setup deps duration leaks final.state).map
              (fun terminal => (terminal.state, terminal.disqualifications)), payoffs)))
      ((setup.run original).map
        (fun final =>
          (some (final.state, final.disqualifications),
            utility (final.state, final.disqualifications)))) :=
  compiledClients_clientPolicy_settlement_distributionError_readout serial
    (ledgerReadout setup
    deps
    duration leaks) timely timing
    original terminal menu covered sample authentic utility deposit

end Settlement

end

end

end Vegas
