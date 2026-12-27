module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.TimingCoupling
public import Interaction.ReactiveRestrictedContinuation
public import Interaction.ReactiveRecovery
public import Vegas.Source.DisclosureBehavioral
public import Vegas.Ledger.Audit.OwnerSettled
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Audit.CollectedCharges
public import Interaction.ReactiveAuditCollection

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

The service samples authentic signed traffic and checks each packet against the
native contract's settled record. The resulting audit charges protocol
violations. Source omissions and authentic openings whose public guards reject
retain the game payoff declared for their record of disqualifications.
-/

open SourceProgram

open GameTheory.Math.Probability GameTheory.Protocol GameTheory.Enforcement
open Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

/-- Authenticated audit evidence: the contract's settled record and one signed
packet. Neither the broadcaster nor the time of transmission is part of it. -/
abbrev SettledEvidence (setup : Setup (Player := Player) (L := L))
    (deps : setup.dataflowGraph.Dependencies := setup.informationDependencies) :=
  SettledRecord (serviceGraph setup deps) × Message Player (WitnessedPacket (serviceGraph setup
    deps))

/-- A terminal audit of signed packets against the settled record. The sample is
authenticated separately; its verdict denotes an actually collected charge
under the declared inclusion and escrow service contract. -/
def serviceSourceAudit
    (setup : Setup (Player := Player) (L := L)) (deps : setup.dataflowGraph.Dependencies)
    (duration : (serviceGraph setup deps).EventId → Nat)
    (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps))) :=
  (serviceAudit (serviceTimeouts setup deps duration)) leaks fun record =>
    (serviceApplication setup deps duration leaks).sampledTrafficAudit
      (fun traffic => (record, traffic.envelope))
      (fun evidence => evidence.2.sender) (fun evidence => evidence.1.permits evidence.2) sample

end

section

section

/-! ## Settled packet soundness for one prescribed owner

Only the selected owner follows the turn-counted source policy. Every other
player may use arbitrary raw responses. Protected sole calls settle with the
content checked by the actual contract record, and their content persists
through later service steps. No watcher sampling or collection assumption is
used. Silent deferrals may still cause public binding omissions.
-/

open SourceProgram
open GameTheory.Math.Probability GameTheory.Protocol Interaction EventGraphRuntime EventGraph

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- Owner-local verdict soundness at every supported completed scheduler round.
No assumption constrains another player's response policy. -/
theorem sourceServiceTurnPolicy_owner_settled
    (serial : (serviceGraph setup deps).ActorSerial) {horizon : Nat}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
        (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (players : Player → (serviceApplication setup deps duration leaks).Policy) (who : Player)
    {turns : Nat} (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (follows : players who = serviceTurnPolicy setup deps duration leaks bound turns timing
        profile who)
    (count : Nat) (within : count ≤ horizon)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (reached : execution ∈
        ((serviceApplication setup deps duration leaks).roundsFrom
          (serviceInitialDistribution setup deps)
        scheduler players count).support) :
    ∀ record ∈ (serviceApplication setup deps duration leaks).executionTraffic execution,
      record.envelope.sender = who →
        ((settledRecord (serviceTimeouts setup deps duration)) leaks execution).permits
        record.envelope = true := by
  exact turnPolicy_owner_settled serial contract players who timing
    (compileEventProfile setup.program profile) follows count within execution reached

end

section

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Math.Probability GameTheory.Enforcement
open Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

section Generic

variable (setup : Setup (Player := Player) (L := L)) {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps)))

variable {setup} {leaks}
/-- Prescribed clients incur no protocol-audit charge under any turn timing.
Source disqualifications are game actions and retain their declared payoff. -/
theorem sourceServiceTurnPolicy_charge_zero
    (serial : (serviceGraph setup deps).ActorSerial)
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler} {horizon turns : Nat}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
        (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (count : Nat) (within : count ≤ horizon)
    (execution : (serviceApplication setup deps duration leaks).Execution)
    (reached : execution ∈
        ((serviceApplication setup deps duration leaks).roundsFrom
          (serviceInitialDistribution setup deps)
        scheduler
        (serviceTurnPolicy setup deps duration leaks bound turns timing profile) count).support)
    (who : Player) : TerminalAudit.charge
    ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
    (serviceSourceAudit setup deps duration leaks sample)
        ((serviceApplication setup deps duration leaks).finished execution) who = 0 := by
  change TerminalAudit.charge _ _
    (some (⟨0, none, execution⟩ : (serviceApplication setup deps duration leaks).Control)) who = 0
  unfold serviceSourceAudit
  rw [(serviceAudit_charge (serviceTimeouts setup deps duration))]
  apply (serviceApplication setup deps duration leaks).sampledTrafficAudit_sound
  · exact authentic _
  · intro record member owner
    exact sourceServiceTurnPolicy_owner_settled serial contract
      (serviceTurnPolicy setup deps duration leaks bound turns timing profile) who
      timing profile rfl count within execution reached record member owner

end Generic

section Settlement

variable {setup : Setup (Player := Player) (L := L)} {deps : setup.dataflowGraph.Dependencies}
  {duration : (serviceGraph setup deps).EventId → Nat}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}

/-- **The first-turn limit's exact settlement law.** Under the asynchronous
contract, for every source profile whose
first-turn clients have its source outcome law, the first-turn profile's
executions after `horizon` rounds have the source joint law of typed outcome
and realized payoffs, for every authentic partial audit and every deposit. The supplied reader
replaces the service readout. -/
theorem sourceServiceFirstTurn_settlement_distribution_readout
    (serial : (serviceGraph setup deps).ActorSerial)
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler}
    {horizon turns : Nat} {delay bound : (serviceGraph setup deps).EventId → Nat}
    (reader : (serviceApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (profile : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon scheduler bound
      turns
      profile)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : Config Player L setup.program.terminalCtx → Player → ℝ) (deposit : Player → ℝ) :
    ((serviceApplication setup deps duration leaks).roundsFrom
      (serviceInitialDistribution setup deps)
        scheduler (serviceTurnPolicy setup deps duration leaks bound turns
          firstTurnTiming profile) horizon).bind (fun execution =>
        (TerminalAudit.settlement (readoutBaseUtility reader utility)
          ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
          (serviceSourceAudit setup deps duration leaks sample) deposit
            ((serviceApplication setup deps duration leaks).finished execution)).map
          fun payoffs => (reader
            ((serviceApplication setup deps duration leaks).finished execution), payoffs)) =
      (setup.run profile).map (fun state => (some state, utility state)) := by
  let app := serviceApplication setup deps duration leaks
  have clean : ∀ execution ∈ (app.roundsFrom (serviceInitialDistribution setup deps) scheduler
      (serviceTurnPolicy setup deps duration leaks bound turns firstTurnTiming
        profile) horizon).support,
      (TerminalAudit.settlement (readoutBaseUtility reader utility)
          ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
          (serviceSourceAudit setup deps duration leaks sample) deposit
            (app.finished execution)).map (fun payoffs =>
          (reader (app.finished execution), payoffs)) =
        PMF.pure (reader (app.finished execution),
          readoutBaseUtility reader utility (app.finished execution)) := by
    intro execution reached
    rw [TerminalAudit.settlement_clean (readoutBaseUtility reader utility) _ _
      deposit (app.finished execution)
      (sourceServiceTurnPolicy_charge_zero serial contract firstTurnTiming
        profile
        sample authentic horizon le_rfl execution reached), PMF.pure_map]
  unfold FirstTurnReadoutAgreement at terminal
  have joint := (PMF.map_comp _ _ _).symm.trans ((congrArg (PMF.map
    (fun state : Option (Config Player L setup.program.terminalCtx) =>
      (state, fun who => state.elim 0 (fun final => utility final who)))) terminal).trans
    (PMF.map_comp _ _ _))
  exact (bind_congr_on_support _ clean).trans ((PMF.bind_pure_comp _ _).trans joint)

/-! ## The settlement law of the turn-counted policy -/

/-- **The turn-counted policy's settlement law on executions.** Under the
asynchronous contract with `delay + bound < duration`, for every turn timing and
every source profile whose first-turn clients have its source outcome law, the
turn-counted profile's executions after `horizon`
rounds have the source joint law of typed outcome and realized payoffs within
the product deferral error in total variation, for every authentic partial audit
and every deposit. The supplied reader replaces the service readout. -/
theorem sourceServiceTurnPolicy_execution_settlement_distributionError_readout
    (serial : (serviceGraph setup deps).ActorSerial)
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler} {horizon turns : Nat}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (reader : (serviceApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (profile : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon scheduler bound
      turns
      profile)
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : Config Player L setup.program.terminalCtx → Player → ℝ) (deposit : Player → ℝ) :
    PMF.WithinTV timing.deferralError
      (((serviceApplication setup deps duration leaks).roundsFrom
        (serviceInitialDistribution setup deps)
        scheduler (serviceTurnPolicy setup deps duration leaks bound turns timing profile)
          horizon).bind
          (fun execution =>
            (TerminalAudit.settlement (readoutBaseUtility reader utility)
              ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
              (serviceSourceAudit setup deps duration leaks sample) deposit
                ((serviceApplication setup deps duration leaks).finished execution)).map
              fun payoffs => (reader
                ((serviceApplication setup deps duration leaks).finished execution), payoffs)))
      ((setup.run profile).map (fun state => (some state, utility state))) := by
  rw [← sourceServiceFirstTurn_settlement_distribution_readout serial reader contract profile
    terminal sample
    authentic utility deposit]
  exact turnPolicy_roundsFrom_bind_within (serviceInitialDistribution setup deps) scheduler
    horizon
    bound timing (compileEventProfile setup.program profile) _

variable [Finite Player]

/-- **Honest execution of the client policies, for every source profile.**
Under the asynchronous contract, for every turn
timing and every source profile whose clients' first-turn limit has its source
outcome law, the client policies of the profile's turn-counted clients, restricted to a response
menu that admits them, have the profile's source joint law of typed outcome and
realized payoffs within the product deferral error in total variation, for every
authentic partial audit and every deposit. The supplied reader replaces the service readout. -/
theorem sourceServiceClients_clientPolicy_settlement_distributionError_readout
    {deps : setup.dataflowGraph.Dependencies} {duration : (serviceGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler} {horizon turns : Nat}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (serial : (serviceGraph setup deps).ActorSerial)
    (reader : (serviceApplication setup deps duration leaks).ProtocolState →
      Option (Config Player L setup.program.terminalCtx))
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (original : BehavioralProfile setup.program)
    (terminal : FirstTurnReadoutAgreement setup deps duration leaks reader horizon scheduler bound
      turns
      (normalizeDisclosureProfile setup.program original))
    (menu : (serviceApplication setup deps duration leaks).ResponseMenu)
    (covered : ∀ who, menu.Admissible (serviceInitialDistribution setup deps) horizon scheduler who
      (serviceClientPolicy setup deps duration leaks bound turns timing
        (normalizeDisclosureProfile setup.program original) who))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    let settle := TerminalAudit.settlement
      (readoutBaseUtility reader
        (fun final => utility (final.state, final.disqualifications)))
      ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
      (serviceSourceAudit setup deps duration leaks sample) deposit
    PMF.WithinTV timing.deferralError
      (((menu.information (serviceInitialDistribution setup deps) horizon scheduler).runBehavioral
        (fun who => menu.restrictPolicy (serviceInitialDistribution setup deps) horizon scheduler
          who
          (serviceClientPolicy setup deps duration leaks bound turns timing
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
  let app := serviceApplication setup deps duration leaks
  let clients := normalizeDisclosureProfile setup.program original
  have states := menu.run_restrict_eq_roundsFrom (serviceInitialDistribution setup deps) horizon
    scheduler (serviceClientPolicy setup deps duration leaks bound turns timing clients) covered
  have native : ((menu.information (serviceInitialDistribution setup deps) horizon
    scheduler).runBehavioral
      (fun who => menu.restrictPolicy (serviceInitialDistribution setup deps) horizon scheduler who
        (serviceClientPolicy setup deps duration leaks bound turns timing clients who))
      (2 * horizon + 1)).bind (fun final =>
        (settle final.state).map fun payoffs =>
          (reader final.state, payoffs)) =
      (app.roundsFrom (serviceInitialDistribution setup deps) scheduler
        (serviceClientPolicy setup deps duration leaks bound turns timing clients) horizon).bind
          (fun execution => (settle (app.finished execution)).map
            fun payoffs => (reader
              (app.finished execution), payoffs)) := by
    have joint := congrArg (fun law : PMF app.ProtocolState =>
      law.bind fun final =>
        (settle final).map fun payoffs =>
          (reader final, payoffs)) states
    simpa only [PMF.bind_map, Function.comp_def] using joint
  have compared :=
    (sourceServiceTurnPolicy_execution_settlement_distributionError_readout serial reader contract
      timing
      clients terminal sample authentic
      (fun final => utility (final.state, final.disqualifications)) deposit).map
        (fun outcome => (outcome.1.map (fun final => (final.state, final.disqualifications)),
          outcome.2))
  rw [← sourceServiceClientPolicy_roundsFrom] at compared
  have observedNative := congrArg
    (PMF.map (fun outcome =>
      (outcome.1.map (fun final => (final.state, final.disqualifications)), outcome.2))) native
  have normalizedLaw := congrArg
    (PMF.map (fun outcome => (some outcome, utility outcome)))
    (setup.run_normalizeDisclosures_eq original)
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Option.map_some]
    at compared observedNative normalizedLaw
  rw [← observedNative, normalizedLaw] at compared
  exact compared

/-- The service-reader instance of
`sourceServiceClients_clientPolicy_settlement_distributionError_readout`. -/
theorem sourceServiceClients_clientPolicy_settlement_distributionError
    {deps : setup.dataflowGraph.Dependencies} {duration : (serviceGraph setup deps).EventId → Nat}
    {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket (serviceGraph setup deps))}
    {scheduler : (serviceApplication setup deps duration leaks).Scheduler} {horizon turns : Nat}
    {delay bound : (serviceGraph setup deps).EventId → Nat}
    (serial : (serviceGraph setup deps).ActorSerial)
    (contract : AsyncContract (serviceTimeouts setup deps duration) leaks
      (serviceInitialDistribution setup deps) horizon scheduler delay bound)
    (timing : TurnTiming (serviceGraph setup deps) turns)
      (original : BehavioralProfile setup.program)
    (terminal : FirstTurnSourceAgreement setup deps duration leaks horizon scheduler bound turns
      (normalizeDisclosureProfile setup.program original))
    (menu : (serviceApplication setup deps duration leaks).ResponseMenu)
    (covered : ∀ who, menu.Admissible (serviceInitialDistribution setup deps) horizon scheduler who
      (serviceClientPolicy setup deps duration leaks bound turns timing
        (normalizeDisclosureProfile setup.program original) who))
    (sample : List (SettledEvidence setup deps) → PMF (List (SettledEvidence setup deps)))
    (authentic : ∀ actual observed, observed ∈ (sample actual).support → observed ⊆ actual)
    (utility : State L setup.program.terminalCtx × Disqualifications Player → Player → ℝ)
    (deposit : Player → ℝ) :
    let settle := TerminalAudit.settlement
      (serviceBaseUtility setup deps duration leaks
        (fun final => utility (final.state, final.disqualifications)))
      ((serviceAuditObservation (serviceTimeouts setup deps duration)) leaks)
      (serviceSourceAudit setup deps duration leaks sample) deposit
    PMF.WithinTV timing.deferralError
      (((menu.information (serviceInitialDistribution setup deps) horizon scheduler).runBehavioral
        (fun who => menu.restrictPolicy (serviceInitialDistribution setup deps) horizon scheduler
          who
          (serviceClientPolicy setup deps duration leaks bound turns timing
            (normalizeDisclosureProfile setup.program original) who))
        (2 * horizon + 1)).bind (fun final =>
          (settle final.state).map fun payoffs =>
            ((serviceSourceReadout setup deps duration leaks final.state).map
              (fun terminal => (terminal.state, terminal.disqualifications)), payoffs)))
      ((setup.run original).map
        (fun final =>
          (some (final.state, final.disqualifications),
            utility (final.state, final.disqualifications)))) :=
  sourceServiceClients_clientPolicy_settlement_distributionError_readout serial
    (serviceSourceReadout setup
    deps
    duration leaks) contract timing
    original terminal menu covered sample authentic utility deposit

end Settlement

end

end

end Vegas
