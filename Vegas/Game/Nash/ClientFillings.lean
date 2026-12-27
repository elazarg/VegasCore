module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Deviation
public import Vegas.Game.Nash.PromptClient
public import Vegas.Game.Nash.Abstract
public import Vegas.Game.OnePacket.Delivery.Payoffs
public import Vegas.Game.OnePacket.Raw.Client
public import Vegas.Game.OnePacket.Raw.NashExtension
public import Vegas.Game.Program.AbstractHistory

@[expose] public section

/-! # Clients of a Nash equilibrium, with any filling

If everyone runs a client, then the results and payoffs on the bounded raw ledger are those of the
program (`Vegas.LedgerSetup.rawClient_settlement`).

In the one-packet game a player that fails has a fixed disqualification utility. If everyone has to
act in the program, and nobody prefers to fail, then a profile is a Nash equilibrium of the program
if and only if its clients are one, whatever they do after a missed chance and at the inputs for
which there are no rules (`Vegas.LedgerSetup.isεNash_client_iff_abstract`). If players may omit
actions, then the profile has to extend to a Nash equilibrium of the game with disqualification, in
which players may also bind values that must fail (`Vegas.LedgerSetup.isεNash_client`).

On the bounded raw ledger the filling has a third part: what the client does at the inputs that the
one-packet game does not have. Under a count audit with sufficient deposits this part does not
matter either: if clients are a Nash equilibrium of the one-packet game, then so are they on the raw
ledger (`Vegas.LedgerSetup.isεNash_rawClient`).

One filling is known to work. The compiled client is a client that gives up after a missed chance
(`Vegas.restrict_compiledClient_eq_client`), and it is a Nash equilibrium against every ledger
policy. The filling makes no difference
(`GameTheory.Protocol.InformationModel.Delivery.Laws.isεNash_client_iff`).

The deviating player stays within the message bounds. This matters: beyond them it can send a packet
that the audit permits, although the one-packet game does not have it. Then the others are at an
input without rules, and nobody pays for it.
-/

noncomputable section

namespace Vegas.LedgerSetup

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (ledger : LedgerSetup Player L) (admission : AdmissionRules ledger.setup.program)

variable [Fintype Player]

/-- The menu of the one-packet game. -/
abbrev onePacketMenu : ledger.app.ResponseMenu :=
  ledger.bounds.onePacketMenu ⟨ledger.duration⟩ ledger.leaks

variable (covers : ledger.bounds.CoversOutputValues)
  (slots : ∀ who, bindingEventCount ledger.setup.programOrderGraph who <
    ledger.bounds.candidateCount)
include covers slots

variable {omits : Bool} (O : ProgramOutline ledger.setup omits)

local notation "time" => EventDeadlines.mk ledger.duration
local notation "Delivered" => delivery O time ledger.leaks ledger.bounds ledger.horizon
  ledger.builder

variable {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ)
  (disqualifiedPayoff : Player → ℝ)

local notation "failing" => disqualificationUtility ledger.setup.program disqualifiedPayoff utility

omit covers slots in
/-- At the end of play the fixed disqualification utility can be read from the typed result. -/
theorem deliveredPayoff_of_terminal
    {final : (onePacketProtocol ledger.setup time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).History}
    (over : (onePacketProtocol ledger.setup time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).terminal final.state) (who : Player) :
    deliveredPayoff parameter utility disqualifiedPayoff who final =
      ledger.basePayoff parameter failing final.state who := by
  unfold deliveredPayoff
  have trace := final.trace
  revert over trace
  cases final.state with
  | none => exact fun over => over.elim
  | some control =>
      intro over trace
      obtain ⟨terminal, read⟩ := ledgerReadout_exists_of_terminal ledger.setup
        ledger.setup.programOrderDependencies ledger.duration ledger.leaks control
        (ledger.timely.completes control (ledger.onePacketMenu.toRawTrace _ _ _ trace) over)
      exact disqualificationBase_eq_readout_of_readout ledger.setup time parameter utility
        disqualifiedPayoff ledger.leaks _ terminal read who

/-- **If a profile of the program extends to a Nash equilibrium of the game with disqualification,
then its clients are a Nash equilibrium of the one-packet game, with any filling.** A
player that fails has a fixed disqualification utility. If everyone has to act in the program, then
nobody prefers it. If players may omit actions, then the inputs of players that have failed have to
be irrelevant. -/
theorem isεNash_client
    (irrelevant : omits = true → ledger.setup.FailedInputsIrrelevant parameter utility)
    (below : omits = false → ∀ (final : (ledger.setup.offeredProtocol omits).History),
      (ledger.setup.offeredProtocol omits).terminal final.state → ∀ who,
        disqualifiedPayoff who ≤ Vegas.programPayoff parameter utility disqualifiedPayoff who final)
    {strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who}
    {source : Profile (ledger.disqualificationModel admission).behavioralSignature}
    (agrees : (ledger.setup.offeredRestriction omits admission).ExtendsProfile strategy source)
    {ε : ℝ} (equilibrium : ledger.DisqualificationNash admission parameter failing ε source)
    (late : (Delivered).Key → PMF (Option (Delivered).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who) :
    IsεNash (ledger.gameForm ledger.onePacketMenu)
      (fun final who => deliveredPayoff parameter utility disqualifiedPayoff who final) ε
      ((Delivered).client strategy late unplanned) := by
  have laws := delivery_laws (O := O) covers slots ledger.timely.reaction
    ledger.timely.inclusion ledger.timely.completes ledger.meets
  have stakes := delivery_stakes (O := O) (bounds := ledger.bounds) parameter utility
    disqualifiedPayoff ledger.timely.completes irrelevant below
  have bounded := ledger.onePacketMenu.bounded (initialDistribution ledger.setup) ledger.horizon
    ledger.builder
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have : Finite (ledger.setup.offeredProtocol omits).History :=
    ledger.setup.offered_finite_history omits
      (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
  have : Finite (ledger.onePacketMenu.protocol (initialDistribution ledger.setup) ledger.horizon
    ledger.builder).History := ledger.onePacketMenu.finite_history _ _ _
  have : Finite (ledger.gameForm ledger.onePacketMenu).sig.Outcome := this
  have inMenu := ledger.isεNash_restrict ledger.onePacketMenu _ _
    (fun who => (onePacketMenu_admits_compiledClient covers slots 0 _ who).admitsPlay)
    ((ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter failing 0 ε source).mpr
      equilibrium)
  have paid : IsεNash (ledger.gameForm ledger.onePacketMenu)
      (fun final who => deliveredPayoff parameter utility disqualifiedPayoff who final) ε
      (ledger.restrict ledger.onePacketMenu
        (ledger.unrestrictedClients admission 0 source)) := by
    have same (profile) (who : Player) :
        expect ((ledger.gameForm ledger.onePacketMenu).play profile)
            (deliveredPayoff parameter utility disqualifiedPayoff who) =
          expect ((ledger.gameForm ledger.onePacketMenu).play profile)
            (fun final => ledger.basePayoff parameter failing final.state who) :=
      expect_congr_on_support fun final member => ledger.deliveredPayoff_of_terminal parameter
        utility disqualifiedPayoff ((InformationModel.runBehavioralTerminalFrom_support_terminal _
          bounded.wellFoundedHistories profile _ final
          (by rwa [InformationModel.runBehavioralTerminalFrom_initHistory _ _ _ bounded]))) who
    rw [isεNash_iff_expect_le_of_finite] at inMenu ⊢
    intro who deviation
    rw [same, same]
    exact inMenu who deviation
  have compiled : ledger.restrict ledger.onePacketMenu (ledger.unrestrictedClients admission 0
      source) = (Delivered).client strategy (Delivered).giveUp _ :=
    restrict_compiledClient_eq_client covers slots ledger.timely.reaction ledger.meets admission
      agrees 0 laws
  rw [compiled] at paid
  exact (laws.isεNash_client_iff stakes (ledger.setup.offered_bounded omits).wellFoundedHistories
    bounded _ _ _ _ ε).mp paid

/-- **Clients have the results and settled payoffs of the program on the bounded raw ledger**,
with any filling, and the audit charges nobody. -/
theorem rawClient_settlement (collector : EvidenceCollector (CountEvidence
      ledger.setup.programOrderGraph)) (deposit : Player → ℝ)
    (filling : ClientFilling O time ledger.leaks ledger.bounds ledger.horizon ledger.builder)
    (strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who) :
    let audit := countAudit time ledger.leaks collector.sample
    let observe := ledger.app.stateTraffic
    let law := ledger.run ledger.rawMenu (rawClient filling strategy)
    (∀ final ∈ law.support, ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
    law.bind (fun final => (TerminalAudit.settlement
        (disqualificationBase ledger.setup time parameter utility disqualifiedPayoff ledger.leaks)
        observe audit deposit final.state).map fun payoffs =>
          (sourceReadout ledger.setup time ledger.leaks final.state, payoffs)) =
      ((ledger.setup.offeredModel omits).runBehavioral strategy
        (instructionCount ledger.setup.program + 1)).map
          (programReadoutDisqualification ledger.setup parameter utility disqualifiedPayoff) := by
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have : Finite (ledger.setup.offeredProtocol omits).History :=
    ledger.setup.offered_finite_history omits
      (finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values)
  exact Vegas.rawClient_settlement (delivery_laws (O := O) covers slots ledger.timely.reaction
    ledger.timely.inclusion ledger.timely.completes ledger.meets) ledger.timely.completes parameter
    utility disqualifiedPayoff collector deposit filling strategy

omit covers slots in
/-- **Clients that are a Nash equilibrium of the one-packet game are one on the bounded raw ledger,
whatever they do at the inputs that the one-packet game does not have.** The audit finds a forbidden
packet with a probability that, times the deposit, covers what a player can gain. -/
theorem isεNash_rawClient
    (collector : EvidenceCollector (CountEvidence ledger.setup.programOrderGraph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (deposit : Player → ℝ) (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (funded : ∀ (compliant : (ledger.onePacketMenu.protocol (initialDistribution ledger.setup)
        ledger.horizon ledger.builder).TerminalHistory)
      (deviating : (ledger.rawMenu.protocol (initialDistribution ledger.setup) ledger.horizon
        ledger.builder).TerminalHistory) who,
      disqualificationBase ledger.setup time parameter utility disqualifiedPayoff ledger.leaks
          deviating.1.state who -
        disqualificationBase ledger.setup time parameter utility disqualifiedPayoff ledger.leaks
          compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who)
    (filling : ClientFilling O time ledger.leaks ledger.bounds ledger.horizon ledger.builder)
    {strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who} {ε : ℝ}
    (onePacket : IsεNash (ledger.gameForm ledger.onePacketMenu)
      (fun final who => deliveredPayoff parameter utility disqualifiedPayoff who final) ε
      ((Delivered).client strategy filling.late filling.unplanned)) :
    IsεNash (ledger.gameForm ledger.rawMenu)
      (fun final => TerminalAudit.utility
        (disqualificationBase ledger.setup time parameter utility disqualifiedPayoff ledger.leaks)
        ledger.app.stateTraffic (countAudit time ledger.leaks collector.sample) deposit
          final.state) ε
      (rawClient filling strategy) :=
  ledger.bounds.onePacket_raw_isεNash time ledger.leaks (initialDistribution ledger.setup)
    ledger.horizon ledger.builder collector observationRate deliveryRate delivery_nonnegative
    coverage _ (disqualificationBase_normalization ledger.setup time parameter utility
      disqualifiedPayoff ledger.leaks) deposit deposit_nonnegative funded
    (ActionRestriction.extendProfile_extends _ _ filling.violation) onePacket

omit O in
/-- **A profile of a program in which everyone has to act is a Nash equilibrium if and only if its
clients are, with any filling.** Nobody prefers the disqualification utility. -/
theorem isεNash_client_iff_abstract (wellFormed : ledger.setup.WellFormed)
    (below : ∀ (final : ledger.setup.abstractProtocol.History) terminal,
      ledger.setup.protocolReadout final.state = some terminal →
        ∀ who, disqualifiedPayoff who ≤ utility
          (ledger.setup.parameterOutcome parameter terminal) who)
    (abstract : Profile ledger.setup.abstractModel.behavioralSignature) (ε : ℝ)
    (late : (delivery (.whole wellFormed) time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).Key → PMF (Option (delivery (.whole wellFormed) time ledger.leaks
        ledger.bounds ledger.horizon ledger.builder).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who) :
    IsεNash (ledger.gameForm ledger.onePacketMenu)
        (fun final who => deliveredPayoff parameter utility disqualifiedPayoff who final) ε
        ((delivery (.whole wellFormed) time ledger.leaks ledger.bounds ledger.horizon
          ledger.builder).client abstract late unplanned) ↔
      ledger.AbstractNash parameter utility abstract ε := by
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have binding := finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values
  have : Finite ledger.setup.abstractProtocol.History :=
    ledger.setup.abstract_finite_history binding
  have : Finite (ledger.setup.offeredProtocol false).History := this
  have : Finite (ledger.onePacketMenu.protocol (initialDistribution ledger.setup) ledger.horizon
    ledger.builder).History := ledger.onePacketMenu.finite_history _ _ _
  have pays : (fun (final : ledger.setup.abstractProtocol.History) who =>
        Vegas.programPayoff parameter utility disqualifiedPayoff who final) =
      fun final => ledger.programPayoff parameter utility final.state :=
    funext fun final => funext fun who =>
      ledger.setup.abstract_disqualificationReadoutUtility wellFormed parameter utility
        disqualifiedPayoff final who
  have least : false = false → ∀ (final : (ledger.setup.offeredProtocol false).History),
      (ledger.setup.offeredProtocol false).terminal final.state → ∀ who,
        disqualifiedPayoff who ≤ Vegas.programPayoff parameter utility disqualifiedPayoff who
        final := by
    intro _ final over who
    obtain ⟨terminal, read⟩ := ledger.setup.exists_protocolReadout_of_terminal
      (AdmissionRules.values ledger.setup.program) over
    refine (below final terminal read who).trans_eq ?_
    refine Eq.trans ?_ (congrFun (congrFun pays final) who).symm
    simp only [LedgerSetup.programPayoff, read, Option.elim_some]
  constructor
  · intro equilibrium
    have laws := delivery_laws (O := .whole wellFormed) covers slots ledger.timely.reaction
      ledger.timely.inclusion ledger.timely.completes ledger.meets
    have inProgram := laws.isεNash_of_client (delivery_stakes (O := .whole wellFormed)
      (bounds := ledger.bounds) parameter utility disqualifiedPayoff ledger.timely.completes nofun
      least) (ledger.setup.offered_bounded false) (ledger.onePacketMenu.bounded _ _ _) equilibrium
    exact (congrArg (fun payoff => IsεNash (ledger.setup.abstractModel.toBehavioralGameForm _)
      payoff ε abstract) pays).mp inProgram
  · intro equilibrium
    let admission := AdmissionRules.values ledger.setup.program
    have agrees := ledger.setup.abstractSourceProfile_extends admission abstract
    refine ledger.isεNash_client admission covers slots (.whole wellFormed) parameter utility
      disqualifiedPayoff nofun least agrees ?_ late unplanned
    exact (ledger.setup.abstract_isεNash_preserved admission binding wellFormed parameter utility
      disqualifiedPayoff below abstract _ agrees ε equilibrium).1

end Vegas.LedgerSetup
