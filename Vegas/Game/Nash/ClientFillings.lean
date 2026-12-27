module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Deviation
public import Vegas.Game.Nash.PromptClient
public import Vegas.Game.Nash.Intended
public import Vegas.Game.OnePacket.Delivery.Payoffs
public import Vegas.Game.OnePacket.Raw.NashExtension
public import Vegas.Game.Program.IntendedHistory

@[expose] public section

/-! # Clients of a Nash equilibrium, however their holes are filled

In the one-packet game a player that fails has a fixed exit payoff. Then the clients of a Nash
equilibrium of the program are a Nash equilibrium, whatever they do after a missed chance and at
the inputs for which there are no rules (`Vegas.LedgerSetup.isεNash_client`). If everyone has to
act in the program, and nobody prefers to fail, then the converse holds as well
(`Vegas.LedgerSetup.isεNash_client_iff_intended`).

On the bounded raw ledger a client has a third hole: what it does at the inputs that the one-packet
game does not have. Under a count audit with sufficient deposits, every filling of all three holes
gives a Nash equilibrium (`Vegas.LedgerSetup.isεNash_rawClient`).

One filling is known to work. The policy that decides at its first turn is a client that gives up
after a missed chance, and it is a Nash equilibrium against every ledger policy. The filling makes
no difference (`GameTheory.Protocol.InformationModel.Delivery.Laws.isεNash_client_iff`).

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
  (ledger : LedgerSetup Player L) (admission : CommitmentInterface ledger.setup.program)

/-- The policies that decide at their first turn for an event. -/
abbrev firstTurnPolicies (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    Profile ledger.unrestrictedGame.sig :=
  compiledTurnPolicy ledger.setup ledger.setup.informationDependencies ledger.duration
    ledger.leaks ledger.bound turns firstTurnTiming
    (normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source))

/-- Silence after a mistake of one's own does not change the Nash error. -/
theorem isεNash_firstTurnPolicies_iff (payoff : ledger.app.ProtocolState → Player → ℝ)
    (turns : Nat) (ε : ℝ) (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    IsεNash ledger.unrestrictedGame payoff ε (ledger.firstTurnPolicies admission turns source) ↔
      IsεNash ledger.unrestrictedGame payoff ε
        (ledger.unrestrictedClients admission turns source) := by
  have honest : ledger.unrestrictedGame.play (ledger.unrestrictedClients admission turns source) =
      ledger.unrestrictedGame.play (ledger.firstTurnPolicies admission turns source) :=
    congrArg (PMF.map ledger.app.finished) (compiledClient_roundsFrom ledger.builder ledger.bound
      turns firstTurnTiming _ ledger.horizon)
  have deviating (who : Player) (alternative : ledger.app.Policy) :
      ledger.unrestrictedGame.play (Profile.update
          (ledger.unrestrictedClients admission turns source) who alternative) =
        ledger.unrestrictedGame.play (Profile.update
          (ledger.firstTurnPolicies admission turns source) who alternative) :=
    congrArg (PMF.map ledger.app.finished) (compiledClient_deviation_roundsFrom ledger.builder
      ledger.bound turns firstTurnTiming _ who alternative ledger.horizon)
  rw [isεNash_iff, isεNash_iff]
  refine forall₂_congr fun who alternative => ?_
  rw [honest, deviating]

variable [Fintype Player]

/-- The menu of the one-packet game. -/
abbrev onePacketMenu : ledger.app.ResponseMenu :=
  ledger.bounds.onePacketMenu ⟨ledger.duration⟩ ledger.leaks

variable (covers : ledger.bounds.CoversOutputValues)
  (slots : ∀ who, bindingEventCount ledger.setup.informationGraph who <
    ledger.bounds.candidateCount)
include covers slots

/-- The one-packet game admits the policies that decide at their first turn. -/
theorem onePacketMenu_admits_firstTurn (turns : Nat)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    ledger.Admits ledger.onePacketMenu (ledger.firstTurnPolicies admission turns source) := by
  intro who control trace _ response supported
  cases sent : response.transmission with
  | none =>
      cases response
      cases sent
      exact ledger.bounds.silence_onePacket _ _ who _ _
  | some material =>
      obtain ⟨event, choice, turn, unsent, _, rfl⟩ := compiledTurnPolicy_submission supported sent
      exact onePacket_canonical_offered covers slots trace who event turn unsent choice

variable {omits : Bool} (O : ProgramOutline ledger.setup omits)

local notation "time" => EventTimeouts.mk ledger.duration
local notation "Delivered" => delivery O time ledger.leaks ledger.bounds ledger.horizon
  ledger.builder

omit slots covers in
/-- A choice at an own turn is a response. -/
private theorem choice_eq_some {who : Player} {past view}
    (choice : (onePacketInformation ledger.setup time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).Choice who (some (past, view))) :
    some (choice.1.getD ⟨none⟩) = choice.1 := by
  obtain ⟨_, action, member, rfl⟩ := choice
  rfl

/-- **The policies that decide at their first turn are clients** that give up after a missed
chance. -/
theorem restrict_firstTurn_eq_client
    {strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who}
    {source : Profile (ledger.sourceModel admission).behavioralSignature}
    (agrees : (ledger.setup.offeredRestriction omits admission).ExtendsProfile strategy source)
    (turns : Nat) :
    ledger.restrict ledger.onePacketMenu (ledger.firstTurnPolicies admission turns source) =
      (Delivered).client strategy (Delivered).giveUp
        (ledger.restrict ledger.onePacketMenu
          (ledger.firstTurnPolicies admission turns source)) := by
  have laws := delivery_laws (O := O) covers slots ledger.timely.opportunity
    ledger.timely.inclusion ledger.timely.completes ledger.meets
  refine Delivery.plays_iff_client.mp fun who info asked => ?_
  obtain ⟨h, x, d, placed, running, active, rfl⟩ := id asked
  rcases place_cases placed with ⟨before, _, _⟩ | ⟨control, _, _, stands, rfl⟩
  · rw [before] at active
    cases active
  have acting := stands.active_iff.mp active
  rw [stands.info acting] at asked ⊢
  rw [← Delivery.client_of_asked (unplanned := fun who => ledger.restrict ledger.onePacketMenu
    (ledger.firstTurnPolicies admission turns source) who) asked]
  apply pmf_map_injective Subtype.val_injective
  refine (ledger.onePacketMenu.restrictPolicy_map_val _ _ _ who _ _ _
    (ledger.onePacketMenu_admits_firstTurn admission covers slots turns source who control
      stands.trace acting)).trans ?_
  refine (congrArg (PMF.map some) (compiledTurnPolicy_eq_client (unplanned := fun who =>
    ledger.restrict ledger.onePacketMenu (ledger.firstTurnPolicies admission turns source) who)
      covers slots ledger.timely.opportunity ledger.meets admission agrees turns laws
        asked)).trans ((PMF.map_comp _ _ _).trans ?_)
  exact congrArg (PMF.map · _) (funext fun choice => ledger.choice_eq_some choice)

variable {Parameter : Type} (parameter : State L ledger.setup.context → Parameter)
  (utility : Parameter × PublicOutcome ledger.setup.program → Player → ℝ) (exit : Player → ℝ)

local notation "failing" => disqualificationUtility ledger.setup.program exit utility

omit covers slots in
/-- At the end of play the fixed exit payoff can be read from the typed result. -/
theorem deliveredPayoff_of_terminal
    {final : (onePacketProtocol ledger.setup time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).History}
    (over : (onePacketProtocol ledger.setup time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).terminal final.state) (who : Player) :
    deliveredPayoff parameter utility exit who final =
      ledger.basePayoff parameter failing final.state who := by
  unfold deliveredPayoff
  have trace := final.trace
  revert over trace
  cases final.state with
  | none => exact fun over => over.elim
  | some control =>
      intro over trace
      obtain ⟨terminal, read⟩ := ledgerReadout_exists_of_terminal ledger.setup
        ledger.setup.informationDependencies ledger.duration ledger.leaks control
        (ledger.timely.completes control (ledger.onePacketMenu.toRawTrace _ _ _ trace) over)
      exact disqualificationBase_eq_readout_of_readout ledger.setup time parameter utility exit
        ledger.leaks _ terminal read who

/-- **The clients of a Nash equilibrium of the program are a Nash equilibrium of the one-packet
game, however their holes are filled.** A player that fails has a fixed exit payoff. If everyone has
to act in the program, then nobody prefers it. If players may omit actions, then the inputs of
players that have failed have to be irrelevant. -/
theorem isεNash_client
    (irrelevant : omits = true → ledger.setup.FailedInputsIrrelevant parameter utility)
    (below : omits = false → ∀ (final : (ledger.setup.offeredProtocol omits).History),
      (ledger.setup.offeredProtocol omits).terminal final.state → ∀ who,
        exit who ≤ Vegas.programPayoff parameter utility exit who final)
    {strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who}
    {source : Profile (ledger.sourceModel admission).behavioralSignature}
    (agrees : (ledger.setup.offeredRestriction omits admission).ExtendsProfile strategy source)
    {ε : ℝ} (equilibrium : ledger.SourceNash admission parameter failing ε source)
    (late : (Delivered).Key → PMF (Option (Delivered).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who) :
    IsεNash (ledger.gameForm ledger.onePacketMenu)
      (fun final who => deliveredPayoff parameter utility exit who final) ε
      ((Delivered).client strategy late unplanned) := by
  have laws := delivery_laws (O := O) covers slots ledger.timely.opportunity
    ledger.timely.inclusion ledger.timely.completes ledger.meets
  have stakes := delivery_stakes (O := O) (bounds := ledger.bounds) parameter utility exit
    ledger.timely.completes irrelevant below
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
    (ledger.onePacketMenu_admits_firstTurn admission covers slots 0 source)
    ((ledger.isεNash_firstTurnPolicies_iff admission (ledger.basePayoff parameter failing) 0 ε
      source).mpr ((ledger.isεNash_unaudited_unrestrictedClients_iff admission parameter failing 0
        ε source).mpr equilibrium))
  have paid : IsεNash (ledger.gameForm ledger.onePacketMenu)
      (fun final who => deliveredPayoff parameter utility exit who final) ε
      (ledger.restrict ledger.onePacketMenu (ledger.firstTurnPolicies admission 0 source)) := by
    have same (profile) (who : Player) :
        expect ((ledger.gameForm ledger.onePacketMenu).play profile)
            (deliveredPayoff parameter utility exit who) =
          expect ((ledger.gameForm ledger.onePacketMenu).play profile)
            (fun final => ledger.basePayoff parameter failing final.state who) :=
      expect_congr_on_support fun final member => ledger.deliveredPayoff_of_terminal parameter
        utility exit ((InformationModel.runBehavioralTerminalFrom_support_terminal _
          bounded.wellFoundedHistories profile _ final
          (by rwa [InformationModel.runBehavioralTerminalFrom_initHistory _ _ _ bounded]))) who
    rw [isεNash_iff_expect_le_of_finite] at inMenu ⊢
    intro who deviation
    rw [same, same]
    exact inMenu who deviation
  rw [ledger.restrict_firstTurn_eq_client admission covers slots O agrees 0] at paid
  exact (laws.isεNash_client_iff stakes (ledger.setup.offered_bounded omits).wellFoundedHistories
    bounded _ _ _ _ ε).mp paid

/-- The restriction of the ledger game within the message bounds to the one-packet game. -/
abbrev onePacketRestriction :=
  ledger.bounds.onePacketRestriction time ledger.leaks (initialDistribution ledger.setup)
    ledger.horizon ledger.builder

/-- **The client on the bounded raw ledger**: the client of the one-packet game at the inputs of
that game, and `violation` at all other inputs. It does not remember which of several submissions
with the same effect it has made. -/
def rawClient
    (strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who)
    (late : (Delivered).Key → PMF (Option (Delivered).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who)
    (violation : (who : Player) → ((ledger.bounds.menu time ledger.leaks).information
      (initialDistribution ledger.setup) ledger.horizon ledger.builder).BehavioralPolicy who) :
    Profile (ledger.gameForm ledger.rawMenu).sig := fun who =>
  ledger.bounds.canonicalRawPolicy time ledger.leaks (initialDistribution ledger.setup)
    ledger.horizon ledger.builder who
      (ledger.onePacketRestriction.extendProfile ((Delivered).client strategy late unplanned)
        violation who)

/-- **On the bounded raw ledger, the clients of a Nash equilibrium of the program are a Nash
equilibrium, however all holes are filled.** The audit finds a forbidden packet with a probability
that, times the deposit, covers what a player can gain. -/
theorem isεNash_rawClient
    (irrelevant : omits = true → ledger.setup.FailedInputsIrrelevant parameter utility)
    (below : omits = false → ∀ (final : (ledger.setup.offeredProtocol omits).History),
      (ledger.setup.offeredProtocol omits).terminal final.state → ∀ who,
        exit who ≤ Vegas.programPayoff parameter utility exit who final)
    (collector : EvidenceCollector (CountEvidence ledger.setup.informationGraph))
    (observationRate deliveryRate : Player → ℝ)
    (delivery_nonnegative : ∀ who, 0 ≤ deliveryRate who)
    (coverage : CountEvidenceCoverage collector observationRate deliveryRate)
    (deposit : Player → ℝ) (deposit_nonnegative : ∀ who, 0 ≤ deposit who)
    (funded : ∀ (compliant : (ledger.onePacketMenu.protocol (initialDistribution ledger.setup)
        ledger.horizon ledger.builder).TerminalHistory)
      (deviating : (ledger.rawMenu.protocol (initialDistribution ledger.setup) ledger.horizon
        ledger.builder).TerminalHistory) who,
      disqualificationBase ledger.setup time parameter utility exit ledger.leaks
          deviating.1.state who -
        disqualificationBase ledger.setup time parameter utility exit ledger.leaks
          compliant.1.state who ≤
        observationRate who * deliveryRate who * deposit who)
    {strategy : (who : Player) → (ledger.setup.offeredModel omits).BehavioralPolicy who}
    {source : Profile (ledger.sourceModel admission).behavioralSignature}
    (agrees : (ledger.setup.offeredRestriction omits admission).ExtendsProfile strategy source)
    {ε : ℝ} (equilibrium : ledger.SourceNash admission parameter failing ε source)
    (late : (Delivered).Key → PMF (Option (Delivered).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who)
    (violation : (who : Player) → ((ledger.bounds.menu time ledger.leaks).information
      (initialDistribution ledger.setup) ledger.horizon ledger.builder).BehavioralPolicy who) :
    IsεNash (ledger.gameForm ledger.rawMenu)
      (fun final => TerminalAudit.utility
        (disqualificationBase ledger.setup time parameter utility exit ledger.leaks)
        ledger.app.stateTraffic (countAudit time ledger.leaks collector.sample) deposit
          final.state) ε
      (ledger.rawClient O strategy late unplanned violation) :=
  ledger.bounds.onePacket_raw_isεNash time ledger.leaks (initialDistribution ledger.setup)
    ledger.horizon ledger.builder collector observationRate deliveryRate delivery_nonnegative
    coverage _ (disqualificationBase_normalization ledger.setup time parameter utility exit
      ledger.leaks) deposit deposit_nonnegative funded
    (ledger.onePacketRestriction.extendProfile_extends _ violation)
    (ledger.isεNash_client admission covers slots O parameter utility exit irrelevant below agrees
      equilibrium late unplanned)

omit O in
/-- **A profile of a program in which everyone has to act is a Nash equilibrium if and only if its
clients are, however their holes are filled.** Nobody prefers the exit payoff. -/
theorem isεNash_client_iff_intended (wellFormed : ledger.setup.WellFormed)
    (below : ∀ (final : ledger.setup.intendedProtocol.History) terminal,
      ledger.setup.protocolReadout final.state = some terminal →
        ∀ who, exit who ≤ utility (ledger.setup.parameterOutcome parameter terminal) who)
    (intended : Profile ledger.setup.intendedModel.behavioralSignature) (ε : ℝ)
    (late : (delivery (.whole wellFormed) time ledger.leaks ledger.bounds ledger.horizon
      ledger.builder).Key → PMF (Option (delivery (.whole wellFormed) time ledger.leaks
        ledger.bounds ledger.horizon ledger.builder).Way))
    (unplanned : (who : Player) → (onePacketInformation ledger.setup time ledger.leaks
      ledger.bounds ledger.horizon ledger.builder).BehavioralPolicy who) :
    IsεNash (ledger.gameForm ledger.onePacketMenu)
        (fun final who => deliveredPayoff parameter utility exit who final) ε
        ((delivery (.whole wellFormed) time ledger.leaks ledger.bounds ledger.horizon
          ledger.builder).client intended late unplanned) ↔
      ledger.IntendedNash parameter utility intended ε := by
  have : ledger.setup.FiniteInitialSupport := ledger.initialFinite
  have binding := finiteBindingTypes_of_initialValues ledger.setup ledger.bounds ledger.values
  have : Finite ledger.setup.intendedProtocol.History :=
    ledger.setup.intended_finite_history binding
  have : Finite (ledger.setup.offeredProtocol false).History := this
  have : Finite (ledger.onePacketMenu.protocol (initialDistribution ledger.setup) ledger.horizon
    ledger.builder).History := ledger.onePacketMenu.finite_history _ _ _
  have pays : (fun (final : ledger.setup.intendedProtocol.History) who =>
        Vegas.programPayoff parameter utility exit who final) =
      fun final => ledger.programPayoff parameter utility final.state :=
    funext fun final => funext fun who =>
      ledger.setup.intended_disqualificationReadoutUtility wellFormed parameter utility exit final
        who
  have least : false = false → ∀ (final : (ledger.setup.offeredProtocol false).History),
      (ledger.setup.offeredProtocol false).terminal final.state → ∀ who,
        exit who ≤ Vegas.programPayoff parameter utility exit who final := by
    intro _ final over who
    obtain ⟨terminal, read⟩ := ledger.setup.exists_protocolReadout_of_terminal
      (CommitmentInterface.values ledger.setup.program) over
    refine (below final terminal read who).trans_eq ?_
    refine Eq.trans ?_ (congrFun (congrFun pays final) who).symm
    simp only [LedgerSetup.programPayoff, read, Option.elim_some]
  constructor
  · intro equilibrium
    have laws := delivery_laws (O := .whole wellFormed) covers slots ledger.timely.opportunity
      ledger.timely.inclusion ledger.timely.completes ledger.meets
    have inProgram := laws.isεNash_of_client (delivery_stakes (O := .whole wellFormed)
      (bounds := ledger.bounds) parameter utility exit ledger.timely.completes nofun least)
      (ledger.setup.offered_bounded false) (ledger.onePacketMenu.bounded _ _ _) equilibrium
    exact (congrArg (fun payoff => IsεNash (ledger.setup.intendedModel.toBehavioralGameForm _)
      payoff ε intended) pays).mp inProgram
  · intro equilibrium
    let admission := CommitmentInterface.values ledger.setup.program
    have agrees := ledger.setup.intendedSourceProfile_extends admission intended
    refine ledger.isεNash_client admission covers slots (.whole wellFormed) parameter utility exit
      nofun least agrees ?_ late unplanned
    exact (ledger.setup.intended_isεNash_preserved admission binding wellFormed parameter utility
      exit below intended _ agrees ε equilibrium).1

end Vegas.LedgerSetup
