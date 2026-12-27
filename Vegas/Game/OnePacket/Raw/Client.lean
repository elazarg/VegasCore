module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Decisions.RetainedDeviation
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Client
public import Vegas.Game.OnePacket.Delivery.Preservation
public import Vegas.Game.OnePacket.Raw.Extension

@[expose] public section

/-! # Clients on the bounded raw ledger

A client plays a strategy of the program. Its rules apply at the player's turns, and they leave
three things open (`Vegas.ClientFilling`): whether and how to send after a missed chance, what to do
at the other inputs of the one-packet game, and what to do at the inputs that the one-packet game
does not have, which are those after a packet that the audit forbids. The client is a function of
the strategy and of this filling (`Vegas.rawClient`).

If everyone runs a client, then the results and the settled payoffs are those of the program,
with any filling (`Vegas.rawClient_settlement`). If an assessment of the one-packet game
consists of clients, then so does its extension to the bounded raw ledger
(`Vegas.exists_rawClient_of_extends`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool}

/-- **What the rules of a client leave open.** -/
structure ClientFilling (O : ProgramOutline setup omits)
    (deadlines : EventDeadlines setup.programOrderGraph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
    (bounds : MessageBounds setup.programOrderGraph) (horizon : Nat)
    (builder : (application setup deadlines leaks).Builder) where
  /-- Whether and how to send after a missed chance. -/
  late : (delivery O deadlines leaks bounds horizon builder).Key →
    PMF (Option (delivery O deadlines leaks bounds horizon builder).Way)
  /-- What to do at the inputs of the one-packet game for which there are no rules. -/
  unplanned : (who : Player) →
    (onePacketInformation setup deadlines leaks bounds horizon builder).BehavioralPolicy who
  /-- What to do at the inputs that the one-packet game does not have. -/
  violation : (who : Player) → ((bounds.menu deadlines leaks).information
    (initialDistribution setup) horizon builder).BehavioralPolicy who

variable {O : ProgramOutline setup omits} {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- **The client of a strategy on the bounded raw ledger.** It is the client of the one-packet game
at the inputs of that game. It does not remember which of several submissions with the same effect
it has made. -/
def rawClient (filling : ClientFilling O deadlines leaks bounds horizon builder)
    (strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who) (who : Player) :
    ((bounds.rawMenu deadlines leaks).information (initialDistribution setup) horizon
      builder).BehavioralPolicy who :=
  bounds.canonicalRawPolicy deadlines leaks (initialDistribution setup) horizon builder who
    ((bounds.onePacketRestriction deadlines leaks (initialDistribution setup) horizon
      builder).extendProfile ((delivery O deadlines leaks bounds horizon builder).client strategy
        filling.late filling.unplanned) filling.violation who)

/-- **Clients have the results and settled payoffs of the program**, with any filling,
and the audit charges nobody. The audit may observe anything. -/
theorem rawClient_settlement [Finite (setup.offeredProtocol omits).History]
    [(application setup deadlines leaks).FiniteNature (initialDistribution setup) builder]
    (laws : (delivery O deadlines leaks bounds horizon builder).Laws)
    (completes : CompletesPlay deadlines leaks (initialDistribution setup) horizon builder)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (collector : EvidenceCollector (CountEvidence setup.programOrderGraph)) (deposit : Player → ℝ)
    (filling : ClientFilling O deadlines leaks bounds horizon builder)
    (strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who) :
    let audit := countAudit deadlines leaks collector.sample
    let observe := (application setup deadlines leaks).stateTraffic
    let law := (bounds.rawMenu deadlines leaks).run (initialDistribution setup) horizon builder
      (rawClient filling strategy)
    (∀ final ∈ law.support, ∀ who, TerminalAudit.charge observe audit final.state who = 0) ∧
    law.bind (fun final => (TerminalAudit.settlement
        (disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks) observe
        audit deposit final.state).map fun payoffs =>
          (sourceReadout setup deadlines leaks final.state, payoffs)) =
      ((setup.offeredModel omits).runBehavioral strategy (instructionCount setup.program + 1)).map
        (programReadoutDisqualification setup parameter utility disqualifiedPayoff) := by
  classical
  intro audit observe law
  let restriction := bounds.onePacketRestriction deadlines leaks (initialDistribution setup) horizon
    builder
  let client := (delivery O deadlines leaks bounds horizon builder).client strategy filling.late
    filling.unplanned
  let base := disqualificationBase setup deadlines parameter utility disqualifiedPayoff leaks
  have extended := restriction.initialized_law client _
    (ActionRestriction.extendProfile_extends _ _ filling.violation) (2 * horizon + 1)
  have onePacket : (((bounds.menu deadlines leaks).information (initialDistribution setup) horizon
        builder).runBehavioral (restriction.extendProfile client filling.violation)
          (2 * horizon + 1)).map History.state =
      ((onePacketInformation setup deadlines leaks bounds horizon builder).runBehavioral client
        (2 * horizon + 1)).map History.state := by
    rw [← extended, PMF.map_comp]
    rfl
  have named := (reactiveNormalization deadlines leaks).canonical_initial_stateDistribution
    (bounds.rawMenu deadlines leaks) (bounds.rawMenu_recall deadlines leaks)
    (bounds.rawMenu_closed deadlines leaks) (initialDistribution setup) horizon builder
    (restriction.extendProfile client filling.violation) (2 * horizon + 1)
  obtain ⟨clean, settled⟩ := TerminalAudit.settlement_transport_of_normalized_distribution
    (((onePacketInformation setup deadlines leaks bounds horizon builder).runBehavioral client
      (2 * horizon + 1)).map History.state)
    (law.map fun final : ((bounds.rawMenu deadlines leaks).protocol (initialDistribution setup)
      horizon builder).History => final.state)
    (reactiveNormalization deadlines leaks).state
    ((PMF.map_comp _ _ _).trans (named.trans onePacket)) base
    observe audit deposit (disqualificationBase_normalization setup deadlines parameter utility
      disqualifiedPayoff leaks)
    ((application setup deadlines leaks).stateTraffic_normalization
      (reactiveNormalization deadlines leaks))
    (fun state supported who => by
      rw [PMF.support_map] at supported
      obtain ⟨final, -, rfl⟩ := supported
      exact bounds.onePacketMenu_countCharge_zero deadlines leaks _ horizon builder collector final
        who)
  refine ⟨fun final reached => clean final.state (by
    rw [PMF.support_map]
    exact ⟨final, reached, rfl⟩), ?_⟩
  have read (state : (application setup deadlines leaks).ProtocolState) :
      sourceReadout setup deadlines leaks ((reactiveNormalization deadlines leaks).state state) =
        sourceReadout setup deadlines leaks state := by
    cases state <;> rfl
  have pairs := congrArg (PMF.map (Prod.map (sourceReadout setup deadlines leaks) id)) settled
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map_apply, id_eq,
    read] at pairs
  exact pairs.trans (delivery_client_distribution parameter utility disqualifiedPayoff laws
    completes strategy filling.late filling.unplanned)

/-- **The extension of clients to the bounded raw ledger consists of clients** of the same
strategy. -/
theorem exists_rawClient_of_extends
    {onePacket : (onePacketInformation setup deadlines leaks bounds horizon
      builder).BehavioralAssessment}
    {target : ((bounds.rawMenu deadlines leaks).information (initialDistribution setup) horizon
      builder).BehavioralAssessment}
    (extension : bounds.ExtendsOnePacketAssessment deadlines leaks (initialDistribution setup)
      horizon builder onePacket target)
    {strategy : (who : Player) → (setup.offeredModel omits).BehavioralPolicy who}
    (client : ∃ late unplanned, onePacket.strategy =
      (delivery O deadlines leaks bounds horizon builder).client strategy late unplanned) :
    ∃ filling : ClientFilling O deadlines leaks bounds horizon builder,
      target.strategy = rawClient filling strategy := by
  obtain ⟨late, unplanned, same⟩ := client
  obtain ⟨effective, extended, -, played, -⟩ := extension
  refine ⟨⟨late, unplanned, effective.strategy⟩, played.trans (funext fun who => ?_)⟩
  exact congrArg _ (congrFun (extended.eq_extendProfile.trans (by rw [same])) who)

end Vegas
