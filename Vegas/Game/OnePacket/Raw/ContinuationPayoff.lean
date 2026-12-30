module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.AssessmentFidelity
public import Vegas.Game.Ledger.DisqualificationPayoff

@[expose] public section

/-! # Results and payoffs from a clean boundary

From a clean ledger boundary, an assessment that realizes an abstract one gives the terminal
configuration and the payoff with disqualification the joint law that the program gives them
(`Vegas.OnePacketAssessmentFidelity.continuation_jointDistribution`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (deadlines : EventDeadlines setup.programOrderGraph)
  (leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph))
  (bounds : MessageBounds setup.programOrderGraph) (initial : PMF (application setup deadlines
    leaks).State)
  (horizon : Nat) (builder : (application setup deadlines leaks).Builder)

local notation "E" => ReactiveApplication.ResponseMenu.protocol
  (bounds.onePacketMenu deadlines leaks) initial horizon builder

/-- The law of the terminal configuration determines the joint law of the ledger's terminal
configuration and base payoff law. -/
theorem ledgerConfigAndPayoffs_distribution_of_config
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (onePacket : PMF (E).History) (source : PMF (Config Player L setup.program.terminalCtx))
    (law : onePacket.map (fun final => sourceConfig? setup deadlines leaks final.state) =
      source.map some) :
    onePacket.map (ledgerConfigAndPayoffs setup deadlines leaks bounds initial horizon builder
      parameter utility disqualifiedPayoff) =
      source.map (fun terminal => (some terminal,
        disqualificationTerminalUtility setup parameter utility disqualifiedPayoff terminal)) := by
  let attach := fun read : Option (Config Player L setup.program.terminalCtx) =>
    (read, disqualificationConfigUtility setup parameter utility disqualifiedPayoff read)
  change onePacket.map _ = source.map (attach ∘ some)
  rw [← PMF.map_comp, ← law, PMF.map_comp]
  apply map_congr_on_support
  intro final supported
  have observed : sourceConfig? setup deadlines leaks final.state ∈
      (onePacket.map (fun last => sourceConfig? setup deadlines leaks last.state)).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨final, supported, rfl⟩
  rw [law] at observed
  obtain ⟨terminal, _reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp observed
  apply Prod.ext
  · rfl
  · funext who
    exact disqualificationBase_eq_of_sourceConfig setup deadlines parameter utility
      disqualifiedPayoff leaks
      final.state terminal same.symm who

variable {setup deadlines leaks bounds horizon builder}

/-- Clean-boundary fidelity retains the complete typed source configuration
jointly with the actual ledger disqualification payoff vector. -/
theorem OnePacketAssessmentFidelity.continuation_jointDistribution
    {abstract : setup.abstractModel.BehavioralAssessment}
    {onePacket : (onePacketModel setup deadlines leaks bounds (initialDistribution setup) horizon
      builder).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup deadlines leaks bounds horizon builder
      abstract onePacket)
    {Parameter : Type} (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (disqualifiedPayoff : Player → ℝ)
    (rank : Nat)
    (start : ((bounds.onePacketMenu deadlines leaks).protocol (initialDistribution setup) horizon
      builder).History)
    (anchor : (application setup deadlines leaks).Execution)
    (state : start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup deadlines leaks horizon builder rank anchor)
    (point : ProtocolState setup.program)
    (decoded : orderedPrefix? setup rank anchor.application.config = some point)
    (valid : ProtocolState.Regular setup.program point) :
    ((bounds.onePacketMenu deadlines leaks).runFrom (initialDistribution setup) horizon builder
        onePacket.strategy start).map
        (ledgerConfigAndPayoffs setup deadlines leaks bounds (initialDistribution setup) horizon
          builder
          parameter utility disqualifiedPayoff) =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract.strategy)
        (some point)).map
        (fun terminal => (some terminal,
          disqualificationTerminalUtility setup parameter utility disqualifiedPayoff terminal)) :=
            by
  apply ledgerConfigAndPayoffs_distribution_of_config
  simpa only [sourceContinuation, decoded] using
    fidelity.continuation rank start anchor state boundary point decoded valid

end Vegas
