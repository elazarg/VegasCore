module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.AssessmentFidelity
public import GameTheoryExtensions.Analysis.Protocol.FiniteEquilibrium
public import GameTheoryExtensions.Math.Probability.FiniteObservation

@[expose] public section

/-! # Finite equations for prescribed source decisions, speech, replay and clean continuations -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (timeouts : EventTimeouts setup.informationGraph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph))
  (bounds : MessageBounds setup.informationGraph) (horizon : Nat)
  (scheduler : (application setup timeouts leaks).Scheduler)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds Initial horizon scheduler
local notation "E" => ReactiveApplication.ResponseMenu.protocol (menu) Initial horizon scheduler

/-- The histories at which the source continuation is prescribed. The anchor
and source point are determined by the history and the bounded event rank. -/
structure SourceContinuationSite where
  start : (E).History
  rank : Fin (setup.informationGraph.order.eventCount + 1)
  anchor : (app).Execution
  point : ProtocolState setup.program
  state : start.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩
  reached : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor
  decoded : sourceServicePrefix? setup rank anchor.application.config = some point
  intended : ProtocolState.Intended setup.program point

local notation "Boundary" => SourceContinuationSite setup timeouts leaks bounds horizon scheduler

instance [Finite (E).History] : Finite (Boundary) := by
  apply Finite.of_injective (fun b : Boundary => (b.start, b.rank))
  rintro ⟨s, r, a, p, hs, hr, hd, hi⟩ ⟨s', r', a', p', hs', hr', hd', hi'⟩ eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  have anchors := congrArg (Option.map (fun c : (app).Control => c.execution)) (hs.symm.trans hs')
  change some a = some a' at anchors
  obtain rfl := Option.some.inj anchors
  obtain rfl := Option.some.inj (hd.symm.trans hd')
  rfl

variable {setup timeouts leaks bounds horizon scheduler}

open Classical in
/-- For fixed source data the four probability requirements on the selected
native assessment are equations on finite real coordinates. Coverage and
replay concern only the legal trees and can be supplied once for all candidates. -/
theorem onePacketAssessmentFidelity_iff_atoms
    [Fintype (E).History]
    [∀ i (s : (N).InformationSite i), Fintype ((N).InformationHistory i s.1)]
    [∀ i (s : (N).InformationSite i), Fintype ((N).Choice i s.1)]
    (intended : setup.intendedModel.BehavioralAssessment) (native : (N).BehavioralAssessment)
    (covered : ∀ {who} (source : setup.intendedModel.InformationSite who),
      ∃ site, SourceDecisionRealization setup timeouts leaks bounds horizon scheduler source site)
    (replayed : ∀ {who} (source : setup.intendedModel.InformationSite who) site,
      SourceDecisionRealization setup timeouts leaks bounds horizon scheduler source site →
      ∀ h : setup.intendedModel.InformationHistory who source.1,
        ∃ k : (N).InformationHistory who site.1,
          intendedHistory? setup timeouts leaks k.1.state = some h.1)
    (weight : (N).ActionCoordinate → ℝ)
    (run : (E).History → (E).History → ℝ)
    (actions : weight = (N).actionWeights native.strategy)
    (realizes : ∀ h k, run h k =
      (((menu).runFrom Initial horizon scheduler native.strategy h) k).toReal) :
    OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler intended native ↔
      (∀ {i} (source : setup.intendedModel.InformationSite i) site,
        SourceDecisionRealization setup timeouts leaks bounds horizon scheduler source site →
        ∀ c, weight ⟨i, site, c⟩ =
          ((honestChoice setup timeouts leaks bounds Initial horizon scheduler intended i site.1) c
            ).toReal) ∧
      (∀ {i} (source : setup.intendedModel.InformationSite i) (site : (N).InformationSite i),
        source.1 = projectView setup timeouts leaks i site.1 →
        forcedAgent (timeouts := timeouts) (menu) Initial horizon scheduler i site.1 →
        (pendingEvent setup timeouts leaks i site.1).isSome = true →
        let read := fun choice : (N).Choice i site.1 =>
          choice.1.bind (spoken setup timeouts leaks)
        ∃ now : PMF Bool,
          (FirstActivation setup timeouts leaks i site.1 → now = PMF.pure true) ∧
          ∀ c, fiberWeight read (fun c => weight ⟨i, site, c⟩) (read c) =
            ((now.bind fun speaks => if speaks then
              (intended.strategy i source.1).map Subtype.val else PMF.pure none) (read c)).toReal) ∧
      (∀ {i} (source : setup.intendedModel.InformationSite i) (site : (N).InformationSite i),
        source.1 = projectView setup timeouts leaks i site.1 →
        forcedAgent (timeouts := timeouts) (menu) Initial horizon scheduler i site.1 →
        (pendingEvent setup timeouts leaks i site.1).isSome = true →
        let read := fun h : (N).InformationHistory i site.1 =>
          intendedHistory? setup timeouts leaks h.1.state
        ∀ h, fiberWeight read (fun k => (N).beliefWeights native ⟨i, site, k⟩) (read h) =
          (((intended.belief i source).map (fun k => some k.1)) (read h)).toReal) ∧
      ∀ b : Boundary, let read := fun h : (E).History => sourceReadout setup timeouts leaks h.state
        ∀ h, fiberWeight read (run b.start) (read h) =
          ((sourceContinuation setup (setup.intendedOpeningProfile intended.strategy) b.rank
            b.anchor.application.config) (read h)).toReal := by
  subst weight
  have eqRun : run = fun h k => (((menu).runFrom Initial horizon scheduler native.strategy h) k
      ).toReal := funext fun h => funext (realizes h)
  subst run
  constructor
  · intro fidelity
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i source site selected c
      exact congrArg (fun law : PMF ((N).Choice i site.1) => (law c).toReal)
        (fidelity.strategy source site selected)
    · intro i source site projected forced active
      obtain ⟨event, pending⟩ := Option.isSome_iff_exists.mp active
      obtain ⟨now, first, law⟩ := fidelity.speech source site projected forced pending
      exact ⟨now, first, (map_eq_iff_fiberWeight ..).mp law⟩
    · intro i source site projected forced active
      obtain ⟨event, pending⟩ := Option.isSome_iff_exists.mp active
      exact (map_eq_iff_fiberWeight ..).mp (fidelity.belief source site projected forced pending)
    · intro b
      dsimp only
      intro h
      exact (map_eq_iff_fiberWeight ..).mp
        (fidelity.continuation b.rank b.start b.anchor b.state b.reached b.point
          b.decoded b.intended)
        h
  · rintro ⟨policy, speech, posterior, continuation⟩
    refine ⟨?_, ?_, ?_, ?_, covered, replayed⟩
    · intro i source site selected
      ext c
      exact (ENNReal.toReal_eq_toReal_iff' ((native.strategy i site.1).apply_ne_top c)
        ((honestChoice setup timeouts leaks bounds Initial horizon scheduler intended i site.1
          ).apply_ne_top c)).mp
        (policy source site selected c)
    · intro i source site projected forced event pending
      obtain ⟨now, first, law⟩ := speech source site projected forced
        (Option.isSome_iff_exists.mpr ⟨event, pending⟩)
      exact ⟨now, first, (map_eq_iff_fiberWeight ..).mpr law⟩
    · intro i source site projected forced event pending
      apply (map_eq_iff_fiberWeight ..).mpr
      exact posterior source site projected forced (Option.isSome_iff_exists.mpr ⟨event, pending⟩)
    · intro r h anchor state reached point decoded valid
      let b : Boundary := ⟨h, ⟨r, Nat.lt_succ_of_le reached.ordered.1⟩, anchor, point,
        state, reached, decoded, valid⟩
      apply (map_eq_iff_fiberWeight ..).mpr
      exact continuation b

end Vegas
