module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.FiniteClientFidelity
public import Vegas.Game.ClientContinuation
public import Vegas.Game.OnePacket.Raw.RawCoverage

@[expose] public section

/-! # Constructing a client compilation from finite assessment and readout constraints -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability GameTheory.Enforcement
  Interaction EventGraphRuntime

variable {P : Type} [DecidableEq P] [Fintype P] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := P) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule P (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "one" => bounds.onePacketMenu timeouts leaks
local notation "eff" => bounds.menu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds Initial horizon scheduler
local notation "R" => ReactiveApplication.ResponseMenu.information (raw) Initial horizon scheduler
local notation "F" => ReactiveApplication.ResponseMenu.information (eff) Initial horizon scheduler
local notation "RP" => ReactiveApplication.ResponseMenu.protocol (raw) Initial horizon scheduler
local notation "embed" => bounds.onePacketRestriction timeouts leaks Initial horizon scheduler
local notation "norm" => (reactiveNormalization timeouts) leaks
local notation "stable" => bounds.rawMenu_recall timeouts leaks

/-- Reconstruct the canonical raw strategy at *all* observations from the effective
strategy. Only the raw belief rows are independently selected by the solver. -/
def canonicalClientAssessment (effective : (F).BehavioralAssessment)
    (belief : ∀ i (s : (R).InformationSite i), PMF ((R).InformationHistory i s.1)) :
    (R).BehavioralAssessment :=
  ⟨fun i => bounds.canonicalRawPolicy timeouts leaks Initial horizon scheduler i
    (effective.strategy i), belief⟩

open Classical in
/-- The raw row of the reconstructed assessment is the finite pushforward used
by the solver, at every genuine decision site, including off-path sites. -/
theorem canonicalClientAssessment_actionWeight
    [∀ i (s : (F).InformationSite i), Fintype ((F).Choice i s.1)]
    (effective : (F).BehavioralAssessment)
    (belief : ∀ i (s : (R).InformationSite i), PMF ((R).InformationHistory i s.1))
    (i : P) (s : (R).InformationSite i) (c : (R).Choice i s.1) :
    let observed := (norm).site (raw) (stable) Initial horizon scheduler i s
    let canonical := (norm).canonicalChoice (raw) (stable) (bounds.rawMenu_closed timeouts leaks)
      Initial horizon scheduler i s.1
    (R).actionWeights (canonicalClientAssessment effective belief).strategy ⟨i, s, c⟩ =
      fiberWeight (A := (F).Choice i observed.1) canonical
        (fun a => (F).actionWeights effective.strategy ⟨i, observed, a⟩) c := by
  let observed := (norm).site (raw) (stable) Initial horizon scheduler i s
  exact (fiberWeight_eq (A := (F).Choice i observed.1) (effective.strategy i observed.1)
    ((norm).canonicalChoice (raw) (stable) (bounds.rawMenu_closed timeouts leaks)
      Initial horizon scheduler i s.1) c).symm

open Classical in
/-- The three independent families of finite linear equations for an assessment
extension with a specified effective witness. The canonical raw action rows are
pushforwards of the effective rows by the canonical choice map. -/
theorem extendsOnePacket_of_fiberWeights
    [∀ i (s : (N).InformationSite i), Fintype ((N).Choice i s.1)]
    [∀ i (s : (N).InformationSite i), Fintype ((N).InformationHistory i s.1)]
    [∀ i (s : (R).InformationSite i), Fintype ((R).InformationHistory i s.1)]
    (native : (N).BehavioralAssessment) (effective : (F).BehavioralAssessment)
    (belief : ∀ i (s : (R).InformationSite i), PMF ((R).InformationHistory i s.1))
    (choices : ∀ i (s : (N).InformationSite i) c,
      fiberWeight ((embed).choice i s.1) (fun a => (N).actionWeights native.strategy ⟨i, s, a⟩)
        ((embed).choice i s.1 c) =
          (F).actionWeights effective.strategy ⟨i, (embed).site i s, (embed).choice i s.1 c⟩)
    (retained : ∀ i (s : (N).InformationSite i) h,
      fiberWeight ((embed).informationHistory i s) (fun k => (N).beliefWeights native ⟨i, s, k⟩)
        ((embed).informationHistory i s h) =
          (F).beliefWeights effective ⟨i, (embed).site i s, (embed).informationHistory i s h⟩)
    (projected : ∀ i (s : (R).InformationSite i),
      let read := (norm).informationHistory (raw) (stable) Initial horizon scheduler i s.1
      ∀ h, fiberWeight read (fun k => ((belief i s) k).toReal) (read h) =
        (F).beliefWeights effective ⟨i, (norm).site (raw) (stable) Initial horizon scheduler i s,
          read h⟩) :
    bounds.ExtendsOnePacketAssessment timeouts leaks Initial horizon scheduler native
      (canonicalClientAssessment effective belief) := by
  refine ⟨effective, fun i s => ((map_eq_iff_fiberWeight ..).mpr (choices i s)).symm,
    fun i s => ((map_eq_iff_fiberWeight ..).mpr (retained i s)).symm, rfl, ?_⟩
  exact fun i s => (map_eq_iff_fiberWeight ..).mpr (projected i s)

variable {Param : Type} {parameter : State L setup.context → Param}
  {utility : Param × PublicOutcome setup.program → P → ℝ} {exit : P → ℝ}
  (spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exit)

local notation "base" => exclusionBase setup timeouts parameter utility exit leaks
local notation "audit" => (countAudit timeouts) leaks spec.game.evidenceService.sample

open Classical in
/-- Two finite root tests complete the certificate. Every endpoint carrying defaults
or a positive-probability charge must have zero reach. The clean endpoints then
have deterministic settlement, so their joint readout is a finite pushforward. -/
def ClientCompilation.ofFiniteReadout [Fintype (RP).History]
    (source : setup.intendedModel.BehavioralAssessment)
    (native : (N).BehavioralAssessment) (target : (R).BehavioralAssessment)
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      source native)
    (extension : bounds.ExtendsOnePacketAssessment timeouts leaks Initial horizon scheduler
      native target)
    (nativeSE : native.IsSequentialEquilibrium
      ((one).decisionInformationAntichain Initial horizon scheduler)
      ((one).bounded Initial horizon scheduler).wellFoundedHistories (fun i h => base h.state i))
    (rawSE : target.IsSequentialEquilibrium ((raw).decisionInformationAntichain Initial horizon
      scheduler) ((raw).bounded Initial horizon scheduler).wellFoundedHistories
      (fun i h => spec.game.payoff i h.state))
    (mass : (RP).History → ℝ)
    (represented : ∀ h, mass h = (((raw).run Initial horizon scheduler target.strategy) h).toReal)
    (clean : ∀ h, 0 < mass h →
      (∀ c, h.state = some c → c.execution.application.config.defaulted = ∅) ∧
      ∀ i, TerminalAudit.charge (app).stateTraffic (audit) h.state i = 0)
    (outcome : let read := fun h : (RP).History =>
        (sourceReadout setup timeouts leaks h.state, base h.state)
      ∀ h, fiberWeight read mass (read h) =
        (((setup.intendedModel.runBehavioral source.strategy (instructionCount setup.program + 1)
          ).map (intendedReadoutExclusion setup parameter utility exit)) (read h)).toReal) :
    ClientCompilation spec source := by
  let refn : ClientAssessmentRefinement setup timeouts leaks bounds horizon scheduler
      source target :=
    ⟨native, fidelity, extension,
      bounds.exists_raw_site_of_onePacket_site timeouts leaks Initial horizon scheduler,
      MessageBounds.ExtendsOnePacketAssessment.runFrom_history_map bounds timeouts leaks Initial
        horizon scheduler extension⟩
  let law := (raw).run Initial horizon scheduler target.strategy
  have positive {h} (hit : h ∈ law.support) : 0 < mass h := by
    rw [represented]; exact pmf_toReal_pos_iff.mpr hit
  refine ⟨target, refn, nativeSE, rawSE, refn.continuation_correct spec,
    fun h hit => (clean h (positive hit)).1, fun h hit => (clean h (positive hit)).2, ?_⟩
  let read := fun h : (RP).History => (sourceReadout setup timeouts leaks h.state, base h.state)
  have push : law.bind (fun h => spec.game.observation h.state) = law.map read := by
    rw [← PMF.bind_pure_comp]
    apply bind_congr_on_support
    intro h hit
    have settled : spec.game.settlement h.state = PMF.pure (base h.state) :=
      TerminalAudit.settlement_clean _ _ _ _ _ (clean h (positive hit)).2
    rw [ClientGame.observation, settled, PMF.pure_map]
    rfl
  apply push.trans
  apply (map_eq_iff_fiberWeight ..).mpr
  have same : mass = fun h => (law h).toReal := funext represented
  exact same ▸ outcome

end Vegas
