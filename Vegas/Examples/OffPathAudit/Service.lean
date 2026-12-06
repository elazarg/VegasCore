module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OffPathAudit.Game
public import Vegas.Game.ClientFunding
public import Vegas.Pending.ServiceRosterAsync
public import Vegas.Pending.ThinnedCountCollection
public import Vegas.Expr.Simple

@[expose] public section

/-! # A deterministic source and a two-pass service for a hidden audit game -/

noncomputable section

namespace Vegas.Examples.OffPathAudit

open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
open Player

def program : SourceProgram Player simpleExpr [] ∅ :=
  .sample (payload := .bool) 0 (by decide) (.weighted (RationalDistribution.pure false)) (.ret [])

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := []
  namesNodup := by decide
  initialDistribution := PMF.pure (Env.empty _)
  obligations := ∅
  program := program
  accounts := rfl
  exitTransfers := fun _ => 0

theorem intended_menu (who : Player) (info : setup.intendedModel.InfoState who)
    (a : Option (OwnAction Player simpleExpr)) :
    a ∈ setup.intendedModel.menu who info ↔ a = none := by
  change a ∈ setup.intendedMenu who info ↔ _
  cases info with
  | none => rfl
  | some view =>
    change ProtocolView.intendedMenu who program view a ↔ _
    rcases view with v | v <;> cases a <;> simp [ProtocolView.intendedMenu, ProtocolView.actor,
      program]

/-- The same one-entry rational row at every source information state. -/
def sourceRow (who : Player) (info : setup.intendedModel.InfoState who) :
    RationalDistribution (setup.intendedModel.Choice who info) :=
  .pure ⟨none, (intended_menu who info none).mpr rfl⟩

theorem no_source_site (who : Player) (site : setup.intendedModel.InformationSite who) :
    False := by
  obtain ⟨_, _, a, member⟩ := site.property
  exact Option.some_ne_none a ((intended_menu who site.val _).mp member)

def assessment : setup.intendedModel.BehavioralAssessment where
  strategy who info := (sourceRow who info).denote
  belief who site := (no_source_site who site).elim

theorem source_equilibrium :
    setup.IntendedSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) assessment := by
  constructor
  · intro who site; exact (no_source_site who site).elim
  · apply InformationModel.BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
    · intro who site; exact (no_source_site who site).elim
    · intro who site; exact (no_source_site who site).elim

abbrev graph := setup.informationGraph
abbrev deadlines := rosterTimeouts setup.dataflowGraph
def event : graph.EventId := ⟨0, by decide⟩
def order : List Player := [first, second, productCheck, equalityCheck]
def roster (_ : graph.EventId) := order ++ order
def bounds : MessageBounds graph := ⟨1, ∅⟩

def marker (who : Player) : Payload graph := .commitment event (who, .prepared 0)

def isMarker (who : Player) : Payload graph → Bool
  | .commitment e (owner, .prepared serial) => decide (e = event ∧ owner = who ∧ serial = 0)
  | _ => false

theorem isMarker_iff (who : Player) (packet : Payload graph) : isMarker who packet ↔
    packet = marker who := by
  cases packet with
  | commitment e handle =>
    rcases handle with ⟨owner, initial | serial⟩ <;> simp [marker, isMarker]
  | opening | malformed => simp [marker, isMarker]

/-- Reveal only the four first-pass markers, and only when all four were sent.
The fifth command's entry snapshot fixes the test throughout the second pass. -/
def announcement (ctx : MessageNetwork.ObservationContext Player (WitnessedPacket graph)) :
    Finset (MessageId Player) :=
  if 4 ≤ ctx.history.length ∧ (ctx.history[4]?.map Prod.snd).getD ctx.inputs.length = 4 ∧
      (ctx.inputs.take 4).map (fun m => if isMarker m.sender m.payload.call then
        some m.sender else none) = order.map some then
    (order.map fun i => (i, 0)).toFinset else ∅

def leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph) :=
  fun _ ctx => PMF.pure (announcement ctx)

instance : leaks.FiniteSupport := ⟨fun _ _ => by simp [leaks]⟩

abbrev app := application setup deadlines leaks
abbrev network : (NetworkPolicy deadlines) leaks := fun _ _ => PMF.pure .wait
abbrev horizon := (rosterPlan setup.dataflowGraph roster).length
def builder : app.Scheduler := rosterScheduler setup.dataflowGraph leaks roster network

theorem contract : AsyncContract deadlines leaks (initialDistribution setup) horizon builder
    (fun e => e.val) (fun _ => 0) := by
  have cover : ActorOpportunities setup.dataflowGraph roster := by
    intro e who owned
    fin_cases e; cases owned
  have result := rosterScheduler_asyncContract setup.dataflowGraph
    (setup.initialDistribution.map setup.eventInputs) leaks roster network cover
  simpa only [builder, rosterInitialDistribution, initialDistribution, serviceInitialDistribution,
    PMF.map_comp, Function.comp_def] using result

theorem state_eq (a b : State simpleExpr setup.context) : a = b := by
  funext _ _ cell
  cases cell

def specification (service : EvidenceReportService (CountEvidence graph))
    (obs del : Player → ℝ) (hobs : ∀ i, 0 ≤ obs i) (hdel : ∀ i, 0 ≤ del i)
    (covered : CountEvidenceCoverage service obs del) :
    ClientSpec setup deadlines leaks bounds horizon builder
      (fun _ => ()) (fun _ _ => 0) (fun _ => 0) := by
  haveI : Fact (setup.initialDistribution.map setup.eventInputs).support.Finite :=
    ⟨by change ((PMF.pure _).map _).support.Finite; simp⟩
  refine {
    finiteNature := ?_, wellFormed := ?_, prior := ?_, delay := fun e => e.val,
    bound := fun _ => 0, opportunity := contract.opportunity, inclusion := contract.inclusion,
    completes := contract.completes, timely := rosterScheduler_asyncTimely setup.dataflowGraph,
    exitBelow := fun _ _ _ _ => le_rfl, outputValues := ?_, inputValues := ?_, capacity := ?_,
    evidenceService := service, observationRate := obs, deliveryRate := del,
    delivery_nonnegative := hdel, coverage := covered, deposit := fun _ => 1,
    deposit_nonnegative := fun _ => zero_le_one, funded := ?_ }
  · have inst := rosterScheduler_finiteNature setup.dataflowGraph
      (setup.initialDistribution.map setup.eventInputs) leaks roster network
    simpa only [builder, rosterInitialDistribution, initialDistribution, serviceInitialDistribution,
      PMF.map_comp, Function.comp_def] using inst
  · constructor
    · intro _ _ _ _ _ cell; cases cell
    · intro _ _ _ _; trivial
  · apply SequentialPriorCondition.independent (fun _ => ())
    · intro who a b _
      rw [state_eq (splice who a b) a, state_eq (splice who b a) b]
    · intro _ _ _; rfl
  · intro e; fin_cases e; trivial
  · intro input; exact Fin.elim0 input
  · intro who; cases who <;> decide
  · intro h k i
    have le := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := setup) (timeouts := deadlines) (parameter := fun _ => ())
      (utility := fun _ _ => 0) (excludedPayoff := fun _ => 0) (leaks := leaks)
      (fun _ => 0) (fun _ => 0) (fun _ _ => ⟨le_rfl, le_rfl⟩) h.1.state k.1.state i
    simp only [max_self, min_self, sub_self] at le
    simpa using le.trans (mul_nonneg (hobs i) (hdel i))

end Vegas.Examples.OffPathAudit
