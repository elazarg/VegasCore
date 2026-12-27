module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Game
public import Vegas.Game.Client.Funding
public import Vegas.Ledger.Roster.Timely
public import Vegas.Ledger.Audit.ThinnedCollection
public import Vegas.Expr.Simple

@[expose] public section

/-! # A deterministic source and a two-pass ledger for a hidden audit game -/

noncomputable section

namespace Vegas.Examples.OffPathAudit

open SourceProgram Ledger Interaction GameTheory.Protocol GameTheory.Math.Probability
open Player

def program : SourceProgram Player simpleExpr [] ∅ :=
  .sample (payload := .bool) 0 (by decide) (.weighted (RationalDistribution.pure false)) (.ret [])

def setup : Setup (Player := Player) (L := simpleExpr) where
  context := []
  namesNodup := by decide
  initialDistribution := PMF.pure (Env.empty _)
  sealedInputs := ∅
  program := program
  sealedInputs_eq := rfl
  disqualificationTransfers := fun _ => 0

theorem abstract_menu (who : Player) (info : setup.abstractModel.InfoState who)
    (a : Option (OwnAction Player simpleExpr)) :
    a ∈ setup.abstractModel.menu who info ↔ a = none := by
  change a ∈ setup.abstractMenu who info ↔ _
  cases info with
  | none => rfl
  | some view =>
    change ProtocolView.offeredMenu false who program view a ↔ _
    rcases view with v | v <;> cases a <;> simp [ProtocolView.offeredMenu, ProtocolView.offered,
      ProtocolView.actor,
      program]

/-- The same one-entry rational row at every source information state. -/
def sourceRow (who : Player) (info : setup.abstractModel.InfoState who) :
    RationalDistribution (setup.abstractModel.Choice who info) :=
  .pure ⟨none, (abstract_menu who info none).mpr rfl⟩

theorem no_source_site (who : Player) (site : setup.abstractModel.InformationSite who) :
    False := by
  obtain ⟨_, _, a, member⟩ := site.property
  exact Option.some_ne_none a ((abstract_menu who site.val _).mp member)

def assessment : setup.abstractModel.BehavioralAssessment where
  strategy who info := (sourceRow who info).denote
  belief who site := (no_source_site who site).elim

theorem source_equilibrium :
    setup.AbstractSequentialEquilibrium (fun _ => ()) (fun _ _ => 0) assessment := by
  constructor
  · intro who site; exact (no_source_site who site).elim
  · apply InformationModel.BehavioralAssessment.IsSequentiallyConsistent.of_fullyMixed_bayes
    · intro who site; exact (no_source_site who site).elim
    · intro who site; exact (no_source_site who site).elim

abbrev graph := setup.programOrderGraph
abbrev deadlines := rosterDeadlines setup.dataflowGraph
def event : graph.EventId := ⟨0, by decide⟩
def order : List Player := [first, second, productCheck, equalityCheck]
def roster (_ : graph.EventId) := order ++ order
def bounds : MessageBounds graph := ⟨1, ∅⟩

def marker (who : Player) : Packet graph := .commitment event (who, .prepared 0)

def isMarker (who : Player) : Packet graph → Bool
  | .commitment e (owner, .prepared serial) => decide (e = event ∧ owner = who ∧ serial = 0)
  | _ => false

theorem isMarker_iff (who : Player) (packet : Packet graph) : isMarker who packet ↔
    packet = marker who := by
  cases packet with
  | commitment e handle =>
    rcases handle with ⟨owner, initial | serial⟩ <;> simp [marker, isMarker]
  | opening | malformed => simp [marker, isMarker]

/-- Reveal only the four first-pass markers, and only when all four were sent.
The fifth command's entry snapshot fixes the test throughout the second pass. -/
def announcement (ctx : MessageNetwork.ObservationContext Player (EnvelopeContent graph)) :
    Finset (MessageId Player) :=
  if 4 ≤ ctx.history.length ∧ (ctx.history[4]?.map Prod.snd).getD ctx.inputs.length = 4 ∧
      (ctx.inputs.take 4).map (fun m => if isMarker m.sender m.payload.packet then
        some m.sender else none) = order.map some then
    (order.map fun i => (i, 0)).toFinset else ∅

def leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph) :=
  fun _ ctx => PMF.pure (announcement ctx)

instance : leaks.FiniteSupport := ⟨fun _ _ => by simp [leaks]⟩

abbrev app := application setup deadlines leaks
abbrev network : (NetworkPolicy deadlines) leaks := fun _ _ => PMF.pure .wait
abbrev horizon := (rosterPlan setup.dataflowGraph roster).length
def builder : app.Builder := rosterBuilder setup.dataflowGraph leaks roster network

theorem timely : TimelyBuilder deadlines leaks (initialDistribution setup) horizon builder
    (fun e => e.val) (fun _ => 0) := by
  have cover : ActorOpportunities setup.dataflowGraph roster := by
    intro e who owned
    fin_cases e; cases owned
  have result := rosterBuilder_timely setup.dataflowGraph
    (setup.initialDistribution.map setup.eventInputs) leaks roster network cover
  simpa only [builder, rosterInitialDistribution, initialDistribution, ledgerInitialDistribution,
    PMF.map_comp, Function.comp_def] using result

theorem state_eq (a b : State simpleExpr setup.context) : a = b := by
  funext _ _ cell
  cases cell

def specification (collector : EvidenceCollector (CountEvidence graph))
    (obs del : Player → ℝ) (hobs : ∀ i, 0 ≤ obs i) (hdel : ∀ i, 0 ≤ del i)
    (covered : CountEvidenceCoverage collector obs del) :
    ClientSpec setup deadlines leaks bounds horizon builder
      (fun _ => ()) (fun _ _ => 0) (fun _ => 0) := by
  haveI : Fact (setup.initialDistribution.map setup.eventInputs).support.Finite :=
    ⟨by change ((PMF.pure _).map _).support.Finite; simp⟩
  refine {
    finiteNature := ?_, wellFormed := ?_, delay := fun e => e.val,
    bound := fun _ => 0, reaction := timely.reaction, inclusion := timely.inclusion,
    completes := timely.completes, meets := rosterBuilder_meetsDeadlines setup.dataflowGraph,
    disqualifiedPayoff_le := fun _ _ _ _ => le_rfl, outputValues := ?_, capacity := ?_,
      inputValues := ?_,
    game := ⟨collector, fun _ => 1⟩, observationRate := obs, deliveryRate := del,
    delivery_nonnegative := hdel, coverage := covered,
    deposit_nonnegative := fun _ => zero_le_one, funded := ?_ }
  · have inst := rosterBuilder_finiteNature setup.dataflowGraph
      (setup.initialDistribution.map setup.eventInputs) leaks roster network
    simpa only [builder, rosterInitialDistribution, initialDistribution, ledgerInitialDistribution,
      PMF.map_comp, Function.comp_def] using inst
  · constructor
    · intro _ _ _ _ _ cell; cases cell
    · intro _ _ _ _; trivial
  · intro e; fin_cases e; trivial
  · intro who; cases who <;> decide
  · intro h k i
    have le := ClientSpec.basePayoffGap_le_of_readoutBounds
      (setup := setup) (deadlines := deadlines) (parameter := fun _ => ())
      (utility := fun _ _ => 0) (disqualifiedPayoff := fun _ => 0) (leaks := leaks)
      (fun _ => 0) (fun _ => 0) (fun _ _ => ⟨le_rfl, le_rfl⟩) h.1.state k.1.state i
    simp only [max_self, min_self, sub_self] at le
    simpa using le.trans (mul_nonneg (hobs i) (hdel i))
  · intro input; exact Fin.elim0 input

end Vegas.Examples.OffPathAudit
