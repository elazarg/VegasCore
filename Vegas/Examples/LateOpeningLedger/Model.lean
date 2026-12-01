module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.SourceContinuation
public import Vegas.Game.OnePacket.History.Extension
public import Vegas.Game.RevealServicePayoffs
public import GameTheory.Analysis.Protocol.SequentialExistence

@[expose] public section

/-! # A public late-opening builder for the three-instruction game -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger

open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  GameTheory.Enforcement LateOpeningRuntimeSource

abbrev Chance := Set.Icc (0 : ℝ) 1

def deadlines : EventTimeouts nativeGraph :=
  ⟨fun event => if event = bobRevealEvent then 4 else 3⟩

/-- The receiver can inspect the pool between the two late opportunities. -/
def leaks : MessageNetwork.ObservationRule Player (WitnessedPacket nativeGraph) :=
  fun who context => PMF.pure <| if who = bob ∧ context.clock = 1 then
    (context.pending.map Message.id).toFinset else ∅

abbrev app := (reactiveApplication deadlines) leaks
abbrev initial := Vegas.initialDistribution setup

def includeLatest (who : Player) (view : app.EnvironmentView) : app.Command :=
  match view.network.pending.reverse.find? (fun message => message.sender == who) with
  | none => .wait
  | some message => .include message.id

/-- The only random command decides whether to include Alice's late packet.
All decisions read the public calendar or the public pool. -/
def command (q : Chance) (slot : Nat) (view : app.EnvironmentView) : PMF app.Command :=
  match slot with
  | 0 | 3 | 7 => PMF.pure (.activate alice)
  | 1 => PMF.pure (includeLatest alice view)
  | 4 | 11 | 19 => PMF.pure (.activate bob)
  | 5 | 12 | 20 => PMF.pure (includeLatest bob view)
  | 8 => mix q.1 q.2.1 q.2.2 (PMF.pure (includeLatest alice view)) (PMF.pure .wait)
  | 10 => PMF.pure (.application (.expire aliceEvent))
  | 13 => PMF.pure (if bobBindEvent ∈ view.application.observation.completionOrder
      then .activate bob else .wait)
  | 14 => PMF.pure (if bobBindEvent ∈ view.application.observation.completionOrder
      then includeLatest bob view else .wait)
  | 18 => PMF.pure (.application (.expire bobBindEvent))
  | 25 => PMF.pure (.application (.expire bobRevealEvent))
  | 2 | 6 | 9 | 15 | 16 | 17 | 21 | 22 | 23 | 24 => PMF.pure (.application .advanceClock)
  | _ => PMF.pure .wait

def scheduler (q : Chance) : app.Scheduler := fun past view => command q past.length view

abbrev horizon := 26

instance : leaks.FiniteSupport where
  support_finite _ _ := by simp [leaks]

instance (q : Chance) : app.FiniteNature initial (scheduler q) where
  toFiniteEnvironment := inferInstance
  initial_finite := serviceInitialDistribution_support_finite setup setup.informationDependencies
  scheduler_finite past view := by
    change (command q past.length view).support.Finite
    unfold command
    split <;> try simp only [PMF.support_pure, Set.finite_singleton]
    exact ((Set.finite_singleton _).union (Set.finite_singleton _)).subset fun x h => by
      simpa only [PMF.support_pure] using support_mix_subset _ _ _ _ _ h

def bounds : MessageBounds nativeGraph where
  candidateCount := horizon
  values := (Finset.univ.image fun bit : Bool => (⟨.bool, bit⟩ : Raw simpleExpr)) ∪
    (Finset.univ.image fun label : Fin 3 => (⟨.range 0 2, labelValue label⟩ : Raw simpleExpr)) ∪
    (Finset.univ.image fun ans : Fin 6 => (⟨.range 0 5, answerValue ans⟩ : Raw simpleExpr))

abbrev menu := bounds.rawMenu deadlines leaks

/-- The public failure record feeds the ordinary source forfeit. A perfect count audit
charges forbidden traffic separately; a lawful omitted opening incurs only the forfeit. -/
def payoff (reward forfeit : ℝ) (deposit : Player → ℝ) (state : app.ProtocolState) (who : Player) :=
  TerminalAudit.utility
    (baseUtility setup deadlines leaks (fun config =>
      forfeitUtility program forfeit (grossUtility reward)
        (setup.parameterOutcome parameter config)))
    app.stateTraffic ((countAudit deadlines) leaks (fun actual => PMF.pure actual)) deposit
    state who

theorem equilibrium_exists (q : Chance) (reward forfeit : ℝ) (deposit : Player → ℝ) :
    ∃ assessment : (menu.information initial horizon (scheduler q)).BehavioralAssessment,
      assessment.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
        (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
        (fun who h => payoff reward forfeit deposit h.state who) :=
  (menu.information initial horizon (scheduler q)).exists_sequentialEquilibrium
    (menu.decisionRecall initial horizon (scheduler q)) (fun _ _ => Classical.arbitrary _) _
    (menu.bounded initial horizon (scheduler q)).wellFoundedHistories

end Vegas.Examples.LateOpeningLedger
