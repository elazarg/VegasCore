module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Nash.Payouts
public import VegasExamples.ProgramPayouts.Ledger

@[expose] public section

/-! # Disqualification transfers override an unconditional payout instruction -/

noncomputable section

namespace VegasTests.PayoutDisqualifications

open Vegas Vegas.SourceProgram Vegas.Ledger Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability
open Vegas.Examples.ProgramPayouts

def guard : SourceGuard simpleExpr [] Player.alice 0 .bool :=
  .single {
    schema := []
    schemaNames := by decide
    subjectFresh := by simp
    code := .constBool true
    reads := fun h => nomatch h }

def cashProgram : SourceProgram Player simpleExpr [] ∅ :=
  .commit 0 .alice (by decide) guard <|
  .reveal 1 .alice 0 (by decide) .here (by decide) <|
  .ret [(.alice, .constInt 5)]

abbrev cashSetup (disqualifiedPayoff : Int) : Setup (Player := Player) (L := simpleExpr) :=
  { setup 5 with program := cashProgram, disqualificationTransfers := fun _ => disqualifiedPayoff }

abbrev cashLeaks (disqualifiedPayoff : Int) :
    MessageNetwork.LeakRule Player
      (EnvelopeContent (cashSetup disqualifiedPayoff).programOrderGraph) :=
  fun _ _ => PMF.pure ∅

abbrev cashBounds (disqualifiedPayoff : Int) : MessageBounds
    (cashSetup disqualifiedPayoff).programOrderGraph where
  candidateCount := 2
  values := Vegas.Examples.ProgramPayoutsLedger.rawValues

abbrev cashRoster (disqualifiedPayoff : Int) : RosterSetup Player simpleExpr where
  setup := cashSetup disqualifiedPayoff
  leaks := cashLeaks disqualifiedPayoff
  bounds := cashBounds disqualifiedPayoff
  rosters := fun _ => [.alice]
  network := (idleNetwork (rankDeadlines (cashSetup disqualifiedPayoff)))
    (cashLeaks disqualifiedPayoff)
  values := Vegas.Examples.ProgramPayoutsLedger.binding_values_covered 5
  initialValues := by
    intro state supported
    obtain ⟨initial, _, rfl⟩ := mem_ledgerInitialDistribution.mp supported
    intro candidate raw opened
    rcases candidate with ⟨owner, slot⟩
    rw [Ledger.State.initial_candidate] at opened
    cases slot with
    | initial input => exact Fin.elim0 input
    | prepared serial => cases opened
  capacity := by change 2 ≤ 2; decide
  opportunities := by
    intro event owner _
    cases owner
    exact List.mem_singleton_self Player.alice
  initialFinite := ⟨by
    change (PMF.pure initial).support.Finite
    rw [PMF.support_pure]
    exact Set.finite_singleton initial⟩
  leaksFinite := ⟨fun _ _ => by
    rw [PMF.support_pure]
    exact Set.finite_singleton ∅⟩

abbrev cashLedger (disqualifiedPayoff : Int) := (cashRoster disqualifiedPayoff).toAsync

def profile (binding : Option (PublicationResult Bool)) (attempt : Bool) :
    BehavioralProfile cashProgram
  | .alice => (fun _ _ _ => PMF.pure binding, (fun _ _ _ => PMF.pure attempt, PUnit.unit))

def finished (binding : Option (PublicationResult Bool)) (attempt : Bool) :
    Config Player simpleExpr cashProgram.terminalCtx :=
  revealSuccessor 1 .here (commitSuccessor 0 guard (Config.initial initial) binding) attempt

private theorem run_profile (binding : Option (PublicationResult Bool)) (attempt : Bool) :
    cashProgram.run (profile binding attempt) initial = PMF.pure (finished binding attempt) := by
  change (PMF.pure binding).bind _ = _
  rw [PMF.pure_bind]
  cases binding with
  | none =>
      change (PMF.pure false).bind _ = _
      rw [PMF.pure_bind]
      cases attempt <;> rfl
  | some result =>
      change (PMF.pure attempt).bind _ = _
      rw [PMF.pure_bind]
      rfl

def admission : AdmissionRules cashProgram :=
  AdmissionRules.full cashProgram

theorem permitted (binding : Option (PublicationResult Bool)) (attempt : Bool)
    (who : Player) : (profile binding attempt who).Admitted cashProgram admission := by
  cases who
  constructor
  · intro _ _ _ choice _
    cases choice with
    | none => trivial
    | some result => cases result <;> trivial
  · trivial

def auditSample (disqualifiedPayoff : Int)
    (_actual : List (SettledEvidence (cashSetup disqualifiedPayoff)
    (cashSetup disqualifiedPayoff).programOrderDependencies)) : PMF
      (List (SettledEvidence (cashSetup disqualifiedPayoff)
      (cashSetup disqualifiedPayoff).programOrderDependencies)) :=
      PMF.pure []

private theorem authentic (disqualifiedPayoff : Int) :
    ∀ actual observed, observed ∈ (auditSample disqualifiedPayoff actual).support → observed ⊆
    actual := by
  intro actual observed supported
  have same := (PMF.mem_support_pure_iff _ _).mp supported
  subst observed
  exact List.nil_subset actual

private theorem omission_disqualified : Player.alice ∈ (finished none false).disqualified := by
  decide

private theorem success_not_disqualified :
    Player.alice ∉ (finished (some (.success true)) true).disqualified := by
  decide

private theorem omission_transfers (disqualifiedPayoff : Int) :
    (cashSetup disqualifiedPayoff).transfers (cashProgram.publicOutcome (finished none false))
    .alice = (disqualifiedPayoff : ℝ) := by
  change (if Player.alice ∈ (finished none false).disqualified then (disqualifiedPayoff : ℝ)
    else cashProgram.publicTransfers (cashProgram.publicOutcome (finished none false)) .alice) = _
  exact ite_eq_left omission_disqualified

private theorem literal_transfers (outcome : PublicOutcome cashProgram) :
    cashProgram.publicTransfers outcome .alice = 5 := by
  change ((transferAmount [(Player.alice, 5)] Player.alice : Int) : ℝ) = 5
  norm_num [transferAmount]

def omissionSource (disqualifiedPayoff : Int) :
    Profile ((cashSetup disqualifiedPayoff).disqualificationModel admission).behavioralSignature :=
  (cashSetup disqualifiedPayoff).encodeBehavioralProfile admission (profile none false)
    (permitted none false)

/-- The source omission is a real execution, whose instruction still evaluates to five. -/
example : (cashSetup 0).program.publicTransfers
    (cashProgram.publicOutcome (finished none false)) .alice = 5 :=
  literal_transfers _

/-- Omission pays the disqualification transfer, not the unconditional instruction. -/
example (disqualifiedPayoff : Int) : (cashSetup disqualifiedPayoff).transfers
    (cashProgram.publicOutcome (finished none false)) .alice = (disqualifiedPayoff : ℝ) :=
  omission_transfers disqualifiedPayoff

/-- The parameterized monetary source utility includes the disqualification transfer of six units.
-/
example : (cashSetup 6).parameterPayoutUtility
    (fun (_ : Unit × PublicOutcome cashProgram) (_ : Player) => 0)
    ((), cashProgram.publicOutcome (finished none false)) .alice = 6 := by
  rw [Setup.parameterPayoutUtility_eq, zero_add]
  exact omission_transfers 6

/-- Actual compiled graph receipts pay six on omission even though `ret` pays five. -/
example :
    (((cashSetup 6).eventGame (cashSetup 6).programOrderGraph.canonicalScheduler).play
        (compileEventProfile cashProgram (profile none false))).map
        (fun outcome => (cashSetup 6).eventTransfers outcome .alice) = PMF.pure 6 := by
  simp_rw [Setup.eventTransfers_eq_transfers]
  change (((cashSetup 6).programOrderGraph.canonicalGame
      ((cashSetup 6).initialDistribution.map (cashSetup 6).eventInputs)).play
        (compileEventProfile cashProgram (profile none false))).map
      ((fun terminal => (cashSetup 6).transfers (cashProgram.publicOutcome terminal) .alice) ∘
        terminalConfig cashProgram) = _
  rw [← PMF.map_comp]
  erw [canonical_setup_distribution (cashSetup 6) (profile none false)]
  change ((PMF.pure initial).bind _).map _ = _
  erw [PMF.pure_bind, run_profile, PMF.pure_map]
  exact congrArg PMF.pure (omission_transfers 6)

/-- The same contract retains the ordinary five-unit receipt on successful play. -/
example : (cashSetup 0).transfers
    (cashProgram.publicOutcome (finished (some (.success true)) true)) .alice = 5 := by
  change (if Player.alice ∈ (finished (some (.success true)) true).disqualified
    then ((0 : Int) : ℝ) else cashProgram.publicTransfers
      (cashProgram.publicOutcome (finished (some (.success true)) true)) .alice) = 5
  rw [ite_eq_right success_not_disqualified]
  exact literal_transfers _

/-- The ordinary compiler realizes that exact disqualification transfer on the actual bounded
ledger. -/
example (disqualifiedPayoff : Int) :
    ((((cashLedger disqualifiedPayoff).rawMenu.information (ledgerInitialDistribution
      (cashSetup disqualifiedPayoff) (cashSetup
      disqualifiedPayoff).programOrderDependencies)
        (cashLedger disqualifiedPayoff).horizon
        (cashLedger disqualifiedPayoff).builder).runBehavioral
      ((cashLedger disqualifiedPayoff).clientProfile admission
        (cashLedger disqualifiedPayoff).rawMenu (firstTurnTiming (turns := 1))
        (omissionSource disqualifiedPayoff))
      (2 * (cashLedger disqualifiedPayoff).horizon + 1)).bind fun final =>
        ((cashLedger disqualifiedPayoff).payoutSettlement (auditSample disqualifiedPayoff)
          (fun _ => 0) final.state).map (fun receipts => receipts .alice)) = PMF.pure
          (disqualifiedPayoff : ℝ) := by
  have law := (cashLedger
    disqualifiedPayoff).payout_firstTurnClientProfile_settlement_distribution_eq admission
    (auditSample disqualifiedPayoff) (authentic disqualifiedPayoff)
    (fun _ => 0) 1 (omissionSource disqualifiedPayoff)
  have cash := congrArg (PMF.map (fun realized => realized.2 Player.alice)) law
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at cash
  erw [cash]
  unfold omissionSource
  erw [(cashSetup disqualifiedPayoff).decodeBehavioralProfile_encodeBehavioralProfile admission
    (profile none false) (permitted none false)]
  change ((PMF.pure initial).bind _).map _ = _
  erw [PMF.pure_bind, run_profile, PMF.pure_map]
  congr 1

end VegasTests.PayoutDisqualifications
