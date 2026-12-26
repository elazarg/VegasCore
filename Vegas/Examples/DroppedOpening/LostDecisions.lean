module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Ledger
public import Vegas.Game.IntendedEquilibriumExistence

@[expose] public section

/-! # The ledger does not keep Bob's decisions

In the program Bob bets on a good label if Alice has opened, and on a bad one if she has left. Now
let Bob see Alice's late opening while it is pending, and let the scheduler draw whether it is
included. Then Bob believes the same about the label in both cases. If he makes the two bets of the
program, then one of them loses in expectation, and he prefers not to bet. So no sequential
equilibrium of the ledger game keeps the decisions of the program
(`Vegas.Examples.DroppedOpening.not_preserved`).

The ledger meets every condition of `Vegas.offered_onePacket_sequentialEquilibrium_preserved`, and
the private inputs are independent. Only the payoffs break a condition: Bob's bet pays according to
the label of Alice after she has left (`Vegas.Examples.DroppedOpening.not_failedInputsIrrelevant`).
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability LateOpeningRuntimeSource LateOpeningLedger

variable {q : Chance} {h : (ledger q).History} {bit : Bool} {label : Fin 3} {published : Bool}

local notation "D" => delivery leaving deadlines leaks bounds horizon (scheduler q)

/-- The ledger game ends. -/
theorem ledger_ends (q : Chance) : (ledger q).WellFoundedHistories :=
  ((bounds.onePacketMenu deadlines leaks).bounded initial horizon
    (scheduler q)).wellFoundedHistories

instance finiteLedger : Finite (ledger q).History :=
  (bounds.onePacketMenu deadlines leaks).finite_history _ _ _

/-- The sequential equilibria of the ledger game. -/
abbrev LedgerEquilibrium (client : (ledgerInformation q).BehavioralAssessment) : Prop :=
  client.IsSequentialEquilibrium
    ((bounds.onePacketMenu deadlines leaks).decisionInformationAntichain initial horizon
      (scheduler q)) (ledger_ends q) (ledgerPays q)

/-- The client keeps the decisions and beliefs of the assessment of the program. -/
abbrev Keeps (assessment : (setup.offeredModel true).BehavioralAssessment)
    (client : (ledgerInformation q).BehavioralAssessment) : Prop :=
  AssessmentFidelity leaving deadlines leaks bounds horizon (scheduler q)
    (bounds.onePacketMenu deadlines leaks) assessment client

/-- **A client that keeps the decisions of the program bets as in the program.** Bob ends with what
the bet pays, or he fails. -/
theorem client_pays {assessment : (setup.offeredModel true).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) {client : (ledgerInformation q).BehavioralAssessment}
    (keeps : Keeps assessment client) {site : (ledgerInformation q).InformationSite bob}
    (current : h.state = some (betControl bit label published)) (placed : Placed h)
    (here : (ledgerInformation q).infoOf bob h.trace = site.1) {final : (ledger q).History}
    (member : final ∈ ((ledgerInformation q).runBehavioralTerminalFrom (ledger_ends q)
      client.strategy h).support) :
    ledgerPays q bob final = -2 ∨ ledgerPays q bob final = bet label (rightBet published) := by
  have laws := ledger_laws q
  obtain ⟨x, d, acts, _, state, first⟩ := bet_turn current placed
  obtain ⟨running, active, -⟩ := laws.acting acts
  obtain ⟨_, _, _, turn, _⟩ := atTurn_of_turn acts.1 acts.2
  obtain ⟨source, seen, program⟩ := turn.exists_programTurn
  obtain ⟨now, sure, speech⟩ := keeps.speech source site (here ▸ program)
  rw [sure (here ▸ first), PMF.pure_bind, ite_eq_left rfl] at speech
  have seen : source.1 = setup.protocolObserve bob (betState bit label published) :=
    (seen.trans (setup.offered_info bob x.trace)).trans (congrArg _ state)
  have speaks : ∀ info, info = site.1 → ∀ choice ∈ (client.strategy bob info).support,
      choice.1.bind (spoken setup deadlines leaks) =
        some (.commit bob 3 (.range 0 5) (some (.success (rightBet published)))) := by
    rintro _ rfl choice chosen
    have said := (PMF.mem_support_map_iff (fun choice : (ledgerInformation q).Choice bob site.1 =>
      choice.1.bind (spoken setup deadlines leaks)) _ _).mpr ⟨choice, chosen, rfl⟩
    rw [speech] at said
    obtain ⟨move, moved, same⟩ := (PMF.mem_support_map_iff _ _ _).mp said
    rw [← same, bob_bets equilibrium seen moved]
    rfl
  rw [(ledgerInformation q).runBehavioralTerminalFrom_eq_bind_runBehavioralFrom (ledger_ends q) _ 1,
    laws.step_of_active _ running active] at member
  obtain ⟨later, reached, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
  obtain ⟨choice, chosen, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨betting, settled⟩ := settles_of_bet current placed (speaks _ here choice chosen) reached
  exact settled.paid betting member

/-- The program of the players if Bob does not bet. -/
def passing : (who : Player) → (setup.offeredModel true).BehavioralPolicy who :=
  Function.update (fun who info => PMF.pure (Setup.omission who info)) bob
    (betPlan (answerValue 0))

variable (q) in
/-- Every player follows the rules and sends its packet at the first opportunity. -/
def punctual (who : Player) : (ledgerInformation q).BehavioralPolicy who :=
  (D).carry passing (fun key => PMF.pure ((D).prompt key)) who

/-- After Alice's event it does not matter what she does. -/
private theorem run_punctual (betting : Betting h)
    (profile : (who : Player) → (ledgerInformation q).BehavioralPolicy who) :
    (ledgerInformation q).runBehavioralTerminalFrom (ledger_ends q)
        (Function.update profile bob (punctual q bob)) h =
      (ledgerInformation q).runBehavioralTerminalFrom (ledger_ends q) (punctual q) h := by
  refine (ledgerInformation q).runBehavioralTerminalFrom_congr (ledger_ends q) h
    fun later reaches running who => ?_
  clear running
  obtain ⟨n, reaches⟩ := reaches
  replace betting : Betting later := by
    induction reaches with
    | refl => exact betting
    | step joint legal reached _ ih =>
        exact ih (betting.next (History.extend_ne_initHistory _ legal reached) rfl)
  by_cases same : who = bob
  · subst same
    rw [Function.update_self]
  · rw [Function.update_of_ne same]
    have idle : ¬ (ledger q).active later.state who := fun active => same (betting.asked active)
    obtain ⟨control, current, _⟩ := betting
    have info := (⟨current⟩ : Ends later control).info_of_idle
      (mt (⟨current⟩ : Ends later control).active_iff.mpr idle)
    have only : ∀ info, info = none → ∀ first second : PMF ((ledgerInformation q).Choice who info),
        first = second := by
      rintro _ rfl first second
      let still : (ledgerInformation q).Choice who none := ⟨none, rfl⟩
      have sure (law : PMF ((ledgerInformation q).Choice who none)) : law = PMF.pure still :=
        (PMF.map_id law).symm.trans ((congrArg law.map (funext fun choice =>
          Subtype.ext (choice.2.trans still.2.symm))).trans (PMF.map_const law still))
      exact (sure first).trans (sure second).symm
    exact only _ info _ _

/-- **Bob can always refuse to bet**, and then he gets nothing and loses nothing. -/
theorem refusal_pays (current : h.state = some (betControl bit label published))
    (placed : Placed h) (profile : (who : Player) → (ledgerInformation q).BehavioralPolicy who)
    {final : (ledger q).History} (member : final ∈ ((ledgerInformation q).runBehavioralTerminalFrom
      (ledger_ends q) (Function.update profile bob (punctual q bob)) h).support) :
    ledgerPays q bob final = 0 := by
  obtain ⟨x, d, acts, late, state, _⟩ := bet_turn current placed
  rw [run_punctual ⟨_, current, le_rfl⟩] at member
  have law := (ledger_laws q).terminal_map (setup.offered_bounded true).wellFoundedHistories
    (ledger_ends q) (profile := punctual q) (program := passing) (fun _ _ _ => rfl)
    (fun key way first => congrArg PMF.pure first) acts.1 late (read := ledgerPays q bob)
    (read' := pays bob) fun placed over =>
      delivery_pays parameter utility exitPayoff (completes q) placed over
  have paid := (PMF.mem_support_map_iff (ledgerPays q bob) _ _).mpr ⟨final, member, rfl⟩
  rw [law] at paid
  obtain ⟨last, reached, same⟩ := (PMF.mem_support_map_iff _ _ _).mp paid
  rw [← same, plan_pays (Function.update_self ..) state reached]
  norm_num [bet, answerValue]

/-- **The bet of the program must not lose in expectation**, with Bob's belief on the ledger. -/
theorem bet_worth {assessment : (setup.offeredModel true).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) {client : (ledgerInformation q).BehavioralAssessment}
    (keeps : Keeps assessment client) (native : LedgerEquilibrium client)
    {site : (ledgerInformation q).InformationSite bob}
    (here : site.1 = betInfo bit label published) :
    0 ≤ expect ((client.belief bob site).map fun h => stateLabel h.1.state)
      fun label => bet label (rightBet published) := by
  have stands (h : (ledgerInformation q).InformationHistory bob site.1) :
      ∃ mark, h.1.state = some (betControl bit mark published) ∧ Placed h.1 := by
    obtain ⟨mark, current, _, _, placed⟩ := bet_root (h.2.trans here)
    exact ⟨mark, current, placed⟩
  have least := client.le_value_of_attains (ledger_ends q) (ledgerPays q bob) site
    (native.1 bob site) 0 (punctual q bob) fun h _ final reached => by
      obtain ⟨mark, current, placed⟩ := stands h
      exact (refusal_pays current placed _ reached).ge
  refine least.trans ?_
  rw [expect_map, expect_bind_tower _ _ _ (payoffIntegrable_of_finite _ _)]
  refine expect_mono (fun h _ => ?_) (payoffIntegrable_of_finite _ _)
    (payoffIntegrable_of_finite _ _)
  obtain ⟨mark, current, placed⟩ := stands h
  have worth : bet (stateLabel h.1.state) (rightBet published) = bet mark (rightBet published) := by
    rw [current, betControl_label]
  refine le_of_le_of_eq (expect_le_const _ _ (payoffIntegrable_of_finite _ _) _
    fun final member => ?_) worth.symm
  rcases client_pays equilibrium keeps current placed h.2 member with lost | paid
  · rw [lost]
    unfold bet
    split_ifs <;> norm_num
  · exact paid.le

/-- The program has a sequential equilibrium. -/
theorem exists_equilibrium : ∃ assessment : (setup.offeredModel true).BehavioralAssessment,
    Equilibrium assessment :=
  setup.exists_sequentialEquilibrium_of_payoff true pays

/-- **No sequential equilibrium of the ledger game keeps the decisions of the program.** The
scheduler includes a late packet with a chance that is neither zero nor one. -/
theorem not_preserved (included : 0 < q.1) (dropped : q.1 < 1)
    {assessment : (setup.offeredModel true).BehavioralAssessment}
    (equilibrium : Equilibrium assessment) :
    ¬ ∃ client : (ledgerInformation q).BehavioralAssessment,
      Keeps assessment client ∧ LedgerEquilibrium client := by
  rintro ⟨client, keeps, native⟩
  obtain ⟨opened, first⟩ := exists_site included dropped true 0 true
  obtain ⟨left, second⟩ := exists_site included dropped true 0 false
  have good := bet_worth equilibrium keeps native first
  have bad := bet_worth equilibrium keeps native second
  rw [label_belief_eq included dropped native.2 first second] at good
  have both := add_nonneg good bad
  rw [← expect_add (payoffIntegrable_of_finite _ _) (payoffIntegrable_of_finite _ _),
    show (fun label => bet label (rightBet true) + bet label (rightBet false)) = fun _ => -1 from
      funext fun label => by fin_cases label <;> norm_num [bet, rightBet, answerValue],
    expect_constant] at both
  norm_num at both

end Vegas.Examples.DroppedOpening
