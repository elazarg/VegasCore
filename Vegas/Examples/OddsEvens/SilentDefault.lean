module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.UnauditedNash
public import Vegas.Ledger.Execution.SignedCommitments
public import Vegas.Ledger.Execution.DisqualificationEvidence
public import Interaction.ReactivePolicyInvariant
public import Interaction.ReactiveRoundTrace

@[expose] public section

/-! # The pot under silence and fair play in the unaudited ledger game -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw
open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensLedger

local notation "rt" => OddsEvensLedger.timeouts
local notation "wire" => OddsEvensLedger.builder
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "pay" => disqualificationBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks

def silentPlayers : Bool → app.Policy := fun _ _ _ => PMF.pure ⟨none⟩

theorem silent_admissible (who : Bool) :
    (raw).Admissible initial horizon wire who (silentPlayers who) := by
  intro control _ _ action chosen
  obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
  exact (ReactiveApplication.ResponseMenu.fromSubmissions_mem ..).mpr trivial

private theorem silentInputs :
    app.PolicyInvariant silentPlayers (fun e => e.network.inputs = []) where
  respond e who action empty chosen := by
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp chosen
    exact empty
  environment e next command empty reached :=
    (app.environmentStep_inputs e next command reached).trans empty

/-- When both players remain silent, every terminal execution has both disqualifications.
The unaudited settlement pays zero to each player. -/
theorem silent_disqualifications (final : app.Execution)
    (reached : final ∈ (app.roundsFrom initial wire silentPlayers horizon).support) (who : Bool) :
    who ∈ final.application.config.disqualified ∧ pay (app.finished final) who = 0 := by
  have legalPath (count : Nat) (limit : count ≤ horizon)
      (member : final ∈ (app.roundsFrom initial wire silentPlayers count).support) :=
    (raw).trace_roundsFrom_of_admissible initial horizon wire silentPlayers
      silent_admissible count limit final member
  obtain ⟨path⟩ := legalPath horizon le_rfl reached
  have empty : final.network.inputs = [] := by
    obtain ⟨state, _, played⟩ := (PMF.mem_support_bind_iff ..).mp reached
    exact silentInputs.runRounds wire horizon _ final rfl played
  have trace := (raw).toRawTrace initial horizon wire path
  have done := timely.completes _ trace ⟨Nat.sub_self _, rfl⟩
  have remembered : final.InputRecall app := app.history_inputRecall initial horizon wire trace
  have signed := signedCommitments_history rt leaks _ (by
    intro state mem
    obtain ⟨inputs, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp mem
    exact ⟨_, rfl⟩) horizon wire trace
  have owners : final.application.failureOwners = final.application.config.disqualified :=
    DisqualificationEvidence.history_failureOwners_eq rt leaks _ horizon wire trace
  let event : compiled.EventId := if who then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have actor : compiled.actor? event = some who := by cases who <;> rfl
  have binding : compiled.outputLayout event = .binding who .bool := by cases who <;> rfl
  have missed : final.application.accepted (.inr event) = none := by
    cases accepted : final.application.accepted (.inr event) with
    | none => rfl
    | some candidate =>
      obtain ⟨message, member, _⟩ := signed.acceptedSigned event candidate accepted
      have outputs := remembered candidate.1
      rw [empty] at outputs
      rw [← outputs] at member
      contradiction
  have disqualified : who ∈ final.application.config.disqualified := by
    rw [← owners]
    apply (State.mem_failureOwners (graph := compiled) final.application who).mpr
    exact ⟨event, actor, Or.inl ((final.application.publicView_missedBinding event who .bool
      binding).mpr ⟨Finset.eq_univ_iff_forall.mp done event, missed⟩)⟩
  exact ⟨disqualified, disqualificationBase_of_disqualified setup rt (fun _ => ()) sourceUtility
    (fun _ => 0) leaks _ who disqualified⟩

/-- The total pot has two different point-mass laws on initialized ledger play.
The fair Nash equilibrium distributes 200, while silence distributes zero. -/
theorem attainable_pots :
    let pot := fun s : app.ProtocolState => pay s even + pay s odd
    (unauditedLedger.unrestrictedGame.play silentPlayers).map pot = PMF.pure 0 ∧
      ∃ fair : Profile unauditedLedger.unrestrictedGame.sig,
        IsεNash unauditedLedger.unrestrictedGame (pay) 0 fair ∧
        (unauditedLedger.unrestrictedGame.play fair).map pot = PMF.pure 200 := by
  intro pot
  constructor
  · let plays := app.roundsFrom initial wire silentPlayers horizon
    have onLedger : unauditedLedger.unrestrictedGame.play silentPlayers = plays.map app.finished :=
        by
      unfold LedgerSetup.unrestrictedGame
      dsimp only [unauditedLedger, plays, initial]
    rw [onLedger, PMF.map_comp app.finished plays pot]
    calc
      _ = (app.roundsFrom initial wire silentPlayers horizon).map (fun _ => (0 : ℝ)) := by
        apply map_congr_on_support
        intro e reached
        change pay (app.finished e) even + pay (app.finished e) odd = 0
        rw [(silent_disqualifications e reached even).2, (silent_disqualifications e reached odd).2,
          add_zero]
      _ = _ := PMF.map_const _ _
  · obtain ⟨fair, nash, law⟩ := fair_unaudited_nash
    refine ⟨fair, nash, ?_⟩
    let total := fun pair : Option (Config Bool simpleExpr program.terminalCtx) × (Bool → ℝ) =>
      pair.2 even + pair.2 odd
    let joint := fun state : app.ProtocolState => (sourceReadout setup rt leaks state, pay state)
    have projected := congrArg (PMF.map total) law
    apply ((PMF.map_comp joint (unauditedLedger.unrestrictedGame.play fair) total).symm.trans
      projected).trans
    unfold uniformJointDistribution
    rw [PMF.map_comp]
    calc
      _ = ((uniformLaw Bool).bind fun e => (uniformLaw Bool).map fun o => (e, o)).map
          (fun _ => (200 : ℝ)) := by
        apply map_congr_on_support
        rintro ⟨e, o⟩ _
        change (cash (.success e) (.success o) even : ℝ) +
          (cash (.success e) (.success o) odd : ℝ) = 200
        exact_mod_cast successful_pot e o
      _ = _ := PMF.map_const _ _

end Vegas.Examples.OddsEvensRaw
