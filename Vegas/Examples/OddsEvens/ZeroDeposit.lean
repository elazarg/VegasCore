module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.SecurityProfileSelection
public import Vegas.Examples.OddsEvens.LedgerValue

@[expose] public section

/-! # Fair raw sequential play in Odds–Evens with zero deposits -/

noncomputable section
namespace Vegas.Examples.OddsEvensRaw
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "wire" => OddsEvensService.scheduler
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "ledgerModel" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "pay" => disqualificationBase setup rt (fun _ => ()) sourceUtility (fun _ => 0) leaks
local notation "coins" => sourceBitProfile (uniformLaw Bool) (uniformLaw Bool)
local notation "normalized" => normalizeDisclosureProfile program (coins)

private theorem normalized_run :
    setup.run (normalized) = (uniformLaw Bool).bind fun e =>
      (uniformLaw Bool).map (bitConfig e) := by
  change (PMF.pure (Env.empty (CellVal simpleExpr))).bind
    (fun initial => SourceProgram.run program (normalized) initial) = _
  rw [PMF.pure_bind]
  change runFrom program (normalized) firstConfig = _
  unfold program
  rw [runFrom_commit, dite_eq_right (show even ∉ firstConfig.disqualified by decide)]
  change ((uniformLaw Bool).map (some ∘ PublicationResult.success)).bind _ = _
  rw [PMF.bind_map]
  apply congrArg (PMF.bind (uniformLaw Bool))
  funext e
  change runFrom _ (afterCommit (normalized)) (secondConfig e) = _
  rw [runFrom_commit, dite_eq_right (by change odd ∉ (∅ : Finset Player); decide)]
  change ((uniformLaw Bool).map (some ∘ PublicationResult.success)).bind _ = _
  rw [PMF.bind_map]
  apply congrArg (PMF.bind (uniformLaw Bool))
  funext o
  let bound := commitSuccessor 1 (acceptGuard odd 1) (secondConfig e) (some (.success o))
  change runFrom _ (afterCommit (afterCommit (normalized))) bound = PMF.pure (bitConfig e o)
  rw [runFrom_reveal, dite_eq_right (by change even ∉ (∅ : Finset Player); decide)]
  change ((PMF.pure true).map _).bind _ = _
  rw [PMF.pure_map, PMF.pure_bind]
  rw [runFrom_reveal, dite_eq_right (by change odd ∉ (∅ : Finset Player); decide)]
  change ((PMF.pure true).map _).bind _ = _
  rw [PMF.pure_map, PMF.pure_bind]
  cases e <;> cases o <;> rfl

private def fairRaw (i : Bool) : (ledgerModel).BehavioralPolicy i :=
  (raw).restrictPolicy initial horizon wire i (fairOpeningClients i)

private theorem fairRaw_readout :
    ((raw).run initial horizon wire fairRaw).map
      (fun h => (sourceReadout setup rt leaks h.state, pay h.state)) =
        uniformJointDistribution := by
  let read := sourceReadout setup rt leaks
  let joint := fun s : app.ProtocolState => (read s, pay s)
  let record := fun result : Option (Config Player simpleExpr program.terminalCtx) =>
    (result, disqualificationReadoutUtility setup (fun _ => ()) sourceUtility (fun _ => 0) result)
  have physical := (raw).run_restrict_eq_roundsFrom initial horizon wire fairOpeningClients
    fairOpening_admissible
  change ((raw).run initial horizon wire fairRaw).map (fun h => h.state) =
    (app.roundsFrom initial wire fairOpeningClients horizon).map app.finished at physical
  have rawRead := congrArg (PMF.map read) physical
  have rawObs : ((raw).run initial horizon wire fairRaw).map (fun h => read h.state) =
      (app.roundsFrom initial wire fairOpeningClients horizon).map
        (fun e => read (app.finished e)) := by
    simpa only [PMF.map_comp, Function.comp_def] using rawRead
  have graph := sourceReadout_distribution_of_config_distribution setup rt leaks _
    (sourceServiceClientPolicy_canonicalGraph_config_distribution_eq (turns := horizon)
      rt leaks wire (fun _ => 3) (fun _ => 2) (coins) contract specification.timely)
  have decoded := congrArg (PMF.map some) (canonical_setup_distribution setup (normalized))
  rw [PMF.map_comp] at decoded
  have equiv := rawObs.trans (graph.trans decoded)
  have amounts (s : app.ProtocolState) : joint s = record (read s) := by
    refine Prod.ext rfl (funext fun i => ?_)
    exact physicalService.zeroExit_eq_readout (fun _ => ()) sourceUtility s i
  change ((raw).run initial horizon wire fairRaw).map (fun h => joint h.state) = _
  calc
    _ = ((raw).run initial horizon wire fairRaw).map (record ∘ fun h => read h.state) :=
      map_congr_on_support _ (fun h _ => amounts h.state)
    _ = ((setup.run (normalized)).map some).map record := by rw [← PMF.map_comp, equiv]
    _ = _ := by
      rw [normalized_run]
      simp only [uniformJointDistribution, PMF.map_bind, PMF.map_comp]
      rfl

/-- A raw sequential equilibrium has the same initialized law of complete ledger histories
as the clients which commit independent fair bits and open them on time. In particular it
preserves the full joint typed configuration and payout law with no audit deposits. -/
theorem exists_fair_zero_deposit_raw_sequential_equilibrium :
    ∃ a : (ledgerModel).BehavioralAssessment,
      a.IsSequentialEquilibrium ((raw).decisionInformationAntichain initial horizon wire)
        ((raw).bounded initial horizon wire).wellFoundedHistories (fun i h => pay h.state i) ∧
      (raw).run initial horizon wire a.strategy = (raw).run initial horizon wire
        (fun i => (raw).restrictPolicy initial horizon wire i (fairOpeningClients i)) ∧
      ((raw).run initial horizon wire a.strategy).map
        (fun h => (sourceReadout setup rt leaks h.state, pay h.state)) =
        uniformJointDistribution := by
  obtain ⟨a, eqm, law⟩ := (ledgerModel).exists_sequentialEquilibrium_with_security_law
    ((raw).decisionRecall initial horizon wire) (fun _ _ => Classical.arbitrary _)
    ((raw).bounded initial horizon wire) (fun h i => pay h.state i) (fun _ => 100) fairRaw
    (fun h => by norm_num; exact pot_ceiling h.state) (fun p i => (unilateral_security p i).1)
  refine ⟨a, eqm, law, ?_⟩
  change (raw).run initial horizon wire a.strategy = (raw).run initial horizon wire fairRaw at law
  rw [law]
  exact fairRaw_readout

end Vegas.Examples.OddsEvensRaw
