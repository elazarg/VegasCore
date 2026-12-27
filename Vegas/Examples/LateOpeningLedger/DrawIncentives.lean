module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveConditionalNash
public import Vegas.Examples.LateOpeningLedger.LabelGuess
public import Vegas.Examples.LateOpeningLedger.Protected
public import GameTheoryExtensions.Analysis.Protocol.SequentialFromNash

@[expose] public section

/-! # Sender incentives on each private draw of the late-opening ledger -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)

/-- Alice can read both persistent initial fields in her own ordinary callback. -/
private def senderDraw (view : app.PlayerView) : Parameter :=
  let store := view.application.observation.store
  let b := (store (.inl aliceInput)).getD .failure
  let l : Label := (store (.inl labelInput)).getD (labelValue 0)
  (b.getD false, ⟨l.val.toNat, by have lo := l.property.1; have hi := l.property.2; omega⟩)

private def storesDraw (d : Parameter) (s : app.State) : Prop :=
  s.config.store (.inl aliceInput) = some (.success d.1) ∧
    s.config.store (.inl labelInput) = some (labelValue d.2)

private theorem draw_invariant (d : Parameter) : app.Invariant (storesDraw d) := by
  let b := reactiveStoreInvariant deadlines leaks (.inl aliceInput) (.success d.1)
  let l := reactiveStoreInvariant deadlines leaks (.inl labelInput) (labelValue d.2)
  exact ⟨fun s i x ok => ⟨b.submit s i x ok.1, l.submit s i x ok.2⟩,
    fun s msg next ok used => ⟨b.handle s msg next ok.1 used, l.handle s msg next ok.2 used⟩,
    fun s cmd next ok used =>
      ⟨b.environment s cmd next ok.1 used, l.environment s cmd next ok.2 used⟩⟩

private theorem read_draw (d : Parameter) (e : app.Execution) (valid : storesDraw d e.application) :
    senderDraw (e.observe app alice) = d := by
  have visible (field : nativeGraph.Field) (ok : nativeGraph.fieldVisibleTo alice field) :
      (e.observe app alice).application.observation.store field =
        e.application.config.store field :=
    nativeGraph.playerStore_of_visible _ _ _ ok
  simp only [senderDraw, visible (.inl aliceInput) (by decide),
    visible (.inl labelInput) (by decide),
    valid.1, valid.2, Option.getD_some]
  exact Prod.ext rfl (Fin.ext (Int.toNat_natCast d.2.val))

private theorem initialized_draw :
    initial = prior.map (fun d => initialPhysical d.1 d.2) := by
  change ((prior.map (fun d => sourceInitial d.1 d.2)).map _).map _ = _
  rw [PMF.map_comp, PMF.map_comp]
  rfl

private theorem supported_draw (d : Parameter) : d ∈ prior.support := by
  have supported := initialDistribution_support (sourceInitial d.1 d.2) |>.2 ⟨_, _, rfl⟩
  obtain ⟨key, present, same⟩ := (PMF.mem_support_map_iff _ prior _).1 supported
  exact sourceInitial_injective same ▸ present

/-- Every admissible unilateral packet policy is an ex ante alternative separately for
each bit and label. Alice may condition her deviation on both, using the existing view. -/
theorem sender_deviation_le_on_draw (q : Chance)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (alt : app.Policy) (admitted : menu.Admissible initial horizon (scheduler q) alice alt)
    (bit : Bool) (label : Fin 3) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let run := fun f => app.runRounds (scheduler q) f horizon (initialExecution bit label)
    let value := fun e => payoff reward forfeit deposit (app.finished e) alice
    expect (run (Function.update players alice alt)) value ≤ expect (run players) value := by
  classical
  let bounded := menu.bounded initial horizon (scheduler q)
  let u := fun (h : (menu.protocol initial horizon (scheduler q)).History) who =>
    payoff reward forfeit deposit h.state who
  have truncated := (a.isSequentialEquilibrium_iff_truncated_of_bounded _
    (menu.decisionInformationAntichain initial horizon (scheduler q)) bounded.wellFoundedHistories
    bounded (fun who h => u h who)).mp equilibrium
  have root := ((a.isSequentialEquilibriumFor_iff_nash_and_unreached _
    (menu.decisionRecall initial horizon (scheduler q)) bounded u).mp truncated).2.1
  apply menu.nash_on_private_draw initial horizon (scheduler q) prior _ initialized_draw
    alice senderDraw storesDraw draw_invariant (fun _ => ⟨rfl, rfl⟩) read_draw
    a.strategy (payoff reward forfeit deposit) _
    (sender_payoff_abs_bound positive penalty deposit funded)
    ((isNash_iff_isεNash_zero _ _).mp root) alt admitted (bit, label) (supported_draw _)

/-- A preserving raw equilibrium caps every unilateral sender continuation at half the
reward on each private draw. Matching just the typed readout suffices for this bound. -/
theorem preserving_deviation_le_half (q : Chance)
    {reward forfeit : ℝ} (positive : 0 ≤ reward) (penalty : 0 ≤ forfeit)
    (deposit : Player → ℝ) (funded : 0 ≤ deposit alice) (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (preserves : (app.roundsFrom initial (scheduler q)
      (menu.decodeProfile initial horizon (scheduler q) a.strategy) horizon).map
      (fun e => sourceReadout setup deadlines leaks (app.finished e)) =
        prior.map fun d => some (finalConfig d.1 d.2 true safe true))
    (alt : app.Policy) (admitted : menu.Admissible initial horizon (scheduler q) alice alt)
    (bit : Bool) (label : Fin 3) :
    let players := menu.decodeProfile initial horizon (scheduler q) a.strategy
    expect (app.runRounds (scheduler q) (Function.update players alice alt) horizon
      (initialExecution bit label)) (fun e => payoff reward forfeit deposit (app.finished e) alice)
      ≤ reward / 2 := by
  intro players
  apply (sender_deviation_le_on_draw q positive penalty deposit funded a equilibrium alt admitted
    bit label).trans
  apply expect_le_const _ _ (payoffIntegrable_of_bounded _ _ (fun e =>
    sender_payoff_abs_bound positive penalty deposit funded (app.finished e))) _
  intro e visited
  have played : e ∈ (app.roundsFrom initial (scheduler q) players horizon).support :=
    (PMF.mem_support_bind_iff ..).2 ⟨_, initialPhysical_supported bit label, visited⟩
  have read := (PMF.mem_support_map_iff (fun x => sourceReadout setup deadlines leaks
    (app.finished x)) (app.roundsFrom initial (scheduler q) players horizon) _).2 ⟨e, played, rfl⟩
  rw [preserves] at read
  obtain ⟨d, _, decoded⟩ := (PMF.mem_support_map_iff ..).1 read
  unfold payoff GameTheory.Enforcement.TerminalAudit.utility
  apply le_trans (sub_le_self _ (mul_nonneg
    (GameTheory.Enforcement.TerminalAudit.charge_mem_Icc _ _ _ _).1 funded))
  change (sourceReadout setup deadlines leaks (app.finished e)).elim 0 _ ≤ _
  rw [← decoded]
  change forfeitUtility program forfeit (grossUtility reward)
    (setup.parameterOutcome parameter (finalConfig d.1 d.2 true safe true)) alice ≤ _
  have param : setup.parameterOutcome parameter (finalConfig d.1 d.2 true safe true) =
      ((d.1, d.2), publicOutcome program (finalConfig d.1 d.2 true safe true)) :=
    Prod.ext (parameter_sourceInitial ..) rfl
  rw [param, (intended_forfeit reward forfeit d.1 d.2).1]

end Vegas.Examples.LateOpeningLedger
