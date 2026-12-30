module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Continuation
public import GameTheory.Math.Probability.ExpectationAlgebra
public import Interaction.Trace.RoundTrace

@[expose] public section

/-! # A profitable ledger deviation for every bounded-ticket continuation -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Ledger Interaction GameTheory.Protocol GameTheory.Math.Probability Player

private def afterResponses (x y c d : app.Action) :=
  respondAt (respondAt (respondAt (respondAt markedRoot first x) second y)
    productCheck c) equalityCheck d

private theorem recorded (x y c d : app.Action) :
    (app.executionTraffic (afterResponses x y c d)).map ReactiveApplication.TrafficRecord.envelope =
      (afterResponses x y c d).network.inputs := by
  rcases x with ⟨_ | sx⟩ <;> rcases y with ⟨_ | sy⟩ <;>
    rcases c with ⟨_ | sc⟩ <;> rcases d with ⟨_ | sd⟩ <;> rfl

private theorem contains_marks (x y c d : app.Action) (i : Player) :
    ∃ m ∈ (afterResponses x y c d).network.inputs, m.sender = i ∧ m.payload.packet = marker i := by
  have before : ∃ m ∈ markedRoot.network.inputs, m.sender = i ∧ m.payload.packet = marker i := by
    cases i
    all_goals first
      | exact ⟨markedRoot.network.inputs[0], by simp, rfl, rfl⟩
      | exact ⟨markedRoot.network.inputs[1], by simp, rfl, rfl⟩
      | exact ⟨markedRoot.network.inputs[2], by simp, rfl, rfl⟩
      | exact ⟨markedRoot.network.inputs[3], by simp, rfl, rfl⟩
  obtain ⟨m, mem, sender, call⟩ := before
  have included : markedRoot.network.inputs <+: (afterResponses x y c d).network.inputs := by
    rcases x with ⟨_ | sx⟩ <;> rcases y with ⟨_ | sy⟩ <;>
      rcases c with ⟨_ | sc⟩ <;> rcases d with ⟨_ | sd⟩ <;> exact ⟨_, rfl⟩
  exact ⟨m, included.subset mem, sender, call⟩

private theorem payoff_of_traffic (utility : app.ProtocolState → ℝ) (table : (Player → Bool) → ℝ)
    (i : Player) (reads : ∀ state : app.ProtocolState, (∃ r ∈ app.stateTraffic state,
      r.envelope.sender = i ∧ r.envelope.payload.packet = marker i) →
      utility state = table (trafficBits ((app.stateTraffic state).map
        (countEvidence deadlines leaks (app.stateTraffic state)))))
    (state : app.ProtocolState) (x y c d : app.Action)
    (traffic : app.stateTraffic state = app.executionTraffic (afterResponses x y c d)) :
    utility state = table (sentBits (afterResponses x y c d)) := by
  have inputs := traffic ▸ recorded x y c d
  obtain ⟨m, present, sender, packet⟩ := contains_marks x y c d i
  rw [← inputs] at present
  obtain ⟨r, mem, rfl⟩ := List.mem_map.mp present
  rw [reads state ⟨r, mem, sender, packet⟩]
  apply congrArg table
  funext j
  unfold trafficBits sentBits
  simp only [List.any_map, Function.comp_def, countEvidence]
  rw [← inputs, List.any_map]
  rfl

private theorem after_roster (ex : app.Execution) (late : 8 ≤ ex.environmentRecall.length)
    (cmd : app.Command) (drawn : cmd ∈ (builder ex.environmentRecall
      (ex.observeEnvironment app)).support) : cmd.actor? app = none := by
  obtain ⟨n, len⟩ := Nat.exists_eq_add_of_le late
  unfold builder rosterBuilder at drawn
  rw [len] at drawn
  have plan : rosterPlan setup.dataflowGraph roster =
      (order ++ order).map (fun i => (event, BuilderInstruction.player i)) ++
        [(event, .sample event), (event, .tick), (event, .expire event)] := rfl
  rw [plan] at drawn
  match n with
  | 0 | 2 =>
    cases (PMF.mem_support_pure_iff ..).mp drawn
    rfl
  | 1 =>
    change cmd ∈ (PMF.pure (if _ then _ else _)).support at drawn
    have h := (PMF.mem_support_pure_iff ..).mp drawn
    split at h <;> cases h <;> rfl
  | n + 3 =>
    rw [show 8 + (n + 3) = n + 11 by omega] at drawn
    change cmd ∈ (PMF.pure .wait).support at drawn
    cases (PMF.mem_support_pure_iff ..).mp drawn
    rfl

private theorem tail_preserves (p : Player → app.Policy) (n : Nat) (ex last : app.Execution)
    (late : 8 ≤ ex.environmentRecall.length)
    (played : last ∈ (app.runRounds builder p n ex).support) :
    app.executionTraffic last = app.executionTraffic ex := by
  induction n generalizing ex with
  | zero => cases (PMF.mem_support_pure_iff ..).mp played; rfl
  | succ n ih =>
    obtain ⟨next, one, rest⟩ := (PMF.mem_support_bind_iff ..).mp played
    obtain ⟨cmd, chosen, moved⟩ := (PMF.mem_support_bind_iff ..).mp one
    have history := app.dispatch_environmentRecall p cmd ex next moved
    have still := after_roster ex late cmd chosen
    unfold ReactiveApplication.dispatch at moved
    rw [still] at moved
    change next ∈ ((ex.environmentStep app cmd).bind PMF.pure).support at moved
    rw [PMF.bind_pure] at moved
    have inputs := app.environmentStep_inputs ex next cmd moved
    rw [ih next (by simp [history]; omega) rest]
    simp only [ReactiveApplication.executionTraffic, history, List.map_append, List.map_cons,
      List.map_nil, ReactiveApplication.trafficViews_append]
    simp [ReactiveApplication.trafficBetween, ReactiveApplication.Execution.observeEnvironment,
      MessageNetwork.publicView, inputs]

/-- At entry to the marked continuation, seven rounds remain. -/
def markedControl : app.ProtocolState := some ⟨7, none, markedRoot⟩

theorem markedControl_reachable :
    Nonempty ((raw.protocol (initialDistribution setup) horizon builder).Trace markedControl) := by
  let p : Player → app.Policy := fun i _ _ => PMF.pure ⟨some (mark i)⟩
  apply raw.trace_roundsFrom (initialDistribution setup) horizon builder p
    (fun i => fixedBit_allowed i true) 4 (by decide) markedRoot
  change markedRoot ∈ ((((PMF.pure _).map _).map _).bind _).support
  rw [PMF.pure_map, PMF.pure_map, PMF.pure_bind]
  change markedRoot ∈ (app.runRounds builder _ 4 start).support
  rw [marked_root_run]
  simp

private theorem responses_of_support (p : Player → app.Policy) (ex : app.Execution)
    (h : ex ∈ (app.runRounds builder p 4 markedRoot).support) :
    ∃ x y c d, ex = afterResponses x y c d := by
  rw [marked_rounds] at h
  obtain ⟨x, _, h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨y, _, h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨c, _, h⟩ := (PMF.mem_support_bind_iff ..).mp h
  obtain ⟨d, _, h⟩ := PMF.support_map .. ▸ h
  exact ⟨x, y, c, d, h.symm⟩

/-- On the marked continuation the terminal traffic contains four forbidden markers
and the exact four send bits. Any settlement rule reading those data factors through
the same product law. -/
theorem marked_terminalConfig_law (p : Player → app.Policy) (i : Player)
    (utility : app.ProtocolState → ℝ) (table : (Player → Bool) → ℝ)
    (reads : ∀ state : app.ProtocolState, (∃ r ∈ app.stateTraffic state,
      r.envelope.sender = i ∧ r.envelope.payload.packet = marker i) →
      utility state = table (trafficBits ((app.stateTraffic state).map
        (countEvidence deadlines leaks (app.stateTraffic state))))) :
    (app.finish (initialDistribution setup) horizon builder p markedControl).map utility =
      ((app.runRounds builder p 4 markedRoot).map sentBits).map table := by
  change (((PMF.pure markedRoot).bind (app.runRounds builder p 7)).map app.finished).map _ = _
  rw [PMF.pure_bind, show 7 = 4 + 3 from rfl, app.runRounds_add, PMF.map_comp, PMF.map_bind,
    PMF.map_comp]
  apply bind_congr_on_support
  intro ex h
  obtain ⟨x, y, c, d, rfl⟩ := responses_of_support p ex h
  apply pmf_eq_pure_of_support_subset_singleton
  intro u present
  obtain ⟨last, played, rfl⟩ := PMF.support_map .. ▸ present
  exact payoff_of_traffic utility table i reads (app.finished last) x y c d
    (tail_preserves p _ _ _ (le_refl 8) played)

/-- The four-ticket settlement pays the affine image of the integer score. -/
theorem marked_settlement_law (p : Player → app.Policy) (i : Player) :
    (app.finish (initialDistribution setup) horizon builder p markedControl).map
        (auditedSpec.game.payoff i) =
      ((app.runRounds builder p 4 markedRoot).map sentBits).map
        (fun b => ((score b i : ℝ) - 2) / 4) :=
  marked_terminalConfig_law p i _ _ (fun state => marked_payoff state i)

open SourceProgram in
def ledgerValue (p : Player → app.Policy) (i : Player) : ℝ :=
  expect (app.finish (initialDistribution setup) horizon builder p markedControl)
    (auditedSpec.game.payoff i)

theorem ledgerValue_eq (p : Player → app.Policy) (i : Player) :
    ledgerValue p i = (continuationScore p i - 2) / 4 := by
  have law := congrArg (fun μ : PMF ℝ => expect μ id) (marked_settlement_law p i)
  rw [expect_map, expect_map] at law
  change ledgerValue p i = _ at law
  rw [law]
  let μ := (app.runRounds builder p 4 markedRoot).map sentBits
  change expect μ (fun b => ((score b i : ℝ) - 2) / 4) = _
  have affine (t : ℝ) : t / 4 = (4 : ℝ)⁻¹ * t := by ring
  simp_rw [affine]
  rw [expect_const_mul, expect_sub (payoffIntegrable_of_finite ..) (payoffIntegrable_constant ..),
    expect_constant]
  rfl

/-- For every profile of executable rational rows, a player can gain strictly in actual
expected audited utility from the marked control by always sending a marker or staying silent. -/
theorem profitable_ledger_deviation (rows : ∀ i, RationalMenuPolicy raw i) :
    let p : Player → app.Policy := fun i past view => ((rows i).compile past view).law
    ∃ i b, ledgerValue p i < ledgerValue (Function.update p i (fixedBit i b)) i := by
  dsimp only
  let p : Player → app.Policy := fun i past view => ((rows i).compile past view).law
  by_contra! best
  have rates := send_rates_of_ledger_comparisons p (by
    intro i b
    have le := best i b
    change ledgerValue (Function.update p i (fixedBit i b)) i ≤ ledgerValue p i at le
    rw [ledgerValue_eq, ledgerValue_eq] at le
    linarith)
  obtain ⟨q, eq⟩ := rational_sendRate (rows first) (activationInput markedRoot first).1
    (activationInput markedRoot first).2
  exact rates.2.2 ⟨q, eq.symm⟩

end Vegas.Examples.OffPathAudit
