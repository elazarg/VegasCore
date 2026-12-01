module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.CrossSite

@[expose] public section

/-! # Conditional reach of the native receiver's receipts -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraphRuntime Interaction GameTheory.Protocol GameTheory.Math.Probability
  LateOpeningRuntimeSource

local notation "model" q => menu.information initial horizon (scheduler q)
local notation "protocol" q => menu.protocol initial horizon (scheduler q)

private theorem first_entry_persists (q : Chance) (p : Player → app.Policy) (n : Nat)
    (e z : app.Execution) (entry : app.PlayerEntry) (past : e.logs bob = [entry])
    (reached : z ∈ (app.runRounds (scheduler q) p n e).support) :
    [entry] <+: z.logs bob := by
  let ok := fun current : app.Execution => [entry] <+: current.logs bob
  have inv : app.PolicyInvariant p ok := by
    constructor
    · intro x i act valid _
      exact valid.trans (app.respond_recall_prefix x i bob act)
    · intro x y cmd valid moved
      change [entry] <+: y.logs bob
      rwa [app.environmentStep_recall x y cmd moved]
  apply inv.runRounds (scheduler q) n e z _ reached
  change [entry] <+: e.logs bob
  rw [past]

/-- A sender who waits at her canonical first late decision cannot reach a receipt
at which the receiver remembers seeing her pending bit. This is a zero conditional
history probability from any such starting history, even if its own reach is zero. -/
theorem seen_receipt_unreachable_after_wait (q : Chance) (reward forfeit : ℝ)
    (deposit : Player → ℝ) (penalty : 0 ≤ forfeit) (strict : 1 + forfeit < deposit bob)
    (a : (model q).BehavioralAssessment)
    (equilibrium : a.IsSequentialEquilibrium (menu.decisionInformationAntichain initial horizon
      (scheduler q)) (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
      (fun who h => payoff reward forfeit deposit h.state who))
    (bit : Bool) (label rep : Fin 3) (root : (protocol q).History)
    (startState : root.state = some ⟨22, some alice, firstLateDecision bit label⟩)
    (site : (model q).InformationSite bob) (info : site.1 = some
      ([bobObservationRecord bit rep true], (afterExpiry bit rep 0 true).observe app bob))
    (target : (model q).InformationHistory bob site.1) (fuel : Nat) :
    let p := menu.decodeProfile initial horizon (scheduler q) a.strategy
    let e := firstLateDecision bit label
    p alice (e.logs alice) (e.observe app alice) = PMF.pure ⟨none⟩ →
      target.1 ∉ ((model q).runBehavioralFrom a.strategy fuel root).support := by
  intro p e waits bad
  let cert := (menu.bounded initial horizon (scheduler q)).wellFoundedHistories
  let finish := (model q).runBehavioralTerminalFrom cert a.strategy
  have projected (h : (protocol q).History) :
      (finish h).map ExecutionProtocol.History.state =
      app.finish initial horizon (scheduler q) p h.state := by
    unfold finish cert
    rw [← menu.runFrom_eq_terminal initial horizon (scheduler q) a.strategy h]
    exact menu.runFrom_stateDistribution initial horizon (scheduler q) a.strategy h
  obtain ⟨endHist, fromBad⟩ := (finish target.1).support_nonempty
  have fromRoot : endHist ∈ (finish root).support := by
    unfold finish
    rw [(model q).runBehavioralTerminalFrom_eq_bind_runBehavioralFrom cert a.strategy fuel root]
    exact (PMF.mem_support_bind_iff ..).2 ⟨target.1, bad, fromBad⟩
  have mapEnd (h : (protocol q).History) (path : endHist ∈ (finish h).support) :
      endHist.state ∈ (app.finish initial horizon (scheduler q) p h.state).support := by
    rw [← projected]
    exact (PMF.mem_support_map_iff ..).2 ⟨endHist, path, rfl⟩
  have left := mapEnd root fromRoot
  rw [startState] at left
  change _ ∈ (((p alice (e.logs alice) (e.observe app alice)).map _).bind _ |>.map _).support
    at left
  rw [waits, PMF.pure_map, PMF.pure_bind] at left
  change endHist.state ∈ ((app.runRounds (scheduler q) p (21 + 1) (beforeBob bit label 1)).map
    app.finished).support at left
  rw [ReactiveApplication.runRounds, equilibrium_interim_wait q bit label reward forfeit deposit
    penalty strict a equilibrium, PMF.pure_bind] at left
  obtain ⟨z, running, terminal⟩ := (PMF.mem_support_map_iff ..).1 left
  have missed := first_entry_persists q p 21 _ z _ (bobObserved_second_recall bit label) running
  obtain ⟨before, _, _, logged, _, law⟩ := receiver_history_origin q bit rep 0 true site info target
  have right := mapEnd target.1 fromBad
  rw [law, ← terminal] at right
  obtain ⟨z', visit, equal⟩ := (PMF.mem_support_map_iff ..).1 right
  have same : z' = z := congrArg ReactiveApplication.Control.execution (Option.some.inj equal)
  subst z'
  have saw := first_entry_persists q p 15 before z _ logged visit
  obtain ⟨rest, tailEq⟩ := missed
  rw [← tailEq] at saw
  have entries := (List.cons_prefix_cons.mp saw).1
  have packets := congrArg (fun x : app.PlayerEntry => x.beforeView.messages.leaked) entries
  change [openingMessage bit] = [] at packets
  cases packets

end Vegas.Examples.LateOpeningLedger
