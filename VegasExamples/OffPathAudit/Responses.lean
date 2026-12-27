module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Audit
public import Vegas.Game.Client.Rational

@[expose] public section

/-! # Raw responses and the two observable actions of the audit game -/

noncomputable section

namespace Vegas.Examples.OffPathAudit

open SourceProgram Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability GameTheory.Enforcement

theorem ledger_equilibrium_exists : Nonempty (ClientCompilation auditedSpec assessment) :=
  abstract_raw_sequentialEquilibrium_preserved auditedSpec assessment source_equilibrium

abbrev raw := bounds.rawMenu deadlines leaks

def mark (who : Player) : Submission graph := ⟨⟨marker who, none⟩, .none⟩

theorem mark_allowed (who : Player) (past : List app.PlayerEntry) (view : app.PlayerView) :
    (⟨some (mark who)⟩ : app.Action) ∈ raw.actions who past view := by
  unfold raw MessageBounds.rawMenu
  rw [ReactiveApplication.ResponseMenu.fromSubmissions_mem]
  exact (bounds.submissions_mem _ _).mpr ⟨⟨by change 0 < 1; decide, trivial⟩, trivial⟩

def start : app.Execution :=
  ReactiveApplication.Execution.initial app (State.initial (setup.eventInputs (Env.empty _)))

def activate (i : Player) (ex : app.Execution) : app.Execution :=
  ex.sampledActivation app i (announcement (ex.observationContext app))

private theorem round_activate (p : Player → app.Policy) (i : Player) (ex : app.Execution)
    (called : builder ex.environmentRecall (ex.observeEnvironment app) = PMF.pure (.activate i)) :
    app.round builder p ex = (p i (ex.logs i) ((activate i ex).observe app i)).map
      ((activate i ex).respond app i) := by
  simp only [ReactiveApplication.round, called, PMF.pure_bind, ReactiveApplication.dispatch,
    ReactiveApplication.Execution.activation_samples]
  change ((PMF.pure _).map _).bind _ = _
  rw [PMF.pure_map, PMF.pure_bind]
  rfl

/-- Execution after the four eligible raw responses. -/
def markedRoot : app.Execution :=
  order.foldl (fun ex i => (activate i ex).respond app i ⟨some (mark i)⟩) start

theorem marked_root_run :
    app.runRounds builder (fun i _ _ => PMF.pure ⟨some (mark i)⟩) 4 start =
      PMF.pure markedRoot := by
  simp only [ReactiveApplication.runRounds]
  repeat' (rw [round_activate _ _ _ rfl, PMF.pure_map, PMF.pure_bind])
  rfl

theorem marked_root_announcement : announcement (markedRoot.observationContext app) =
    (order.map (fun i => (i, 0))).toFinset := by
  unfold announcement
  apply ite_eq_left
  exact ⟨by decide, rfl, rfl⟩

/-- Before any packets are known, the visible packet identifies the whole raw marker action. -/
theorem unique_mark (who : Player) (s : Submission graph)
    (allowed : s ∈ bounds.submissions []) (wire : s.prepared.packet = marker who) :
    s = mark who := by
  obtain ⟨⟨_, opening⟩, evidence⟩ := (bounds.submissions_mem _ _).mp allowed
  rcases s with ⟨⟨packet, o⟩, request⟩
  change packet = marker who at wire
  subst packet
  cases o with
  | some value => exact (Finset.notMem_empty value opening).elim
  | none =>
    cases request with
    | none => rfl
    | owned fact => exact (Finset.notMem_empty _ evidence.2).elim
    | forward id => obtain ⟨_, impossible, _⟩ := evidence; cases impossible

theorem marker_forbidden (traffic : List (Message Player (EnvelopeContent graph)))
    (message : Message Player (EnvelopeContent graph)) (who : Player)
    (wire : message.payload.packet = marker who) : countPermits traffic message = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have law := ((countPermits_eq_true_iff ..).mp yes).2.1
  have owned := law.actor (event := event) (by rw [wire]; rfl)
  exact Option.some_ne_none message.sender owned.symm

/-- One initial marker fixes the affine relation between the ledger expected payoff
and the pure score, regardless of the subsequent contents or private response aliases. -/
theorem marked_payoff (state : app.ProtocolState) (i : Player)
    (witness : ∃ r ∈ app.stateTraffic state, r.envelope.sender = i ∧
      r.envelope.payload.packet = marker i) :
    auditedSpec.game.payoff i state =
      (score (trafficBits ((app.stateTraffic state).map
        (countEvidence deadlines leaks (app.stateTraffic state)))) i - 2) / 4 := by
  obtain ⟨r, present, sender, call⟩ := witness
  have bad : (app.stateTraffic state).map (countEvidence deadlines leaks (app.stateTraffic state))
      ∈ countViolation i :=
    ⟨_, List.mem_map_of_mem present, sender, marker_forbidden _ _ i call⟩
  have base := disqualificationBase_mem_Icc setup deadlines (fun _ => ()) (fun _ _ => 0)
      (fun _ => 0)
    leaks (fun _ => 0) (fun _ => 0) state (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) i
  simp only [min_self, max_self, Set.mem_Icc] at base
  change disqualificationBase _ _ _ _ _ _ state i - _ * 1 = _
  rw [le_antisymm base.2 base.1, mul_one]
  change 0 - (((countAudit deadlines leaks reports.sample (app.stateTraffic state)).map
    (fun verdict => verdict i)) true).toReal = _
  rw [count_charge _ _ bad]
  ring

/-- Before further delivery, even arbitrary raw submissions are invisible to the next actor. -/
theorem response_hidden (ex : app.Execution) (i j : Player) (distinct : j ≠ i) (a : app.Action) :
    (ex.respond app i a).observe app j = ex.observe app j ∧
      (ex.respond app i a).logs j = ex.logs j := by
  refine ⟨?_, app.respond_recall_other ex i j distinct a⟩
  rcases a with ⟨_ | s⟩
  · rfl
  · have same := (submitStep_playerView_other (s.prepared.register ex.application i)
        i j distinct s.prepared.packet).trans
          (s.prepared.register_other ex.application i j distinct)
    exact congrArg (fun v => (⟨ex.network.observe j, v, ex.receipts⟩ : app.PlayerView)) same

/-- The deterministic execution branch for one raw response in the roster. -/
def respondAt (ex : app.Execution) (i : Player) (a : app.Action) : app.Execution :=
  (activate i ex).respond app i a

def activationInput (ex : app.Execution) (i : Player) :=
  (ex.logs i, (activate i ex).observe app i)

private theorem foreign_fields (ex : app.Execution) (i j : Player) (ne : j ≠ i)
    (a : app.Action) :
    (respondAt ex i a).logs j = ex.logs j ∧
    (respondAt ex i a).application.playerView j = ex.application.playerView j ∧
    (respondAt ex i a).receipts = ex.receipts := by
  have hidden := response_hidden (activate i ex) i j ne a
  refine ⟨hidden.2, congrArg ReactiveApplication.PlayerView.application hidden.1, ?_⟩
  rcases a with ⟨_ | s⟩ <;> rfl

private theorem activationInput_eq {ex next : app.Execution} {i : Player}
    (log : next.logs i = ex.logs i)
    (localView : next.application.playerView i = ex.application.playerView i)
    (receipts : next.receipts = ex.receipts)
    (messages : (activate i next).network.observe i = (activate i ex).network.observe i) :
    activationInput next i = activationInput ex i := by
  unfold activationInput
  apply Prod.ext log
  change ReactiveApplication.PlayerView.mk _ _ _ = _
  change (⟨_, next.application.playerView i, next.receipts⟩ : app.PlayerView) =
    ⟨_, ex.application.playerView i, ex.receipts⟩
  rw [localView, receipts, messages]

open Player in
/-- On the marked branch, even the last activation has exactly the same inputs for
every preceding sequence of raw submissions. -/
theorem hidden_activation_inputs (x y c : app.Action) :
    let ex := respondAt markedRoot first x
    let ey := respondAt ex second y
    let ec := respondAt ey productCheck c
    activationInput ex second = activationInput markedRoot second ∧
    activationInput ey productCheck = activationInput markedRoot productCheck ∧
    activationInput ec equalityCheck = activationInput markedRoot equalityCheck := by
  dsimp only
  have fields (ex : app.Execution) (i j : Player) (ne : j ≠ i) (a : app.Action) :=
    foreign_fields ex i j ne a
  have f := fields markedRoot first second (by decide) x
  refine ⟨activationInput_eq f.1 f.2.1 f.2.2 ?_, ?_, ?_⟩
  · rcases x with ⟨_ | s⟩ <;> rfl
  · have a := fields markedRoot first productCheck (by decide) x
    have b := fields (respondAt markedRoot first x) second productCheck (by decide) y
    apply activationInput_eq (b.1.trans a.1) (b.2.1.trans a.2.1) (b.2.2.trans a.2.2)
    rcases x with ⟨_ | sx⟩ <;> rcases y with ⟨_ | sy⟩ <;> rfl
  · have a := fields markedRoot first equalityCheck (by decide) x
    have b := fields (respondAt markedRoot first x) second equalityCheck (by decide) y
    have d := fields (respondAt (respondAt markedRoot first x) second y) productCheck
      equalityCheck (by decide) c
    apply activationInput_eq (d.1.trans (b.1.trans a.1)) (d.2.1.trans (b.2.1.trans a.2.1))
      (d.2.2.trans (b.2.2.trans a.2.2))
    rcases x with ⟨_ | sx⟩ <;> rcases y with ⟨_ | sy⟩ <;> rcases c with ⟨_ | sc⟩ <;> rfl

open Player in
/-- The four ledger rounds from the marked prefix draw independent raw rows in roster
order. This equality retains the whole execution, including each raw response alias. -/
theorem marked_rounds (p : Player → app.Policy) :
    let row i := p i (activationInput markedRoot i).1 (activationInput markedRoot i).2
    app.runRounds builder p 4 markedRoot =
      (row first).bind fun x => (row second).bind fun y =>
        (row productCheck).bind fun c => (row equalityCheck).map fun d =>
          respondAt (respondAt (respondAt (respondAt markedRoot first x) second y)
            productCheck c) equalityCheck d := by
  let row (ex : app.Execution) i :=
    p i (activationInput ex i).1 (activationInput ex i).2
  have step (ex : app.Execution) (i : Player)
      (called : builder ex.environmentRecall (ex.observeEnvironment app) = PMF.pure (.activate i)) :
      app.round builder p ex = (row ex i).map (respondAt ex i) :=
    round_activate p i ex called
  dsimp only
  rw [ReactiveApplication.runRounds, step _ first rfl, PMF.bind_map]
  apply congrArg (PMF.bind _); funext x
  simp only [Function.comp_apply]
  rw [ReactiveApplication.runRounds, step _ second rfl, PMF.bind_map]
  have secondRow : row (respondAt markedRoot first x) second = row markedRoot second :=
    congrArg (fun pair => p second pair.1 pair.2) (hidden_activation_inputs x ⟨none⟩ ⟨none⟩).1
  rw [secondRow]
  apply congrArg (PMF.bind _); funext y
  simp only [Function.comp_apply]
  rw [ReactiveApplication.runRounds, step _ productCheck rfl, PMF.bind_map]
  have thirdRow : row (respondAt (respondAt markedRoot first x) second y) productCheck =
      row markedRoot productCheck := congrArg (fun pair => p productCheck pair.1 pair.2)
        (hidden_activation_inputs x y ⟨none⟩).2.1
  rw [thirdRow]
  apply congrArg (PMF.bind _); funext c
  simp only [Function.comp_apply]
  rw [ReactiveApplication.runRounds, step _ equalityCheck rfl, PMF.bind_map]
  have lastRow := congrArg (fun pair => p equalityCheck pair.1 pair.2)
    (hidden_activation_inputs x y c).2.2
  change _ = row markedRoot equalityCheck at lastRow
  rw [show row (respondAt (respondAt (respondAt markedRoot first x) second y)
    productCheck c) equalityCheck = row markedRoot equalityCheck from lastRow]
  rfl

/-- Any rational activation, including arbitrary splits among raw aliases, induces
a rational send probability after grouping its responses by transmission. -/
def sendRate {i : Player} (policy : RationalMenuPolicy raw i)
    (past : List app.PlayerEntry) (view : app.PlayerView) : Set.Icc (0 : ℝ) 1 :=
  let μ := ((policy.compile past view).law).map fun a => a.transmission.isSome
  ⟨(μ true).toReal, ENNReal.toReal_nonneg, pmf_toReal_apply_le_one _ _⟩

theorem rational_sendRate {i : Player} (policy : RationalMenuPolicy raw i)
    (past : List app.PlayerEntry) (view : app.PlayerView) :
    ∃ q : ℚ, (sendRate policy past view).val = q :=
  ((policy.compile past view).finiteRational.map (fun a => a.transmission.isSome)).mass true

theorem rational_activations_not_stage_nash (policies : ∀ i, RationalMenuPolicy raw i)
    (past : Player → List app.PlayerEntry) (view : Player → app.PlayerView) :
    ¬ IsNash stage (euPreference reward) (fun i => sendRate (policies i) (past i) (view i)) := by
  intro eqm
  obtain ⟨q, eq⟩ := rational_sendRate (policies .first) (past .first) (view .first)
  exact (irrational_of_nash _ eqm).2.2 ⟨q, eq.symm⟩

end Vegas.Examples.OffPathAudit
