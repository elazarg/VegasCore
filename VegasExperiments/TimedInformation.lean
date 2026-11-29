module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TimedRuntime
public import Interaction.ReactiveOwnPlay

@[expose] public section

/-! # Finite timed histories and decision recall -/

noncomputable section

namespace VegasExperiments.TimedRuntime

open Interaction GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability ReactiveApplication

variable {Player : Type} [DecidableEq Player] (app : ReactiveApplication Player)
  (delivery : Delivery app) (initial : PMF app.State) (horizon : Nat)
  (scheduler : app.Scheduler) (menu : app.ResponseMenu)

local notation "timed" => menuProtocol app delivery initial horizon scheduler menu
local notation "model" => information app delivery initial horizon scheduler menu
local notation "reference" => menu.protocol initial horizon scheduler
local notation "referenceModel" => menu.information initial horizon scheduler

variable (cover : ∀ {state : app.ProtocolState},
  (menu.protocol initial horizon scheduler).Trace state →
  ∀ joint : Player → Option app.Action,
    (transition app delivery initial horizon scheduler state joint).support ⊆
      (app.transition initial horizon scheduler state joint).support)

/-- Timed menu histories are genuine menu histories in the support envelope. -/
def referenceMenuTrace : ∀ {state}, (timed).Trace state → (reference).Trace state
  | _, .start => .start
  | _, .extend prior joint legal realized =>
      let recovered := referenceMenuTrace prior
      .extend recovered joint legal (cover recovered joint realized)

theorem referenceMenuTrace_injective {state} :
    Function.Injective (referenceMenuTrace app delivery initial horizon scheduler menu
      cover (state := state)) := by
  intro first second same
  induction first with
  | start => cases second <;> cases same; rfl
  | extend prior joint legal realized ih =>
      cases second with
      | start => cases same
      | extend other otherJoint otherLegal otherRealized =>
          simp only [referenceMenuTrace, Trace.extend.injEq] at same
          rcases same with ⟨rfl, priorEq, jointEq⟩
          cases ih (eq_of_heq priorEq)
          cases jointEq
          rfl

theorem referenceMenuTrace_length {state}
    (trace : (timed).Trace state) :
    (referenceMenuTrace app delivery initial horizon scheduler menu cover trace).length =
      trace.length := by
  induction trace with
  | start => rfl
  | extend prior joint legal realized ih =>
    simpa only [referenceMenuTrace, Trace.length] using congrArg Nat.succ ih

include cover in
theorem bounded : (timed).BoundedHorizon (2 * horizon + 1) := by
  intro state trace enough
  let embedded := referenceMenuTrace app delivery initial horizon scheduler menu cover trace
  have same := referenceMenuTrace_length app delivery initial horizon scheduler menu cover trace
  apply menu.bounded initial horizon scheduler state embedded
  exact same ▸ enough

/-- State, history, and individual actions all survive the reference
embedding. This embedding makes no claims about probabilities. -/
def referenceMenuHistory : (timed).History ↪ (reference).History where
  toFun history := ⟨history.state,
    referenceMenuTrace app delivery initial horizon scheduler menu cover history.trace⟩
  inj' := by
    rintro ⟨first, firstTrace⟩ ⟨second, secondTrace⟩ same
    have stateEq : first = second := congrArg History.state same
    subst second
    have traceEq := (History.mk.inj same).2
    have equal := referenceMenuTrace_injective app delivery initial horizon scheduler menu
      cover (eq_of_heq traceEq)
    cases equal
    rfl

include cover in
theorem finiteHistory [Finite (reference).History] : Finite (timed).History :=
  Finite.of_injective _ (referenceMenuHistory app delivery initial horizon scheduler menu
    cover).injective

include cover in
theorem ownPlay_reference (who : Player) {state} (trace : (timed).Trace state) :
    (referenceModel).ownPlay who
      (referenceMenuTrace app delivery initial horizon scheduler menu cover trace) =
      (model).ownPlay who trace := by
  change (menu.signals initial horizon scheduler).ownPlay who _ =
    (signals app delivery initial horizon scheduler menu).ownPlay who trace
  induction trace with
  | start => rfl
  | extend prior joint legal realized ih =>
      simp only [referenceMenuTrace, InfoSignals.ownPlay_extend, ih]
      cases joint who with
      | none => rfl
      | some response => rw [menu.info, infoOf]

include cover in
/-- The timed callback retains the canonical own-play recall at every
decision site, including zero-probability sites. -/
theorem decisionRecall : (model).DecisionRecall := by
  intro who site left right
  let project := referenceMenuHistory app delivery initial horizon scheduler menu cover
  have read (history : (timed).History) :
      (referenceModel).infoOf who (project history).trace =
        (model).infoOf who history.trace := by
    change (menu.signals initial horizon scheduler).infoOf who (project history).trace =
      (signals app delivery initial horizon scheduler menu).infoOf who history.trace
    rw [menu.info, infoOf]
    rfl
  have observed : (referenceModel).IsDecisionInfo who site.1 := by
    obtain ⟨witness, running, action, legal⟩ := site.2
    exact ⟨⟨project witness.1, (read witness.1).trans witness.2⟩, running, action, legal⟩
  let represented : (referenceModel).InformationSite who := ⟨site.1, observed⟩
  have own := (menu.decisionRecall initial horizon scheduler) who represented
    ⟨project left.1, (read left.1).trans left.2⟩
    ⟨project right.1, (read right.1).trans right.2⟩
  rw [← ownPlay_reference app delivery initial horizon scheduler menu cover who left.1.trace,
    ← ownPlay_reference app delivery initial horizon scheduler menu cover who right.1.trace]
  exact own

end VegasExperiments.TimedRuntime
