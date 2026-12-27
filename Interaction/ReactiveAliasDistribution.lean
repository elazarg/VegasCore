module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveAliasStrategy
public import GameTheory.Protocol.Randomized
public import GameTheory.Protocol.Information
public import GameTheoryExtensions.Protocol.JointDistribution

@[expose] public section

/-! # Exact history distributions for response normalization

Any raw profile whose local choice laws project to a normalized profile has
the same projected canonical-history law. This applies to the common alias
perturbations and to selectors used to analyze one decision information fiber.
-/

noncomputable section

namespace Interaction.ReactiveApplication.SubmissionNormalization

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] {app : ReactiveApplication Principal}
  (normal : app.SubmissionNormalization) (raw : app.ResponseMenu)
  (stable : ∀ who past view,
    raw.actions who (normal.logs who past) view = raw.actions who past view)
  (initial : PMF app.State) (horizon : Nat) (builder : app.Builder)

def optionChoice (who : Principal) (observed : app.Info) (chosen : Option app.Action) :
    Option app.Action :=
  match observed with
  | none => chosen
  | some data => chosen.map (normal.action who data.1 data.2)

theorem choice_val (who : Principal) (observed : app.Info)
    (chosen : (raw.information initial horizon builder).Choice who observed) :
    (normal.choice raw stable initial horizon builder who observed chosen).1 =
      normal.optionChoice who observed chosen.1 := by
  cases observed <;> rfl

theorem choice_val_joint (before : app.ProtocolState) (who : Principal)
    (chosen : (raw.information initial horizon builder).Choice who (app.observe who before)) :
    (normal.choice raw stable initial horizon builder who (app.observe who before) chosen).1 =
      normal.joint before (fun _ => chosen.1) who := by
  rw [normal.choice_val]
  cases before with
  | none => rfl
  | some control =>
      by_cases active : control.actor = some who
      · simp only [optionChoice, observe, active, ↓reduceIte]
        rfl
      · have chosenNone : chosen.1 = none := by
          have member := chosen.2
          simpa only [observe, active, ↓reduceIte, ResponseMenu.information,
            Set.mem_singleton_iff] using member
        simp only [optionChoice, observe, active, ↓reduceIte, chosenNone, joint, Option.map_none]

variable (onLedger : ∀ who, (raw.information initial horizon builder).BehavioralPolicy who)
  (source : ∀ who, ((normal.menu raw).information initial horizon builder).BehavioralPolicy who)
  (projects : ∀ who observed, (onLedger who observed).map
    (normal.choice raw stable initial horizon builder who observed) =
      source who (normal.info who observed))

include projects in
theorem joint_marginal_projection {before}
    (prior : (raw.protocol initial horizon builder).Trace before) (who : Principal) :
    (((onLedger who ((raw.information initial horizon builder).infoOf who prior)).map
      Subtype.val).map (fun action => normal.joint before (fun _ => action) who)) =
      (source who (((normal.menu raw).information initial horizon builder).infoOf who
        (normal.trace raw stable initial horizon builder prior))).map Subtype.val := by
  let ledgerOptions (observed : app.Info) := (onLedger who observed).map Subtype.val
  let sourceOptions (observed : app.Info) := (source who observed).map Subtype.val
  change (ledgerOptions ((raw.signals initial horizon builder).infoOf who prior)).map _ =
    sourceOptions (((normal.menu raw).signals initial horizon builder).infoOf who _)
  rw [raw.info, ResponseMenu.info]
  dsimp only [ledgerOptions, sourceOptions]
  calc
    _ = (onLedger who (app.observe who before)).map (fun chosen =>
        (normal.choice raw stable initial horizon builder who (app.observe who before)
          chosen).1) := by
      rw [PMF.map_comp]
      congr 1
      funext chosen
      exact (normal.choice_val_joint raw stable initial horizon builder before who chosen).symm
    _ = ((onLedger who (app.observe who before)).map
        (normal.choice raw stable initial horizon builder who (app.observe who before))).map
          Subtype.val := (PMF.map_comp ..).symm
    _ = (source who (normal.info who (app.observe who before))).map Subtype.val := by
      rw [projects]
    _ = _ := congrArg (fun observed => (source who observed).map Subtype.val)
      (normal.state_observe before who).symm

def legalJoint (before : app.ProtocolState)
    (choices : {choices // (raw.protocol initial horizon builder).Legal before choices}) :
    {choices // ((normal.menu raw).protocol initial horizon builder).Legal
      (normal.state before) choices} :=
  ⟨normal.joint before choices.1,
    normal.legal_joint raw stable initial horizon builder before choices.1 choices.2⟩

variable [Finite Principal]

include projects in
theorem behavioralJoint_projection {before}
    (prior : (raw.protocol initial horizon builder).Trace before)
    (running : ¬ (raw.protocol initial horizon builder).terminal before) :
    ((raw.information initial horizon builder).behavioralJoint onLedger prior running).map
        (normal.legalJoint raw stable initial horizon builder before) =
      ((normal.menu raw).information initial horizon builder).behavioralJoint source
        (normal.trace raw stable initial horizon builder prior)
        ((normal.state_terminal before).not.mpr running) := by
  let : Fintype Principal := Fintype.ofFinite Principal
  apply pmf_map_injective Subtype.val_injective
  rw [PMF.map_comp, InformationModel.behavioralJoint_map_val_eq_product]
  change (((raw.information initial horizon builder).behavioralJoint onLedger prior running).map
      (fun choices => normal.joint before choices.1)) = _
  calc
    _ = (((raw.information initial horizon builder).behavioralJoint onLedger prior running).map
        Subtype.val).map (normal.joint before) := (PMF.map_comp ..).symm
    _ = (independentProduct fun who =>
        (onLedger who ((raw.information initial horizon builder).infoOf who prior)).map
          Subtype.val).map (normal.joint before) := by
      rw [InformationModel.behavioralJoint_map_val_eq_product]
    _ = independentProduct (fun who =>
        ((onLedger who ((raw.information initial horizon builder).infoOf who prior)).map
          Subtype.val).map (fun action => normal.joint before (fun _ => action) who)) := by
      conv_rhs => rw [← independentProduct_map]
      congr 1
      funext choices who
      cases before <;> rfl
    _ = _ := congrArg independentProduct (funext fun who =>
      normal.joint_marginal_projection raw stable initial horizon builder onLedger source
        projects prior who)

omit [Finite Principal] in
theorem extension_projection
    (current : (raw.protocol initial horizon builder).History)
    (choices : {choices // (raw.protocol initial horizon builder).Legal current.state choices}) :
    (((raw.protocol initial horizon builder).step current.state choices).bindOnSupport
      (fun _next realized => PMF.pure (current.extend choices.2 realized))).map
        (normal.history raw stable initial horizon builder) =
      (((normal.menu raw).protocol initial horizon builder).step (normal.state current.state)
        (normal.legalJoint raw stable initial horizon builder
          current.state choices)).bindOnSupport
          (fun _next realized => PMF.pure
            ((normal.history raw stable initial horizon builder current).extend
              (normal.legalJoint raw stable initial horizon builder current.state choices).2
              realized)) := by
  have valid := app.history_inputRecall initial horizon builder
    (raw.toRawTrace initial horizon builder current.trace)
  have law := normal.state_transition initial horizon builder current.state choices.1 valid
  let mapped := normal.legalJoint raw stable initial horizon builder current.state choices
  let continuation (next : app.ProtocolState)
      (realized : next ∈ ((app.transition initial horizon builder current.state choices.1).map
        normal.state).support) :=
    PMF.pure ((normal.history raw stable initial horizon builder current).extend mapped.2
      (by rw [law] at realized; exact realized))
  rw [map_bindOnSupport]
  simp only [PMF.pure_map]
  calc
    _ = ((app.transition initial horizon builder current.state choices.1).map
        normal.state).bindOnSupport continuation := by
      rw [bindOnSupport_map]
      apply bindOnSupport_congr _
      intro next realized
      rfl
    _ = _ := bindOnSupport_congr_measure law _ _ (fun _ _ _ => rfl)

include projects in
theorem oneStep_projection (current : (raw.protocol initial horizon builder).History) :
    ((raw.information initial horizon builder).runBehavioralFrom onLedger 1 current).map
        (normal.history raw stable initial horizon builder) =
      ((normal.menu raw).information initial horizon builder).runBehavioralFrom source 1
        (normal.history raw stable initial horizon builder current) := by
  by_cases stopped : (raw.protocol initial horizon builder).terminal current.state
  · rw [(raw.information initial horizon builder).runBehavioralFrom_of_terminal onLedger 1
      stopped,
      ((normal.menu raw).information initial horizon builder).runBehavioralFrom_of_terminal
        (h := normal.history raw stable initial horizon builder current) source 1
        ((normal.state_terminal current.state).mpr stopped), PMF.pure_map]
  · rw [(raw.information initial horizon builder).runBehavioralFrom_succ_of_not_terminal
      onLedger 0 stopped,
      InformationModel.runBehavioralFrom_succ_of_not_terminal
        ((normal.menu raw).information initial horizon builder)
        (h := normal.history raw stable initial horizon builder current) source 0
        ((normal.state_terminal current.state).not.mpr stopped), PMF.map_bind]
    let continuation (choices : {choices //
        ((normal.menu raw).protocol initial horizon builder).Legal
          (normal.state current.state) choices}) :=
      (((normal.menu raw).protocol initial horizon builder).step
        (normal.state current.state) choices).bindOnSupport fun _next realized =>
          PMF.pure ((normal.history raw stable initial horizon builder current).extend
            choices.2 realized)
    calc
      _ = ((raw.information initial horizon builder).behavioralJoint onLedger current.trace
          stopped).bind (fun choices => continuation
            (normal.legalJoint raw stable initial horizon builder current.state choices)) := by
        apply bind_congr_on_support _
        intro choices _
        exact normal.extension_projection raw stable initial horizon builder current choices
      _ = (((raw.information initial horizon builder).behavioralJoint onLedger current.trace
          stopped).map (normal.legalJoint raw stable initial horizon builder current.state)).bind
            continuation := by
        rw [PMF.bind_map]
        rfl
      _ = _ := by
        rw [normal.behavioralJoint_projection raw stable initial horizon builder
          onLedger source projects current.trace stopped]
        rfl

include projects in
/-- Exact projection of every finite canonical-history continuation, from
arbitrary legal starting histories and under arbitrary projecting profiles. -/
theorem runBehavioral_projection (fuel : Nat)
    (current : (raw.protocol initial horizon builder).History) :
    ((raw.information initial horizon builder).runBehavioralFrom onLedger fuel current).map
        (normal.history raw stable initial horizon builder) =
      ((normal.menu raw).information initial horizon builder).runBehavioralFrom source fuel
        (normal.history raw stable initial horizon builder current) := by
  apply ExecutionProtocol.runRandomizedFor_map_of_oneStep
  exact normal.oneStep_projection raw stable initial horizon builder onLedger source projects

end Interaction.ReactiveApplication.SubmissionNormalization
