module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.ClearRegularity
public import Vegas.Game.OnePacket.Incentives.MainActivation
public import Interaction.ReactiveConditionedMenu
public import GameTheoryExtensions.Analysis.Protocol.StoppedHistoryInvariant

@[expose] public section

/-! # Source regularity on supported one-packet prefixes -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "app" => application setup timeouts leaks
local notation "initial" => initialDistribution setup
local notation "menu" => bounds.onePacketMenu timeouts leaks
local notation "protocol" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "model" => onePacketInformation setup timeouts leaks bounds horizon scheduler

local notation "regular" => RegularTrace setup timeouts leaks bounds horizon scheduler
local notation "mainTrace" => MainActivationTraceAfter setup timeouts leaks bounds horizon scheduler

/-- Before public default or focal source debt, matching the canonical
support at reached foreign callbacks keeps both source regularity and the
record of source-main first responses. The callback proof may use these
properties of the history already reached. -/
theorem regular_and_main_of_supported_clear_notOwed (wellFormed : setup.WellFormed)
    (source : setup.intendedModel.BehavioralAssessment) (focal : Player)
    (profile : Profile (model).behavioralSignature)
    (canonical : ∀ elapsed (history : (protocol).History),
      history ∈ ((model).runBehavioral profile elapsed).support →
      ¬ (protocol).terminal history.state →
      ∀ (owner : Player), owner ≠ focal →
      ∀ (remaining : Nat) (execution : (app).Execution),
      history.state = some ⟨remaining, some owner, execution⟩ →
      ∀ point, decodedPoint setup execution.application.config = some point →
      ProtocolState.Intended setup.program point →
      execution.application.config.defaulted = ∅ →
      (∀ found, decodedPoint setup execution.application.config = some found →
        ¬ ProtocolState.OwesFailure focal setup.program found) →
      regular source focal history.trace → mainTrace source focal 0 history.trace →
      (profile owner ((model).infoOf owner history.trace)).support ⊆
        (honestChoice setup timeouts leaks bounds initial horizon scheduler source owner
          ((model).infoOf owner history.trace)).support) :
    ∀ elapsed (history : (protocol).History),
      history ∈ ((model).runBehavioral profile elapsed).support →
      ∀ control : (app).Control, history.state = some control →
      control.execution.application.config.defaulted = ∅ →
      (∀ point, decodedPoint setup control.execution.application.config = some point →
        ¬ ProtocolState.OwesFailure focal setup.program point) →
      regular source focal history.trace ∧ mainTrace source focal 0 history.trace := by
  classical
  let property := fun history : (protocol).History =>
    ∀ control : (app).Control, history.state = some control →
      control.execution.application.config.defaulted = ∅ →
      (∀ point, decodedPoint setup control.execution.application.config = some point →
        ¬ ProtocolState.OwesFailure focal setup.program point) →
      regular source focal history.trace ∧ mainTrace source focal 0 history.trace
  apply (model).runBehavioralFrom_support_history_induction profile (protocol).initHistory
    property
  · intro _ state
    cases state
  intro elapsed history visited beforeRegular running next supported
  rw [(model).runBehavioralFrom_succ_of_not_terminal profile 0 running,
    PMF.mem_support_bind_iff] at supported
  obtain ⟨draw, chosen, stepped⟩ := supported
  rw [PMF.mem_support_bindOnSupport_iff] at stepped
  obtain ⟨target, realized, reached⟩ := stepped
  change next ∈ (PMF.pure _).support at reached
  rw [PMF.mem_support_pure_iff] at reached
  subst next
  intro after afterState clear notOwed
  change target = some after at afterState
  subst target
  rcases history with ⟨state, trace⟩
  cases state with
  | none =>
      have atRoot := (menu).trace_at_root trace
      subst trace
      exact ⟨⟨trivial, trivial⟩, ⟨trivial, fun _ => trivial⟩⟩
  | some before =>
      have beforeClear : before.execution.application.config.defaulted = ∅ := by
        have grows := reactive_protocol_defaulted_mono timeouts leaks initial horizon scheduler
          before after draw.1 realized
        exact Finset.subset_empty.mp (clear ▸ grows)
      have noDebt := notOwes_of_transition trace draw.1 realized notOwed
      obtain ⟨priorRegular, priorMain⟩ := beforeRegular before rfl beforeClear noDebt
      have steps :
          RegularStep setup timeouts leaks bounds horizon scheduler source focal
            (some before) draw.1 (some after) ∧
          MainActivationStep setup timeouts leaks bounds horizon scheduler source focal
            (some before) draw.1 := by
        rcases before with ⟨remaining, actor, execution⟩
        cases actor with
        | none =>
          constructor
          · intro _ acts
            cases acts
          · intro _ acts
            cases acts
        | some owner =>
          by_cases same : owner = focal
          · subst owner
            exact ⟨fun _ acts foreign => (foreign (Option.some.inj acts).symm).elim,
              fun _ acts foreign => (foreign (Option.some.inj acts).symm).elim⟩
          obtain ⟨point, decoded, intended⟩ :=
            intended_of_clear_regular_notOwes wellFormed source focal trace beforeClear priorRegular
              noDebt
          have law := canonical elapsed ⟨_, trace⟩ visited running owner same remaining execution
            rfl point decoded intended beforeClear noDebt priorRegular priorMain
          have marginal : draw.1 ∈
              (((model).behavioralJoint profile trace running).map Subtype.val).support :=
            (PMF.mem_support_map_iff _ _ _).mpr ⟨draw, chosen, rfl⟩
          rw [(model).behavioralJoint_map_val_eq_product, independentProduct_support_iff]
            at marginal
          have honestDraw : draw.1 owner ∈
              ((honestChoice setup timeouts leaks bounds initial horizon scheduler source owner
                ((model).infoOf owner trace)).map Subtype.val).support := by
            obtain ⟨choice, selected, value⟩ := (PMF.mem_support_map_iff _ _ _).mp (marginal owner)
            exact (PMF.mem_support_map_iff _ _ _).mpr ⟨choice, law selected, value⟩
          obtain ⟨response, acts, offered, _, info⟩ :=
            onePacket_response_step trace draw.1 draw.2 realized _ after rfl rfl rfl
          rw [info, acts] at honestDraw
          obtain ⟨choice, main, value⟩ := (PMF.mem_support_map_iff _ _ _).mp honestDraw
          have responseEq : responseChoice setup timeouts leaks bounds initial horizon scheduler
              owner (some (execution.logs owner, execution.observe (app) owner)) response =
                choice := by
            apply Subtype.ext
            rw [value]
            simp [responseChoice, offered]
          have canonicalResponse : responseChoice setup timeouts leaks bounds initial horizon
              scheduler owner (some (execution.logs owner, execution.observe (app) owner))
              ((draw.1 owner).getD ⟨none⟩) ∈
              (honestChoice setup timeouts leaks bounds initial horizon scheduler source owner
                (some (execution.logs owner, execution.observe (app) owner))).support := by
            rwa [acts, Option.getD_some, responseEq]
          refine ⟨regularStep_of_clear_regular_main wellFormed source focal owner trace
            beforeClear priorRegular noDebt draw.1 draw.2 after realized canonicalResponse, ?_⟩
          intro other active _ _
          cases Option.some.inj active
          exact canonicalResponse
      exact ⟨⟨priorRegular, steps.1⟩, ⟨priorMain, fun _ => steps.2⟩⟩

end Vegas
