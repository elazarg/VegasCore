module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.FirstTurnReferenceResponse
public import Vegas.Game.OnePacket.Incentives.SupportedRegularity

@[expose] public section

/-! # First-turn reference play before default and source debt -/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

local notation "app" => application setup timeouts leaks
local notation "initial" => initialDistribution setup
local notation "protocol" => onePacketProtocol setup timeouts leaks bounds horizon scheduler
local notation "model" => onePacketInformation setup timeouts leaks bounds horizon scheduler
local notation "reference" => firstTurnOnePacketProfile (bounds := bounds)
  (horizon := horizon) (scheduler := scheduler)

local notation "regular" => RegularTrace setup timeouts leaks bounds horizon scheduler
local notation "mainTrace" => MainActivationTraceAfter setup timeouts leaks bounds horizon scheduler

omit [Fintype Player] in
private theorem bindingValues_covered (covers : bounds.CoversOutputValues) :
    bounds.CoversBindingValues := by
  intro event
  have values := covers event
  cases layout : setup.informationGraph.outputLayout event <;>
    first | trivial | simpa only [layout] using values

private theorem nonlate_of_reference_main_prefix
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound)
    (intended : setup.intendedModel.BehavioralAssessment) (focal owner : Player)
    (foreign : owner ≠ focal) {remaining : Nat} {execution : (app).Execution}
    (trace : (protocol).Trace (some ⟨remaining, some owner, execution⟩))
    (clear : execution.application.config.defaulted = ∅)
    (notOwed : ∀ point, decodedPoint setup execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point)
    (priorRegular : regular intended focal trace) (priorMain : mainTrace intended focal 0 trace) :
    ¬ LateDelivery setup timeouts leaks owner ((model).infoOf owner trace) := by
  simp only [onePacket_infoOf, ReactiveApplication.observe, ↓reduceIte]
  apply nonlate_of_main_first_responses wellFormed covers capacity intended focal owner foreign
    (fun control before _ => opportunity control
      ((bounds.onePacketMenu timeouts leaks).toRawTrace initial horizon scheduler before))
    timely _ trace clear priorRegular notOwed
  intro _ prior joint legal _ realized isPrefix _ _ _ _
  exact mainActivationStep_of_tracePrefix intended focal 0 prior joint legal realized isPrefix
    priorMain (Nat.zero_le _)

/-- On unilateral first-turn reference play, an opponent's earlier timely
first response already submitted for any still-ready event. This gives both
source regularity and canonical first responses until public default or focal
debt, even in services that allow repeated callbacks. -/
theorem firstTurnOnePacket_regular_and_main_before_default_or_debt
    (wellFormed : setup.WellFormed) (covers : bounds.CoversOutputValues)
    (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (intended : setup.intendedModel.BehavioralAssessment) (focal : Player)
    (replacement : (model).BehavioralPolicy focal)
    (elapsed : Nat) (history : (protocol).History)
    (visited : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature) (reference bound turns intended.strategy)
        focal replacement) elapsed).support)
    (control : (app).Control) (state : history.state = some control)
    (clear : control.execution.application.config.defaulted = ∅)
    (notOwed : ∀ point, decodedPoint setup control.execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point) :
    regular intended focal history.trace ∧ mainTrace intended focal 0 history.trace := by
  let profile := Profile.update (sig := (model).behavioralSignature)
    (reference bound turns intended.strategy) focal replacement
  apply regular_and_main_of_supported_clear_notOwed wellFormed intended focal profile
    _ elapsed history visited control state clear notOwed
  intro atFuel before supported _ owner foreign remaining execution here point read main
    beforeClear noDebt priorRegular priorMain
  rcases before with ⟨last, trace⟩
  change last = some ⟨remaining, some owner, execution⟩ at here
  subst last
  obtain ⟨rank, ordered, decoded⟩ := decodedPoint_isPrefix read
  have nonlate := nonlate_of_reference_main_prefix wellFormed covers capacity opportunity timely
    intended focal owner foreign trace beforeClear noDebt priorRegular priorMain
  have agrees := firstTurnOnePacket_eq_honestChoice_at_intended_unilateral_callback intended
    (bindingValues_covered covers) coversInputs capacity opportunity timely turns focal
    replacement atFuel ⟨_, trace⟩
    supported owner foreign rfl rank ordered point decoded main nonlate
  simp only [profile, Profile.update_of_ne _ _ foreign, agrees]
  exact fun _ member => member

/-- Before public default or focal debt, nondeviators' active laws coincide
with those of the faithful assessment on the entire unilateral run. -/
theorem firstTurnOnePacket_agrees_before_default_or_debt
    (wellFormed : setup.WellFormed)
    {intended : setup.intendedModel.BehavioralAssessment} {native : (model).BehavioralAssessment}
    (fidelity : OnePacketAssessmentFidelity setup timeouts leaks bounds horizon scheduler
      intended native)
    (covers : bounds.CoversOutputValues) (coversInputs : bounds.CoversInputValues)
    (capacity : ∀ player, bindingEventCount setup.informationGraph player < bounds.candidateCount)
    {delay bound : setup.informationGraph.EventId → Nat}
    (opportunity : Opportunity timeouts leaks initial horizon scheduler delay)
    (timely : AsyncTimely timeouts delay bound) (turns : Nat)
    (focal : Player) (replacement : (model).BehavioralPolicy focal)
    (elapsed : Nat) (history : (protocol).History)
    (visited : history ∈ ((model).runBehavioral
      (Profile.update (sig := (model).behavioralSignature) (reference bound turns intended.strategy)
        focal replacement) elapsed).support)
    (running : ¬ (protocol).terminal history.state)
    (who : Player) (foreign : who ≠ focal)
    {remaining : Nat} {execution : (app).Execution}
    (state : history.state = some ⟨remaining, some who, execution⟩)
    (clear : execution.application.config.defaulted = ∅)
    (notOwed : ∀ point, decodedPoint setup execution.application.config = some point →
      ¬ ProtocolState.OwesFailure focal setup.program point) :
    reference bound turns intended.strategy who ((model).infoOf who history.trace) =
      native.strategy who ((model).infoOf who history.trace) := by
  obtain ⟨priorRegular, priorMain⟩ :=
    firstTurnOnePacket_regular_and_main_before_default_or_debt wellFormed covers coversInputs
      capacity opportunity timely turns intended focal replacement elapsed history visited _ state
      clear notOwed
  rcases history with ⟨last, trace⟩
  change last = some ⟨remaining, some who, execution⟩ at state
  subst last
  obtain ⟨point, decoded, main⟩ :=
    intended_of_clear_regular_notOwes wellFormed intended focal trace clear priorRegular notOwed
  obtain ⟨rank, ordered, read⟩ := decodedPoint_isPrefix decoded
  exact firstTurnOnePacket_agrees_at_intended_unilateral_callback wellFormed fidelity
    (bindingValues_covered covers) coversInputs capacity opportunity timely turns focal
    replacement elapsed ⟨_, trace⟩ visited
    running who foreign rfl rank ordered point read main
    (nonlate_of_reference_main_prefix wellFormed covers capacity opportunity timely intended
      focal who foreign trace clear notOwed priorRegular priorMain)

end Vegas
