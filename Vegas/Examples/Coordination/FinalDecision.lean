module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.CertifiedBinding
public import Vegas.Examples.Coordination.Settlement
public import Interaction.ReactiveCommittedRecall
public import GameTheoryExtensions.Analysis.Protocol.SequentialSupportInvariant

@[expose] public section

/-! # Optimal responses at the final useful venue opening -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open Interaction EventGraphRuntime GameTheory GameTheory.Protocol GameTheory.Enforcement
  GameTheory.Protocol.InformationModel OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon scheduler
local notation "bound" => ReactiveApplication.ResponseMenu.bounded (raw) initial horizon scheduler
local notation "base" => disqualificationBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

/-- At this view the owner knows the opening, its associated handle, and that
the current callback is the last one allowing timely inclusion. -/
structure FinalOpening (who : Player) (candidate : Handle compiled) (bit : Bool)
    (view : app.PlayerView) : Prop where
  owned : candidate.1 = who
  ready : view.application.publicView.EventReady (publicationEvent who)
  associated : view.application.publicView.accepted (venueBinding who).field = some candidate
  known : view.application.candidates candidate.2 = .openable ⟨.bool, bit⟩
  last : ∃ entered, view.application.publicView.activatedAt (publicationEvent who) = some entered ∧
    view.application.publicView.clock = PeriodicService.lastTimelyCycle (entered + 6)

def SendsOpening (who : Player) (candidate : Handle compiled) (bit : Bool) (x : app.Action) :
    Prop := ∃ material, x.transmission = some material ∧
      material.call.packet = .opening (publicationEvent who) candidate ⟨.bool, bit⟩

open Classical in
/-- Across the entire information set, committing to a response at the final
opening fixes survival. The terminal recall also contains all earlier emissions. -/
theorem FinalOpening.after_choice {who : Player} {candidate : Handle compiled} {bit : Bool}
    {view : app.PlayerView} (opens : FinalOpening who candidate bit view)
    (profile : Profile (model).behavioralSignature) (site : (model).InformationSite who)
    (past : List app.PlayerEntry) (observed : site.1 = some (past, view))
    (choice : (model).Choice who site.1) (x : app.Action) (acts : choice.1 = some x)
    (h : (model).InformationHistory who site.1) (final : ((raw).protocol initial horizon
      scheduler).History)
    (supported : final ∈ ((model).runBehavioralTerminalFrom (bound).wellFoundedHistories
      (Profile.update (sig := (model).behavioralSignature) profile who
        ((profile who).commit site.1 choice)) h.1).support) :
    ∃ c, final.state = some c ∧ app.terminal (some c) ∧
      app.outputs past ⊆ c.execution.network.inputs ∧
      (who ∉ c.execution.application.config.disqualified ↔ SendsOpening who candidate bit x) := by
  obtain ⟨n, e, current, logs, viewEq⟩ := (raw).information_control initial horizon scheduler
    who site past view observed h
  obtain ⟨c, state, stopped, kept⟩ := (raw).committed_terminal_recall initial horizon scheduler
    profile who site choice x acts h n e current final supported
  have legal := state ▸ (raw).toRawTrace initial horizon scheduler final.trace
  let entry := respondEntry rt leaks e who x
  have appended : (e.respond app who x).logs who = e.logs who ++ [entry] := by
    rw [respond_recall, ite_eq_left rfl]
    rfl
  rw [appended, logs] at kept
  have member := kept.subset (List.mem_append_right past (List.mem_singleton_self entry))
  refine ⟨c, state, stopped, ?_, ?_⟩
  · intro msg earlier
    obtain ⟨old, inside, sent⟩ := List.mem_filterMap.mp earlier
    have later : msg ∈ app.outputs (c.execution.logs who) := List.mem_filterMap.mpr
      ⟨old, kept.subset (List.mem_append_left _ inside), sent⟩
    rw [← app.history_inputRecall initial horizon scheduler legal who] at later
    exact (List.mem_filter.mp later).1
  · rw [← viewEq] at opens
    obtain ⟨owned, ready, associated, known, entered, stamp, last⟩ := opens
    have live := survives_iff_final_opening c legal stopped who candidate bit owned entry member
      ready associated known entered stamp last
    exact live.trans (respondEntry_sends_iff e who x _ (publicationEvent who) rfl ready)

open Classical in
/-- After her certified binding, sequential rationality excludes every response
that misses Alice's last available opening. The conclusion covers information
sets of zero assessment probability and every nominal deposit. -/
theorem final_disclosure_choice {bit : Bool} {view : app.PlayerView}
    (opens : FinalOpening even (even, .prepared 0) bit view)
    {gross : app.ProtocolState → Player → ℝ} (opening : SenderOpeningPayoff gross)
    (deposit : Player → ℝ) (assessment : (model).BehavioralAssessment)
    (rational : assessment.IsSequentiallyRational (bound).wellFoundedHistories
      (fun i h => TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state i))
    (site : (model).InformationSite even) (past : List app.PlayerEntry)
    (observed : site.1 = some (past, view)) (certified : bindingMessage bit ∈ app.outputs past)
    (choice : (model).Choice even site.1) (x : app.Action) (acts : choice.1 = some x)
    (misses : ¬ SendsOpening even (even, .prepared 0) bit x) :
    choice ∉ (assessment.strategy even site.1).support := by
  let candidate : Handle compiled := (even, .prepared 0)
  let packet : Payload compiled := .opening (publicationEvent even) candidate ⟨.bool, bit⟩
  let material : app.Submission := ⟨⟨packet, none⟩, .none⟩
  let response : app.Action := ⟨some material⟩
  have permitted : response ∈ (raw).actions even past view := by
    rw [MessageBounds.rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem]
    apply (bounds.submissions_mem ..).mpr
    exact ⟨⟨⟨by change 0 < 2; decide, Finset.mem_image_of_mem _ (Finset.mem_univ bit)⟩, trivial⟩,
      trivial⟩
  let good : (model).Choice even site.1 := ⟨some response, by
    rw [observed]
    exact ⟨response, permitted, rfl⟩⟩
  let payoff := fun h : ((raw).protocol initial horizon scheduler).History =>
    TerminalAudit.utility gross app.stateTraffic (audit) deposit h.state even
  let charge := deposit even / 4
  have compare (action : (model).Choice even site.1) (physical : app.Action)
      (chosen : action.1 = some physical) (h : (model).InformationHistory even site.1)
      (final : ((raw).protocol initial horizon scheduler).History)
      (played : final ∈ ((model).runBehavioralTerminalFrom (bound).wellFoundedHistories
        (Profile.update (sig := (model).behavioralSignature) assessment.strategy even
          ((assessment.strategy even).commit site.1 action)) h.1).support) :
      (SendsOpening even candidate bit physical → opening.floor - charge ≤ payoff final) ∧
      (¬ SendsOpening even candidate bit physical → payoff final = -charge) := by
    obtain ⟨c, state, terminal, kept, live⟩ :=
      opens.after_choice assessment.strategy site past observed action physical chosen h final
        played
    have trace := state ▸ (raw).toRawTrace initial horizon scheduler final.trace
    have billed := certified_binding_charge bit c trace (kept certified)
    have amount : payoff final = gross (some c) even - charge := by
      dsimp only [payoff, TerminalAudit.utility]
      rw [state, billed]
      dsimp only [charge]
      ring
    rw [amount]
    constructor
    · intro sends
      exact sub_le_sub_right (opening.active c trace terminal (live.mpr sends)) _
    · intro loses
      have inactive := Classical.not_not.mp (fun alive => loses (live.mp alive))
      rw [opening.disqualified c
        inactive, zero_sub]
  let gap : UniformContinuationGap assessment (bound).wellFoundedHistories payoff site choice := {
    alternative := (assessment.strategy even).commit site.1 good
    lower := opening.floor - charge
    upper := -charge
    strict := by linarith [opening.positive]
    choice_le := fun h final played => ((compare choice x acts h final played).2 misses).le
    alternative_ge := fun h final played =>
      (compare good response rfl h final played).1 ⟨material, rfl, rfl⟩ }
  exact gap.excludes assessment (bound).wellFoundedHistories payoff site choice
    ((raw).decisionRecall initial horizon scheduler).actsOnceWhereItMatters
    ((raw).informationSite_allNonterminal initial horizon scheduler even site) (rational even site)

end Vegas.Examples.CoordinationService
