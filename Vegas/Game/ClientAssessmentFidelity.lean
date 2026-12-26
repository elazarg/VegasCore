module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ClientCompiler
public import Vegas.Game.OnePacket.Raw.AssessmentExtension

@[expose] public section

/-! # What a client of the ledger keeps from the program

A client compiled from an equilibrium of a program follows it on the raw ledger
(`Vegas.ClientCompilation.clients_keep_decisions_and_beliefs`). A *turn* of the client for a
decision of the program is an information set of the ledger at which that decision is open
(`Vegas.ClientTurn`). Every decision of the program has such a turn, also off the equilibrium path.

* At every turn the client believes about the program what the player of the program believes.
* At every turn the client either keeps silent or says (`Vegas.spoken`) what the strategy of the
  program says, with the same probabilities. At the first turn for a decision it surely speaks.

So the ledger adds to a client only what the program has no answer for: how a packet looks, when to
speak after missing the first chance, and what to do after somebody has broken the rules.
-/

noncomputable section

namespace Vegas

open SourceProgram Interaction EventGraphRuntime GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player] [Fintype Player]
  {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Parameter : Type} {parameter : State L setup.context → Parameter}
  {utility : Parameter × PublicOutcome setup.program → Player → ℝ}
  {excludedPayoff : Player → ℝ}
  {spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility excludedPayoff}
  {intended : setup.intendedModel.BehavioralAssessment} (compiled : ClientCompilation spec intended)

local notation "Initial" => initialDistribution setup
local notation "app" => application setup timeouts leaks
local notation "raw" => bounds.rawMenu timeouts leaks
local notation "one" => bounds.onePacketMenu timeouts leaks
local notation "N" => onePacketModel setup timeouts leaks bounds Initial horizon scheduler

variable (setup timeouts leaks bounds horizon scheduler) in
/-- Replay a raw execution prefix by normalizing its responses, recovering the
one-packet history when it exists, and replaying its completed source steps. -/
def rawIntendedHistory? (history : ((raw).protocol Initial horizon scheduler).History) :
    Option setup.intendedProtocol.History :=
  let effective := ((reactiveNormalization timeouts) leaks).history (raw)
    (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler history
  let embed := (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history
  (Function.partialInv embed effective).bind fun retained =>
    intendedHistory? setup timeouts leaks retained.state

section Normalization

variable {who : Player}

omit [Fintype Player] in
private theorem projectView_normal (info : (app).Info) :
    projectView setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who info) =
      projectView setup timeouts leaks who info := by
  cases info <;> rfl

omit [Fintype Player] in
private theorem eventRecorded_normal (past : List (app).PlayerEntry)
    (event : setup.informationGraph.EventId) :
    (eventRecorded timeouts) leaks (((reactiveNormalization timeouts) leaks).logs who past) event =
      (eventRecorded timeouts) leaks past event := by
  induction past using List.reverseRecOn with
  | nil => rfl
  | append_singleton past entry ih =>
      rw [ReactiveApplication.SubmissionNormalization.recall_append]
      simp only [eventRecorded, List.any_append, List.any_cons, List.any_nil] at ih ⊢
      rw [ih]
      obtain ⟨_, ⟨_ | _⟩, _⟩ := entry <;> rfl

omit [Fintype Player] in
private theorem pendingEvent_normal (info : (app).Info) :
    pendingEvent setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who info) =
      pendingEvent setup timeouts leaks who info := by
  obtain _ | ⟨past, view⟩ := info
  · rfl
  · exact congrArg (Option.filter · _) (funext fun event =>
      congrArg not (eventRecorded_normal past event))

omit [Fintype Player] in
private theorem activated_normal (past : List (app).PlayerEntry)
    (event : setup.informationGraph.EventId) :
    (∀ entry ∈ ((reactiveNormalization timeouts) leaks).logs who past,
        ¬ ActivatedAt setup timeouts leaks who event entry) ↔
      ∀ entry ∈ past, ¬ ActivatedAt setup timeouts leaks who event entry := by
  induction past using List.reverseRecOn with
  | nil => exact Iff.rfl
  | append_singleton past entry ih =>
      rw [ReactiveApplication.SubmissionNormalization.recall_append]
      simp only [List.forall_mem_append, List.forall_mem_singleton, ih]
      exact Iff.rfl

omit [Fintype Player] in
private theorem firstActivation_normal (info : (app).Info) :
    FirstActivation setup timeouts leaks who (((reactiveNormalization timeouts) leaks).info who
        info) ↔ FirstActivation setup timeouts leaks who info := by
  unfold FirstActivation
  rw [pendingEvent_normal]
  constructor
  · rintro ⟨_, view, event, same, pending, never⟩
    obtain _ | ⟨past, view⟩ := info
    · cases same
    · cases same
      exact ⟨past, view, event, rfl, pending, (activated_normal past event).mp never⟩
  · rintro ⟨past, view, event, rfl, pending, never⟩
    exact ⟨_, view, event, rfl, pending, (activated_normal past event).mpr never⟩

end Normalization

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **A turn of a client for a decision of the program.** What the client sees of the program is
what the player sees at the decision, and the client has sent nothing for the open event. What it
sees is consistent with a play in which everyone has sent at most one packet for each event, no
reveal of its own has failed, and no other player has failed or must fail. -/
structure ClientTurn {who : Player} (source : setup.intendedModel.InformationSite who)
    (site : ((raw).information Initial horizon scheduler).InformationSite who) : Prop where
  projected : source.1 = projectView setup timeouts leaks who site.1
  pending : (pendingEvent setup timeouts leaks who site.1).isSome
  regular : ∃ retained : (N).InformationSite who,
    ((reactiveNormalization timeouts) leaks).site (raw) (bounds.rawMenu_recall timeouts leaks)
        Initial horizon scheduler who site =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).site who retained ∧
    forcedAgent (timeouts := timeouts) (one) Initial horizon scheduler who retained.1

namespace ClientCompilation

private theorem belief_replay {who : Player} (source : setup.intendedModel.InformationSite who)
    (site : (N).InformationSite who)
    (rawSite : ((raw).information Initial horizon scheduler).InformationSite who)
    (same : ((reactiveNormalization timeouts) leaks).site (raw)
      (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler who rawSite =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).site who site)
    (projected : source.1 = projectView setup timeouts leaks who site.1)
    (forced : forcedAgent (timeouts := timeouts) (one) Initial horizon scheduler who site.1)
    {event} (pending : pendingEvent setup timeouts leaks who site.1 = some event) :
    (compiled.assessment.belief who rawSite).map (fun history =>
      rawIntendedHistory? setup timeouts leaks bounds horizon scheduler history.1) =
    (intended.belief who source).map (fun history => some history.1) := by
  let embed := (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history
  let replay := fun history => (Function.partialInv embed history).bind fun retained =>
    intendedHistory? setup timeouts leaks retained.state
  have normalized := MessageBounds.ExtendsOnePacketAssessment.belief_history_map bounds timeouts
    leaks Initial horizon scheduler compiled.refinement.extension who site rawSite same
  have transported := congrArg (fun law => PMF.map replay law) normalized
  simp only [PMF.map_comp, Function.comp_def, replay, embed,
    Function.partialInv_left (bounds.onePacketRestriction timeouts leaks Initial horizon
      scheduler).history.injective, Option.bind_some] at transported
  exact transported.trans (compiled.refinement.fidelity.belief source site projected forced
    pending)

/-- **A client keeps the decisions and beliefs of the program.** Every decision of the program,
also off the equilibrium path, has a first turn on the ledger. At every turn for a decision the
client's belief about the program is the player's belief there, and the client draws whether to
speak now. If so, what it says has the law of the program's strategy. At a first turn it surely
speaks. -/
theorem clients_keep_decisions_and_beliefs {who : Player}
    (source : setup.intendedModel.InformationSite who) :
    (∃ site, ClientTurn setup timeouts leaks bounds horizon scheduler source site ∧
      FirstActivation setup timeouts leaks who site.1) ∧
    ∀ site, ClientTurn setup timeouts leaks bounds horizon scheduler source site →
      (compiled.assessment.belief who site).map (fun history =>
          rawIntendedHistory? setup timeouts leaks bounds horizon scheduler history.1) =
        (intended.belief who source).map (fun history => some history.1) ∧
      ∀ past view, site.1 = some (past, view) →
        ∃ now : PMF Bool,
          (FirstActivation setup timeouts leaks who site.1 → now = PMF.pure true) ∧
          (compiled.clients who past view).map (spoken setup timeouts leaks) =
            now.bind fun speaks => if speaks then
              (intended.strategy who source.1).map Subtype.val else PMF.pure none := by
  have shown {site : ((raw).information Initial horizon scheduler).InformationSite who}
      {retained : (N).InformationSite who}
      (same : ((reactiveNormalization timeouts) leaks).site (raw)
        (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler who site =
        (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).site who retained) :
      retained.1 = ((reactiveNormalization timeouts) leaks).info who site.1 :=
    (congrArg Subtype.val same).symm
  constructor
  · obtain ⟨retained, realization⟩ := compiled.refinement.fidelity.coverage source
    obtain ⟨site, same⟩ := compiled.refinement.rawSites who retained
    have first : FirstActivation setup timeouts leaks who site.1 :=
      (firstActivation_normal site.1).mp (shown same ▸ realization.first)
    refine ⟨site, ⟨?_, ?_, retained, same, realization.forced⟩, first⟩
    · rw [realization.projected, shown same, projectView_normal]
    · obtain ⟨_, _, _, _, pending, _⟩ := first
      exact Option.isSome_of_eq_some pending
  · rintro site ⟨projected, open_, retained, same, forced⟩
    have projected' : source.1 = projectView setup timeouts leaks who retained.1 := by
      rw [shown same, projectView_normal, projected]
    obtain ⟨event, pending⟩ := Option.isSome_iff_exists.mp open_
    have pending' : pendingEvent setup timeouts leaks who retained.1 = some event := by
      rw [shown same, pendingEvent_normal, pending]
    refine ⟨compiled.belief_replay source retained site same projected' forced pending',
      fun past view here => ?_⟩
    obtain ⟨now, prompt, law⟩ :=
      compiled.refinement.fidelity.speech source retained projected' forced pending'
    refine ⟨now, fun first => prompt (shown same ▸ (firstActivation_normal site.1).mpr first), ?_⟩
    have input : retained.1 = some (((reactiveNormalization timeouts) leaks).logs who past, view) :=
      (shown same).trans (congrArg _ here)
    refine (congrArg (PMF.map _) (compiled.refinement.extension.decodeProfile_eq bounds timeouts
      leaks Initial horizon scheduler who retained input)).trans ?_
    rw [PMF.map_comp]
    refine Eq.trans (congrArg (PMF.map · _) (funext fun choice => ?_)) law
    cases sent : choice.1 with
    | none => simp [sent, spoken]
    | some response => simp [sent]

/-- Physical continuations from represented clean source boundaries retain
the joint source-configuration and actual settled-payoff law, with no defaults,
failed reveals or audit charges, including outside equilibrium play. -/
theorem clients_continuation_at_sourceBoundary
    (rank : Nat)
    (nativeStart : ((one).protocol Initial horizon scheduler).History)
    (rawStart : ((raw).protocol Initial horizon scheduler).History)
    (same : ((reactiveNormalization timeouts) leaks).history (raw)
      (bounds.rawMenu_recall timeouts leaks) Initial horizon scheduler rawStart =
      (bounds.onePacketRestriction timeouts leaks Initial horizon scheduler).history nativeStart)
    (anchor : (app).Execution)
    (state : nativeStart.state = some ⟨horizon - anchor.environmentRecall.length, none, anchor⟩)
    (boundary : ReachedBoundary setup timeouts leaks horizon scheduler rank anchor)
    (point : ProtocolState setup.program)
    (decoded : sourceServicePrefix? setup rank anchor.application.config = some point)
    (pointIntended : ProtocolState.Intended setup.program point) :
    ((app).finish Initial horizon scheduler compiled.clients rawStart.state).bind
        spec.game.observation =
      (setup.continuationDistribution (setup.intendedOpeningProfile intended.strategy)
        (some point)).map
        (fun terminal => (some terminal, utility (setup.parameterOutcome parameter terminal))) ∧
    ∀ outcome ∈ ((app).finish Initial horizon scheduler compiled.clients rawStart.state).support,
      ∃ (control : (app).Control) (terminal : Config Player L setup.program.terminalCtx),
        outcome = some control ∧
        sourceReadout setup timeouts leaks outcome = some terminal ∧
        control.execution.application.config.defaulted = ∅ ∧
        (∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0) ∧
        ∀ who, TerminalAudit.charge (app).stateTraffic
          ((countAudit timeouts) leaks spec.game.evidenceService.sample) outcome who = 0 := by
  refine ⟨compiled.refinement.physical_continuation_source_settlement spec nativeStart rawStart same
    rank anchor state boundary point decoded pointIntended, ?_⟩
  intro outcome supported
  obtain ⟨control, terminal, current, read, defaults, reveals⟩ :=
    compiled.refinement.physical_continuation_source_clean spec nativeStart rawStart same rank
      anchor state boundary point decoded pointIntended outcome supported
  exact ⟨control, terminal, current, read, defaults, reveals,
    compiled.refinement.physical_continuation_noCharges spec nativeStart rawStart same outcome
      supported⟩

end ClientCompilation

end Vegas
