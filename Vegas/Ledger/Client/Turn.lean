module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Response.CanonicalDecision
public import Vegas.Ledger.Response.SubmissionRecall
public import Vegas.EventGraph.Semantics
public import Interaction.ReactivePolicyMixture
public import Interaction.ReactiveRecovery
public import Interaction.ScheduledOpening
public import Interaction.ReactiveStoppedRecovery

@[expose] public section

/-! # Ledger clients for graph behavioral profiles -/

noncomputable section

namespace Vegas.EventGraphRuntime

section

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- Distribution of the deciding turn for each owned graph event. -/
abbrev TurnTiming (graph : EventGraph Player L) (turns : Nat) :=
  ∀ event who, graph.actor? event = some who → PMF (Fin (turns + 1))

/-- Each owner decides at the first turn for its ready event. -/
def firstTurnTiming {graph : EventGraph Player L} {turns : Nat} : TurnTiming graph turns :=
  fun _ _ _ => PMF.pure 0

/-- The probability that the owner of an event decides after its first turn, and zero for an
event without an owner. -/
def TurnTiming.deferral {graph : EventGraph Player L} {turns : Nat}
    (timing : TurnTiming graph turns) (event : graph.EventId) : ℝ :=
  match owned : graph.actor? event with
  | none => 0
  | some who => 1 - (timing event who owned 0).toReal

omit [DecidableEq Player] in
theorem TurnTiming.deferral_nonneg {graph : EventGraph Player L} {turns : Nat}
    (timing : TurnTiming graph turns) (event : graph.EventId) : 0 ≤ timing.deferral event := by
  unfold TurnTiming.deferral
  split
  · exact le_rfl
  · rename_i who owned
    have atMost : (timing event who owned 0).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using PMF.coe_le_one _ 0)
    linarith

/-- The probability that some owner decides after its first turn. -/
def TurnTiming.deferralError {graph : EventGraph Player L} {turns : Nat}
    (timing : TurnTiming graph turns) : ℝ :=
  1 - ∏ event, (1 - timing.deferral event)

omit [DecidableEq Player] in
theorem firstTurnTiming_deferral {graph : EventGraph Player L} (turns : Nat)
    (event : graph.EventId) :
    (firstTurnTiming : TurnTiming graph turns).deferral event = 0 := by
  unfold TurnTiming.deferral
  split
  · rfl
  · simp [firstTurnTiming]

omit [DecidableEq Player] in
@[simp]
theorem firstTurnTiming_deferralError {graph : EventGraph Player L} (turns : Nat) :
    (firstTurnTiming : TurnTiming graph turns).deferralError = 0 := by
  simp [TurnTiming.deferralError, firstTurnTiming_deferral]

variable {graph : EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "app" => reactiveApplication timeouts leaks

/-- A reference graph profile's decision at the player's turn, realized by the
canonical decision. -/
def referencePolicy (reference : graph.BehavioralProfile)
    (who : Player) : (app).Policy := fun past view =>
  if identity : view.application.who = who then
    match view.application.publicView.ownTurn? who with
    | none => PMF.pure ⟨none⟩
    | some event =>
        if owned : graph.actor? event = some who then
          let observed := identity ▸ view.application.observation
          if inactive : who ∈ observed.disqualified then PMF.pure ⟨none⟩ else
            (reference who event owned observed inactive).map
              (canonicalServiceDecision timeouts leaks who past view event)
        else PMF.pure ⟨none⟩
  else PMF.pure ⟨none⟩

/-- One opportunity of a reference's turn-counted policy: silence once the event
is recorded in the owner's recall or once a fresh call could no longer be
included before the deadline within `bound event` slots; otherwise make the
reference decision, retaining silence if it emits nothing. -/
def referenceOpportunity (bound : graph.EventId → Nat)
    (reference : graph.BehavioralProfile) (who : Player)
    (event : graph.EventId) :
    (app).Policy := fun past view =>
  if eventRecorded timeouts leaks past event then
    (app).silentPolicy past view
  else if view.application.publicView.InclusionFitsDeadline timeouts bound event then
    (referencePolicy timeouts leaks reference who past view).bind fun response =>
      if response.transmission = none then
        (app).silentPolicy past view
      else PMF.pure response
  else (app).silentPolicy past view

/-- The opportunity index of `who`'s current input at `event`: the number of its
recorded turns at `event`, when `event` is its turn now. -/
def turnIndex (who : Player) (event : graph.EventId)
    (past : List (app).PlayerEntry)
    (view : (app).PlayerView) : Option Nat :=
  if view.application.publicView.ownTurn? who = some event then
    some (past.countP fun entry =>
      decide (entry.beforeView.application.publicView.ownTurn? who = some event))
  else none

/-- Make a reference's decision at the selected turn and remain silent otherwise. -/
def turnFamily (bound : graph.EventId → Nat)
    (reference : graph.BehavioralProfile) (who : Player)
    (event : graph.EventId) (turns : Nat) (slot : Fin (turns + 1)) :
    (app).Policy :=
  (app).turnScheduledPolicy
    (turnIndex timeouts leaks who event)
    (some slot) (referenceOpportunity timeouts leaks bound reference who event)
    (app).silentPolicy

/-- A reference's turn-counted policy: at its own turn an owner follows the
behavioral realization of the event's timing lottery; otherwise it is silent. -/
def turnPolicy (bound : graph.EventId → Nat) (turns : Nat)
    (timing : EventGraphRuntime.TurnTiming graph turns)
    (reference : graph.BehavioralProfile)
    (who : Player) : (app).Policy := fun past view =>
  match view.application.publicView.ownTurn? who with
  | none => (app).silentPolicy past view
  | some event =>
      if owned : graph.actor? event = some who then
        ((app).policyMixture (timing event who owned)
          (turnFamily timeouts leaks bound reference who event turns)).policy past view
      else (app).silentPolicy past view

/-- **A reference's client policy.** The turn-counted policy, completed by
silence at every history where the player's own recorded responses do not all
follow it. -/
def clientPolicy (bound : graph.EventId → Nat)
    (turns : Nat) (timing : EventGraphRuntime.TurnTiming graph turns)
    (reference : graph.BehavioralProfile)
    (who : Player) : (app).Policy :=
  (turnPolicy timeouts leaks bound turns timing reference who).recover
    (app).silentPolicy

variable {timeouts leaks}

/-- The first turn is the owner's current event with no earlier callback selecting it. -/
theorem turnIndex_eq_zero_iff {who : Player} {event : graph.EventId}
    {past : List (app).PlayerEntry} {view : (app).PlayerView} :
    turnIndex timeouts leaks who event past view = some 0 ↔
      view.application.publicView.ownTurn? who = some event ∧
        ∀ entry ∈ past, entry.beforeView.application.publicView.ownTurn? who ≠ some event := by
  unfold turnIndex
  split
  · rename_i turn
    simp only [true_and, Option.some.injEq, List.countP_eq_zero, decide_eq_true_eq, turn]
  · rename_i notTurn
    simp only [notTurn, false_and, reduceCtorEq]

/-- On a first-turn timing, the deciding event's policy mixture reduces at every
transcript to the policy for slot zero. -/
theorem firstTurnPolicy_at_turn {bound : graph.EventId → Nat} {turns : Nat}
    {reference : graph.BehavioralProfile} {who : Player}
    {past : List (app).PlayerEntry} {view : (app).PlayerView} {event : graph.EventId}
    (owned : graph.actor? event = some who) (serving : view.application.publicView.ownTurn? who =
      some event) :
    turnPolicy timeouts leaks bound turns firstTurnTiming
      reference who
      past view =
      turnFamily timeouts leaks bound reference who event turns 0 past view := by
  let family := turnFamily timeouts leaks bound reference who event turns
  have pin : ((app).policyMixture (PMF.pure (0 : Fin (turns + 1))) family).posterior past =
      PMF.pure 0 := by
    simpa only [List.nil_append] using (app).policyMixture_posterior_pure_append
      (PMF.pure (0 : Fin (turns + 1))) family [] past 0 rfl
  simp only [turnPolicy, serving, owned, ↓reduceDIte]
  change ((app).policyMixture (PMF.pure (0 : Fin (turns + 1))) family).policy past view = _
  rw [(app).policyMixture_policy, pin, PMF.pure_bind]

/-- At the first turn for its event, the owner follows the graph profile when a
timely submission is still available. -/
theorem turnPolicy_first {bound : graph.EventId → Nat} {turns : Nat}
    {reference : graph.BehavioralProfile} {who : Player}
    {past : List (app).PlayerEntry} {view : (app).PlayerView} {event : graph.EventId}
    (owned : graph.actor? event = some who)
    (first : turnIndex timeouts leaks who event past view = some 0) :
    turnPolicy timeouts leaks bound turns firstTurnTiming
      reference who
      past view =
      referenceOpportunity timeouts leaks bound reference who event past view := by
  rw [firstTurnPolicy_at_turn owned (turnIndex_eq_zero_iff.mp first).1]
  exact (app).turnScheduledPolicy_selected _ (0 : Fin (turns + 1)) _ _ past view first

/-- Clients using first-turn timing remain silent at later turns for the same event. -/
theorem turnPolicy_later {bound : graph.EventId → Nat} {turns : Nat}
    {reference : graph.BehavioralProfile} {who : Player}
    {past : List (app).PlayerEntry} {view : (app).PlayerView} {event : graph.EventId}
    (owned : graph.actor? event = some who) (serving : view.application.publicView.ownTurn? who =
      some event) (later : turnIndex timeouts leaks who event past view ≠ some 0) :
    turnPolicy timeouts leaks bound turns firstTurnTiming
      reference who
      past view =
      PMF.pure ⟨none⟩ := by
  rw [firstTurnPolicy_at_turn owned serving]
  exact (app).turnScheduledPolicy_unselected _ (some (0 : Fin (turns + 1))) _ _ past view
    (fun slot selected => by cases selected; exact later)

/-- An input that is not the player's turn at `event` is not an opportunity. -/
theorem turnIndex_of_not_turn (who : Player) (event : graph.EventId)
    (past : List (app).PlayerEntry)
    (view : (app).PlayerView)
    (other : view.application.publicView.ownTurn? who ≠ some event) :
    turnIndex timeouts leaks who event past view = none := by
  simp only [turnIndex, other, ↓reduceIte]

/-- At its own turn a player follows the event's timing mixture. -/
theorem turnPolicy_at_turn (bound : graph.EventId → Nat)
    (turns : Nat)
    (timing : TurnTiming graph turns)
    (reference : graph.BehavioralProfile) (who : Player)
    (past : List (app).PlayerEntry)
    (view : (app).PlayerView)
    (event : graph.EventId)
    (owned : graph.actor? event = some who)
    (serving : view.application.publicView.ownTurn? who = some event) :
    turnPolicy timeouts leaks bound turns timing reference who past
      view =
      ((app).policyMixture (timing event who owned)
        (turnFamily timeouts leaks bound reference who event turns)).policy past
        view := by
  simp only [turnPolicy, serving, owned, ↓reduceDIte]

/-- A client depends only on its owner's graph policy. -/
theorem turnPolicy_eq_of_owner
    (bound : graph.EventId → Nat) (turns : Nat)
    (timing : TurnTiming graph turns)
    (left right : graph.BehavioralProfile) (owner : Player)
    (same : left owner = right owner) :
    turnPolicy timeouts leaks bound turns timing left owner =
      turnPolicy timeouts leaks bound turns timing right owner := by
  have policies : referencePolicy timeouts leaks left owner =
      referencePolicy timeouts leaks right owner := by
    funext past view
    simp only [referencePolicy, same]
  have opportunities (event : graph.EventId) :
      referenceOpportunity timeouts leaks bound left owner event =
        referenceOpportunity timeouts leaks
          bound right owner event := by
    funext past view
    simp only [referenceOpportunity, policies]
  have families (event : graph.EventId) :
      turnFamily timeouts leaks bound left owner event turns =
        turnFamily timeouts leaks bound right owner event turns := by
    funext slot
    simp only [turnFamily, opportunities]
  funext past view
  simp only [turnPolicy, families]

/-- The client of a player reads only what its profile says about the event at which it is the
player's turn. -/
theorem turnPolicy_eq_of_kernel_at_turn
    (bound : graph.EventId → Nat) (turns : Nat)
    (left right : graph.BehavioralProfile) (who : Player)
    (past : List (app).PlayerEntry)
    (view : (app).PlayerView)
    (same : ∀ event, view.application.publicView.ownTurn? who = some event →
      ∀ actor observation active,
        left who event actor observation active = right who event actor observation active) :
    turnPolicy timeouts leaks bound turns
        firstTurnTiming left who past view =
      turnPolicy timeouts leaks bound turns
        firstTurnTiming right who past view := by
  classical
  have policies : referencePolicy timeouts leaks left who past view =
      referencePolicy timeouts leaks right who past view := by
    unfold referencePolicy
    split
    · cases serving : view.application.publicView.ownTurn? who with
      | none => simp only
      | some event =>
          simp only
          split
          · rename_i actor
            split
            · rfl
            · rename_i active
              rw [same event serving actor _ active]
          · rfl
    · rfl
  cases serving : view.application.publicView.ownTurn? who with
  | none => simp only [turnPolicy, serving]
  | some event =>
      have actor := (view.application.publicView.ownTurn?_spec who event serving).2
      by_cases first : turnIndex timeouts
        leaks who event past view = some 0
      · rw [turnPolicy_first actor first, turnPolicy_first actor first]
        unfold referenceOpportunity
        rw [policies]
      · rw [turnPolicy_later actor serving first, turnPolicy_later actor serving first]

/-- At an owned turn, the total client is silent after disqualification and
otherwise realizes the active compiled callback. -/
theorem referencePolicy_at_turn (reference : graph.BehavioralProfile)
    (who : Player) (execution : (app).Execution)
    (event : graph.EventId)
    (selected : execution.application.publicView.ownTurn? who = some event)
    (owned : graph.actor? event = some who) :
    referencePolicy timeouts leaks reference who (execution.logs who)
        (execution.observe (app) who) =
      if inactive : who ∈ execution.application.config.disqualified then PMF.pure ⟨none⟩ else
        (reference who event owned
          (id (graph.playerObserve who execution.application.config))
          inactive).map
          (canonicalServiceDecision timeouts leaks who
            (execution.logs who)
            (execution.observe (app) who) event) := by
  unfold referencePolicy
  rw [dite_eq_left (show (execution.observe (app) who).application.who = who from rfl)]
  have turn :
      (execution.observe (app) who).application.publicView.ownTurn? who = some event := selected
  rw [turn]
  simp only [dite_eq_left owned]
  rfl

end

section

/-! ## On-path laws for recovered graph clients -/

open Interaction GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L} (timeouts : EventTimeouts graph)
  (leaks : MessageNetwork.ObservationRule Player (WitnessedPacket graph))

local notation "app" => reactiveApplication timeouts leaks

/-- From any initial state distribution, recovery preserves the complete native run law. -/
theorem clientPolicy_roundsFrom (initial : PMF (State graph)) (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat) (turns : Nat) (timing : EventGraphRuntime.TurnTiming graph turns)
    (reference : graph.BehavioralProfile) (count : Nat) :
    (app).roundsFrom initial scheduler (clientPolicy timeouts leaks bound turns timing reference)
      count = (app).roundsFrom initial scheduler (turnPolicy timeouts leaks bound turns timing
        reference) count := by
  unfold ReactiveApplication.roundsFrom
  congr 1
  funext state
  have completed := ReactiveApplication.Policy.recoverWhere_runRounds
    (turnPolicy timeouts leaks bound turns timing reference) (fun _ => True)
    (fun _ => (app).silentPolicy) scheduler count
    (ReactiveApplication.Execution.initial (app) state) (fun _ _ => .nil)
  simp only [ite_true] at completed
  exact completed

/-- At every reached execution, the recovered clients preserve the full law stopped at
any predicate up to the horizon. -/
theorem clientPolicy_runUntilHorizon (initial : PMF (State graph)) (scheduler : (app).Scheduler)
    (bound : graph.EventId → Nat) (turns : Nat) (timing : EventGraphRuntime.TurnTiming graph turns)
    (reference : graph.BehavioralProfile) (stop : (app).Execution → Prop) [DecidablePred stop]
    (horizon : Nat) (execution : (app).Execution)
    (reached : execution ∈ ((app).roundsFrom initial scheduler
      (clientPolicy timeouts leaks bound turns timing reference)
      execution.environmentRecall.length).support) :
    (app).runUntilHorizon scheduler (clientPolicy timeouts leaks bound turns timing reference)
      stop horizon execution =
      (app).runUntilHorizon scheduler (turnPolicy timeouts leaks bound turns timing reference)
        stop horizon execution := by
  rw [clientPolicy_roundsFrom] at reached
  obtain ⟨state, _, visited⟩ := Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
  apply ReactiveApplication.Policy.recover_runUntil
  exact (ReactiveApplication.consistentRecall_policyInvariant _).runRounds scheduler _ _ _
    (fun _ => .nil) visited

end

end Vegas.EventGraphRuntime
