module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Periodic.LastActivation
public import Vegas.Ledger.Execution.CompletionRecords

@[expose] public section

/-! # The last timely response behind a disqualification when openings pass their checks -/

noncomputable section

namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A correct opening of a successful binding passes the checks of its resolution. -/
def SuccessfulOpeningChecks (graph : Vegas.EventGraph Player L) : Prop :=
  ∀ (event : graph.EventId) (owner : Player) (payload : L.Ty)
    (ref : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout event = .publication payload),
    cast (congrArg (EventCode graph.layout) layout) (graph.nodes event) =
      .resolve owner payload ref checks → ∀ (value : L.Val payload) store,
      ref.get? store = some (.success value) →
        EventCode.resolveOutput? ref checks true store = some (.success value)

theorem SuccessfulOpeningChecks.handle_disqualifications (passes : SuccessfulOpeningChecks graph)
    (timeouts : EventTimeouts graph) (s next : State graph) (m : Message Player (Payload graph))
    (handled : handle timeouts s m = some next) : next.config.disqualified = s.config.disqualified
      := by
  rcases m with ⟨id, packet⟩
  cases packet with
  | malformed bits => simp [handle] at handled
  | commitment e c =>
    obtain ⟨_, _, _, who, ty, layout, code, _, _, _, _, _, rfl⟩ :=
      (handle_commitment_iff timeouts ..).mp handled
    change (s.config.complete e _ _ _).disqualifications.disqualified = _
    rw [Config.complete_disqualifications, s.config.completion_bind_some_newlyDisqualified e who ty
      layout code]
    rfl
  | opening e c raw =>
    obtain ⟨_, _, _, who, ty, ref, checks, layout, code, value, _, _, _, _, _, _, _, stored,
      result, rfl⟩ := (handle_opening_iff timeouts ..).mp handled
    rw [passes e who ty ref checks layout code value _ stored] at result
    cases Option.some.inj result
    change (s.config.complete e _ _ _).disqualifications.disqualified = _
    rw [Config.complete_disqualifications, s.config.completion_resolve_newlyDisqualified e who ty
      ref checks
      layout code]
    simp [PublicationResult.isFailure, Config.disqualified]

namespace PeriodicService

variable {roster : Bool ≃ Player} {leaks : MessageNetwork.ObservationRule Player
  (WitnessedPacket graph)} {inputLaw : PMF graph.Inputs}

local notation "rt" => timeouts graph
local notation "app" => reactiveApplication rt leaks
local notation "startLaw" => initial graph leaks inputLaw
local notation "schedule" => scheduler graph roster leaks

/-- The owner answered the last usable callback at an event whose expiry
produced public failure. All these witnesses persist in later states. -/
def ExpiryResponse (owner : Player) (execution : (app).Execution) : Prop :=
  ∃ event, graph.actor? event = some owner ∧ execution.application.PublicFailure event ∧
    ∃ entry ∈ execution.logs owner, entry.beforeView.application.publicView.EventReady event ∧
      ∃ entered, entry.beforeView.application.publicView.activatedAt event = some entered ∧
        entry.beforeView.application.publicView.clock =
          lastTimelyCycle (entered + (rt).duration event)

private theorem ExpiryResponse.mono {owner : Player} {e next : (app).Execution}
    (old : ExpiryResponse owner e) (logs : e.logs owner ⊆ next.logs owner)
    (path : Relation.ReflTransGen CompletionStep e.application next.application) :
    ExpiryResponse owner next := by
  obtain ⟨event, owned, failed, entry, remembered, ready, stamp⟩ := old
  exact ⟨event, owned, failed.of_completionPath path, entry, logs remembered, ready, stamp⟩

private theorem include_disqualifications (passes : SuccessfulOpeningChecks graph)
    (e : (app).Execution)
    (id : MessageId Player) :
    (e.includePending (app) id).application.config.disqualified = e.application.config.disqualified
      := by
  cases found : e.network.lookup id with
  | none =>
    simp [ReactiveApplication.Execution.includePending, MessageNetwork.includePending, found]
  | some m =>
    cases result : (app).handle e.application m with
    | none =>
      simp [ReactiveApplication.Execution.includePending, MessageNetwork.includePending,
        found, result]
    | some next =>
      obtain ⟨native, handled, rfl⟩ := reactiveHandle_call result
      simp only [ReactiveApplication.Execution.includePending, MessageNetwork.includePending, found,
        result, Option.getD_some, State.drain_disqualified]
      exact passes.handle_disqualifications rt _ _ _ handled

/-- On every initialized raw history, each disqualification has an actual final timely
callback at an owned failed event. Arbitrary repeated traffic and silence are
allowed. -/
theorem expiry_response_of_disqualified (passes : SuccessfulOpeningChecks graph) (c : (app).Control)
    (trace : ((app).protocol startLaw horizon schedule).Trace (some c)) (owner : Player)
    (inactive : owner ∈ c.execution.application.config.disqualified) :
    ExpiryResponse owner c.execution := by
  have all {state} (history : ((app).protocol startLaw horizon schedule).Trace state) :
      state.elim True fun k => owner ∈ k.execution.application.config.disqualified →
        ExpiryResponse owner k.execution := by
    induction history with
    | start => trivial
    | @extend source target prior joint legal moved ih =>
      change target ∈ ((app).transition startLaw horizon schedule source joint).support at moved
      cases source with
      | none =>
        obtain ⟨s, supported, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
        obtain ⟨input, _, rfl⟩ := (PMF.mem_support_map_iff ..).mp supported
        intro bad
        exact (Finset.notMem_empty owner bad).elim
      | some k =>
        rcases k with ⟨n, actor, e⟩
        cases actor with
        | some who =>
          cases (PMF.mem_support_pure_iff ..).mp moved
          let x := (joint who).getD ⟨none⟩
          intro bad
          have same := (reactive_respond_application rt leaks e who x).1
          exact (ih (same ▸ bad)).mono ((app).respond_recall_mono e who owner x)
            ((reactiveApplication_completionPath rt leaks).respond e who x)
        | none =>
          cases n with
          | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
          | succ n =>
            obtain ⟨cmd, _, moved⟩ := (PMF.mem_support_bind_iff ..).mp moved
            obtain ⟨next, changed, rfl⟩ := (PMF.mem_support_map_iff ..).mp moved
            intro bad
            have logs := (app).environmentStep_recall e next cmd changed
            by_cases old : owner ∈ e.application.config.disqualified
            · exact (ih old).mono (by rw [logs])
                (completionPath_reactive_environmentStep rt leaks _ _ _ changed)
            obtain ⟨event, actor, _, failed, reason⟩ :=
                DisqualificationEvidence.newlyDisqualified_origin rt
              leaks e next cmd changed owner old bad
              (DisqualificationEvidence.history rt leaks inputLaw horizon schedule prior)
            rcases reason with ⟨msg, _, rfl, _⟩ | ⟨_, entered, activated, due⟩
            · simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map,
                PMF.mem_support_pure_iff] at changed
              subst next
              exact (old (include_disqualifications passes e msg.id ▸ bad)).elim
            · obtain ⟨entry, member, stamp, ready, last⟩ := final_response_before_expiry
                _ prior rfl event owner entered actor activated (by
                  change entered + 6 ≤ e.application.clock
                  change 6 ≤ e.application.clock - entered at due
                  omega)
              exact ⟨event, actor, failed, entry, logs ▸ member, ready, entered, stamp, last⟩
  exact all trace inactive

end PeriodicService
end Vegas.EventGraphRuntime
