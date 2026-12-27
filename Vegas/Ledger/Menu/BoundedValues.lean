module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Menu.BoundedHandles
public import Vegas.Ledger.Contract.HandleInvariant

@[expose] public section

/-! # Reachable commitment values stay in the message alphabet

Submission can introduce only its supplied opening material. Inclusion cannot
create a new opening value. Thus covering the finite initial values suffices
to keep every later openable candidate inside the declared response alphabet,
even after arbitrary raw deviations. Publication types need not be finite.
-/

noncomputable section

namespace Vegas.Ledger.MessageBounds

open Interaction EventGraph GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}
  (bounds : MessageBounds graph)

/-- Every openable candidate belongs to the configured wire alphabet. -/
def CandidateValues (state : State graph) : Prop :=
  ∀ candidate raw, state.candidates.lookup candidate = .openable raw → raw ∈ bounds.values

omit [DecidableEq Player] in
/-- Typed values are covered by actual binding provenance; no enumeration of
the entire publication type is needed. -/
theorem binding_value_covered (state : State graph) (valid : state.BindingInvariant)
    (covered : bounds.CandidateValues state) {owner : Player} {payload : L.Ty}
    (binding : FieldRef graph.layout (.binding owner payload)) (value : L.Val payload)
    (stored : binding.get? state.config.store = some (.success value)) :
    (⟨payload, value⟩ : Raw L) ∈ bounds.values := by
  obtain ⟨candidate, _, _, opened⟩ := valid.success_provenance binding value stored
  exact covered candidate ⟨payload, value⟩ opened

theorem candidateValues_submit (state : State graph) (who : Player)
    (material : PreparedPacket graph) (valid : bounds.CandidateValues state)
    (allowed : bounds.AllowsOpening material.opening) :
    bounds.CandidateValues (submitStep (material.register state who) who material.packet) := by
  have registered : bounds.CandidateValues (material.register state who) := by
    rcases material with ⟨packet, opening⟩
    cases packet with
    | commitment event candidate =>
        rcases candidate with ⟨owner, slot⟩
        cases slot with
        | initial input => exact valid
        | prepared serial =>
            cases opening with
            | none => exact valid
            | some submitted =>
                by_cases owned : owner = who
                · simp only [PreparedPacket.register, owned, ↓reduceIte]
                  intro candidate raw opened
                  rcases state.candidates.lookup_prepare_openable_origin who (.prepared serial)
                    submitted candidate raw opened with previous | ⟨_, same⟩
                  · exact valid candidate raw previous
                  · simpa only [AllowsOpening, same] using allowed
                · simpa only [PreparedPacket.register, owned, ↓reduceIte] using valid
    | opening | malformed => exact valid
  intro candidate raw opened
  cases packet : material.packet with
  | commitment event selected =>
      simp only [submitStep, packet] at opened
      split at opened
      · exact registered candidate raw
          ((CommitmentCandidates.lookup_freeze_openable_iff ..).mp opened)
      · exact registered candidate raw opened
  | opening | malformed =>
      exact registered candidate raw (by simpa only [submitStep, packet] using opened)

/-- Ledger packet handling cannot introduce a new candidate value. -/
theorem candidateValues_handle (deadlines : EventDeadlines graph)
    (state next : State graph) (message : Message Player (Packet graph))
    (valid : bounds.CandidateValues state)
    (accepted : handle deadlines state message = some next) : bounds.CandidateValues next := by
  rcases message with ⟨id, packet⟩
  cases packet with
  | commitment event selected =>
      intro candidate raw opened
      rw [(handle_commitment_tables deadlines state next id event selected accepted).1] at opened
      exact valid candidate raw ((CommitmentCandidates.lookup_freeze_openable_iff ..).mp opened)
  | opening event candidate raw =>
      have tables := handle_resolution_tables deadlines state next _ (by intros; simp) accepted
      simpa only [CandidateValues, tables.2] using valid
  | malformed raw => simp [handle] at accepted

theorem candidateValues_respond (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) (who : Player)
    (response : (reactiveApplication deadlines leaks).Action)
    (valid : bounds.CandidateValues execution.application)
    (allowed : ∀ material, response.transmission = some material →
      bounds.AllowsOpening material.prepared.opening) :
    bounds.CandidateValues
      (execution.respond (reactiveApplication deadlines leaks) who response).application := by
  rcases response with ⟨transmission⟩
  cases transmission with
  | none => exact valid
  | some material =>
      exact bounds.candidateValues_submit execution.application who
        material.prepared valid (allowed material rfl)

/-- Inclusions and commands of the builder retain candidate-value coverage through
the ledger automatic drain. -/
theorem candidateValues_environment (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution next : (reactiveApplication deadlines leaks).Execution)
    (command : (reactiveApplication deadlines leaks).Command)
    (valid : bounds.CandidateValues execution.application)
    (reached : next ∈ (execution.environmentStep (reactiveApplication deadlines leaks)
      command).support) : bounds.CandidateValues next.application := by
  cases command with
  | wait =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      exact valid
  | activate who =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨selected, _, rfl⟩ := PMF.support_map .. ▸ supported
      exact valid
  | «include» id =>
      simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map] at reached
      cases (PMF.mem_support_pure_iff _ _).mp reached
      unfold ReactiveApplication.Execution.includePending MessageNetwork.includePending
      cases found : execution.network.lookup id with
      | none => exact valid
      | some message =>
          change bounds.CandidateValues
            (((reactiveApplication deadlines leaks).handle execution.application
              message).getD execution.application)
          cases accepted : (reactiveApplication deadlines leaks).handle execution.application
              message with
          | none => exact valid
          | some state =>
              obtain ⟨onLedger, handled, rfl⟩ := reactiveHandle_packet accepted
              have covered := bounds.candidateValues_handle deadlines execution.application onLedger
                ⟨message.id, message.payload.packet⟩ valid handled
              simpa only [Option.getD_some, CandidateValues, onLedger.drain_tables.2.1]
                using covered
  | application command =>
      obtain ⟨updated, supported, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨state, changed, rfl⟩ := PMF.support_map .. ▸ supported
      simpa only [CandidateValues,
        (reactiveApplication_environment_tables deadlines leaks execution.application state command
          changed).2] using valid

variable [Fintype Player]

theorem candidateValues_raw_history (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (initial : PMF (State graph)) (horizon : Nat)
    (builder : (reactiveApplication deadlines leaks).Builder)
    (covered : ∀ state ∈ initial.support, bounds.CandidateValues state) :
    ∀ {state} (_trace : ((bounds.rawMenu deadlines leaks).protocol initial
      horizon builder).Trace state),
      ReactiveApplication.runInvariant
        (fun execution => bounds.CandidateValues execution.application) state := by
  have invariant : (bounds.rawMenu deadlines leaks).RunInvariant builder
      (fun execution => bounds.CandidateValues execution.application) := {
    respond := fun execution who response valid legal =>
      bounds.candidateValues_respond deadlines leaks execution who response valid (by
        intro material submitted
        rw [rawMenu, ReactiveApplication.ResponseMenu.fromSubmissions_mem] at legal
        rw [submitted] at legal
        exact ((bounds.submissions_mem _ _).mp legal).1.2)
    environment := fun execution next command valid _ reached =>
      bounds.candidateValues_environment deadlines leaks execution next command valid reached }
  intro state trace
  exact invariant.history initial horizon covered trace

end Vegas.Ledger.MessageBounds
