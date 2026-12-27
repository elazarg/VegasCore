module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.Application
public import Vegas.EventGraph.CanonicalStep
public import Vegas.Expr.Simple

@[expose] public section

/-! # Public omission and opaque unusability in the ledger runtime -/

noncomputable section

namespace VegasTests.RuntimeDisqualification

open Vegas Vegas.EventGraph Vegas.EventGraphRuntime GameTheory.Math.Probability Interaction

def omissionGraph : Vegas.EventGraph Unit simpleExpr where
  inputCount := 0
  order := EventOrder.sequential 2
  inputLayout := fun input => Fin.elim0 input
  outputLayout := fun _ => .binding () .bool
  nodes := fun _ => .bind (L := simpleExpr) () .bool
  reads_available := fun _ _ member => by simp [EventCode.readFields] at member
  payoffs := []

def omissionTimeouts : EventTimeouts omissionGraph where
  duration _ := 1

def runtimeInitial : State omissionGraph :=
  State.initial (fun input => Fin.elim0 input)

abbrev firstEvent : omissionGraph.EventId := ⟨0, by decide⟩

abbrev unusableHandle : Handle omissionGraph := ((), .prepared 0)

def unusableCall : Message Unit (Payload omissionGraph) :=
  ⟨((), 0), .commitment firstEvent unusableHandle⟩

theorem runtimeFirst_ready : runtimeInitial.config.cut.Ready firstEvent := by decide

def runtimeOmission : State omissionGraph :=
  { runtimeInitial with clock := 1 } |>.complete firstEvent runtimeFirst_ready none .failure

/-- Silence is recorded in private recall, and leaves the ledger configuration untouched. -/
example (leaks : MessageNetwork.ObservationRule Unit (WitnessedPacket omissionGraph))
    (execution : ((reactiveApplication omissionTimeouts) leaks).Execution) :
    (execution.respond ((reactiveApplication omissionTimeouts) leaks) () ⟨none⟩).application =
      execution.application := rfl

/-- Before its relative deadline, expiry does not resolve a binding omission. -/
example : environmentStep omissionTimeouts runtimeInitial (.expire firstEvent) =
    PMF.pure runtimeInitial := by
  apply environmentStep_expire_of_not_due _ _ _ runtimeFirst_ready (entered := 0)
  · rfl
  · decide

/-- An accepted fresh handle is unusable but creates no disqualification. -/
example : (handle omissionTimeouts runtimeInitial unusableCall).map
      (fun state => (state.config.disqualified, state.config.disqualifications.events)) =
    some (∅, [none]) := by
  have vacant : runtimeInitial.accepted (.inr firstEvent) = none := rfl
  have unused : runtimeInitial.HandleUnused unusableHandle := by
    intro field accepted
    obtain ⟨input, _, _, _, _, _⟩ :=
      State.initial_accepted_eq_some _ field unusableHandle accepted
    exact Fin.elim0 input
  have accepted := handle_commitment_eq omissionTimeouts runtimeInitial ((), 0) firstEvent
    unusableHandle () .bool rfl rfl rfl runtimeFirst_ready (by change 0 < 1; decide) (by decide)
    rfl rfl vacant unused
  change (handle omissionTimeouts runtimeInitial ⟨((), 0),
    .commitment firstEvent unusableHandle⟩).map _ = _
  rw [accepted]
  rfl

/-- Due expiry records the absent binding choice and the owner's disqualification. -/
private theorem runtimeExpiry :
    environmentStep omissionTimeouts { runtimeInitial with clock := 1 }
      (.expire firstEvent) = PMF.pure runtimeOmission := by
  exact environmentStep_expire_bind_eq omissionTimeouts { runtimeInitial with clock := 1 }
    firstEvent runtimeFirst_ready 0 rfl (by change 1 ≤ 1; decide)
    () .bool rfl rfl rfl

/-- The unified application services later disqualified instructions without player calls. -/
private theorem runtimeDrain_terminal : runtimeOmission.drain.config.cut.Terminal := by
  by_contra unfinished
  obtain ⟨event, ready⟩ :=
    runtimeOmission.drain.config.cut.exists_ready_of_not_terminal unfinished
  apply runtimeOmission.drain_quiescent event
  refine ⟨ready, ?_⟩
  change () ∈ runtimeOmission.drain.config.disqualified
  rw [runtimeOmission.drain_disqualified]
  decide

/-- Application expiry atomically completes later disqualified instructions. -/
example (leaks : MessageNetwork.ObservationRule Unit (WitnessedPacket omissionGraph)) :
    (((reactiveApplication omissionTimeouts) leaks).environment
      { runtimeInitial with clock := 1 } (.expire firstEvent)).map
        (fun state => decide state.config.cut.Terminal) = PMF.pure true := by
  change (((environmentStep omissionTimeouts { runtimeInitial with clock := 1 }
    (.expire firstEvent)).map State.drain).map _) = _
  rw [runtimeExpiry, PMF.pure_map, PMF.pure_map]
  simp only [runtimeDrain_terminal, decide_true]

/-- Stopping after one native command need not expose the first source boundary. -/
example (leaks : MessageNetwork.ObservationRule Unit (WitnessedPacket omissionGraph)) :
    ({ runtimeInitial with clock := 1 } : State omissionGraph).config.cut.IsPrefix 0 ∧
      ∃ next ∈ (((reactiveApplication omissionTimeouts) leaks).environment
        { runtimeInitial with clock := 1 } (.expire firstEvent)).support,
        ¬ next.config.cut.IsPrefix 1 := by
  refine ⟨EventOrder.Cut.empty_isPrefix _, runtimeOmission.drain, ?_, ?_⟩
  · change runtimeOmission.drain ∈ ((environmentStep omissionTimeouts
      { runtimeInitial with clock := 1 } (.expire firstEvent)).map State.drain).support
    rw [runtimeExpiry, PMF.pure_map]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · intro ordered
    have completed : (⟨1, by decide⟩ : omissionGraph.EventId) ∈
        runtimeOmission.drain.config.cut.completed := by
      rw [show runtimeOmission.drain.config.cut.completed = Finset.univ from runtimeDrain_terminal]
      exact Finset.mem_univ _
    have below := (ordered.2 ⟨1, by decide⟩).mp completed
    exact Nat.lt_irrefl 1 below

/-- Disqualification rejects admission at an otherwise ready, timely binding. -/
example : runtimeOmission.config.cut.Ready ⟨1, by decide⟩ ∧
    runtimeOmission.WithinDeadline omissionTimeouts ⟨1, by decide⟩ ∧
    handle omissionTimeouts runtimeOmission
      ⟨((), 1), .commitment ⟨1, by decide⟩ unusableHandle⟩ = none := by
  refine ⟨by decide, ?_, ?_⟩
  · change 0 < 1
    decide
  · simp only [handle, Message.sender]
    split
    · rfl
    · rename_i active
      exact (active (by decide)).elim

end VegasTests.RuntimeDisqualification
