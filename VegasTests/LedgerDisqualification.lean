module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Execution.Application
public import Vegas.EventGraph.Canonical.Step
public import Vegas.Expr.Simple

@[expose] public section

/-! # Public omission and opaque unusability in the ledger -/

noncomputable section

namespace VegasTests.LedgerDisqualification

open Vegas Vegas.EventGraph Vegas.Ledger GameTheory.Math.Probability Interaction

def omissionGraph : Vegas.EventGraph Unit simpleExpr where
  inputCount := 0
  order := EventOrder.sequential 2
  inputLayout := fun input => Fin.elim0 input
  outputLayout := fun _ => .binding () .bool
  nodes := fun _ => .bind (L := simpleExpr) () .bool
  reads_available := fun _ _ member => by simp [EventCode.readFields] at member
  payoffs := []

def omissionDeadlines : EventDeadlines omissionGraph where
  duration _ := 1

def initialState : State omissionGraph :=
  State.initial (fun input => Fin.elim0 input)

abbrev firstEvent : omissionGraph.EventId := ⟨0, by decide⟩

abbrev unusableHandle : Handle omissionGraph := ((), .prepared 0)

def unusablePacket : Message Unit (Packet omissionGraph) :=
  ⟨((), 0), .commitment firstEvent unusableHandle⟩

theorem firstEvent_ready : initialState.config.cut.Ready firstEvent := by decide

def afterExpiry : State omissionGraph :=
  { initialState with clock := 1 } |>.complete firstEvent firstEvent_ready none .failure

/-- Silence is recorded in private recall, and leaves the ledger configuration untouched. -/
example (leaks : MessageNetwork.LeakRule Unit (EnvelopeContent omissionGraph))
    (execution : (reactiveApplication omissionDeadlines leaks).Execution) :
    (execution.respond (reactiveApplication omissionDeadlines leaks) () ⟨none⟩).application =
      execution.application := rfl

/-- Before its relative deadline, expiry does not resolve a binding omission. -/
example : environmentStep omissionDeadlines initialState (.expire firstEvent) =
    PMF.pure initialState := by
  apply environmentStep_expire_of_not_due _ _ _ firstEvent_ready (entered := 0)
  · rfl
  · decide

/-- An accepted fresh handle is unusable but creates no disqualification. -/
example : (handle omissionDeadlines initialState unusablePacket).map
      (fun state => (state.config.disqualified, state.config.disqualifications.events)) =
    some (∅, [none]) := by
  have vacant : initialState.accepted (.inr firstEvent) = none := rfl
  have unused : initialState.HandleUnused unusableHandle := by
    intro field accepted
    obtain ⟨input, _, _, _, _, _⟩ :=
      State.initial_accepted_eq_some _ field unusableHandle accepted
    exact Fin.elim0 input
  have accepted := handle_commitment_eq omissionDeadlines initialState ((), 0) firstEvent
    unusableHandle () .bool rfl rfl rfl firstEvent_ready (by change 0 < 1; decide) (by decide)
    rfl rfl vacant unused
  change (handle omissionDeadlines initialState ⟨((), 0),
    .commitment firstEvent unusableHandle⟩).map _ = _
  rw [accepted]
  rfl

/-- Due expiry records the absent binding choice and the owner's disqualification. -/
private theorem expire_firstEvent :
    environmentStep omissionDeadlines { initialState with clock := 1 }
      (.expire firstEvent) = PMF.pure afterExpiry := by
  exact environmentStep_expire_bind_eq omissionDeadlines { initialState with clock := 1 }
    firstEvent firstEvent_ready 0 rfl (by change 1 ≤ 1; decide)
    () .bool rfl rfl rfl

/-- The contract completes later disqualified instructions without packets of the players. -/
private theorem afterExpiry_drain_terminal : afterExpiry.drain.config.cut.Terminal := by
  by_contra unfinished
  obtain ⟨event, ready⟩ :=
    afterExpiry.drain.config.cut.exists_ready_of_not_terminal unfinished
  apply afterExpiry.drain_quiescent event
  refine ⟨ready, ?_⟩
  change () ∈ afterExpiry.drain.config.disqualified
  rw [afterExpiry.drain_disqualified]
  decide

/-- Application expiry atomically completes later disqualified instructions. -/
example (leaks : MessageNetwork.LeakRule Unit (EnvelopeContent omissionGraph)) :
    ((reactiveApplication omissionDeadlines leaks).environment
      { initialState with clock := 1 } (.expire firstEvent)).map
        (fun state => decide state.config.cut.Terminal) = PMF.pure true := by
  change (((environmentStep omissionDeadlines { initialState with clock := 1 }
    (.expire firstEvent)).map State.drain).map _) = _
  rw [expire_firstEvent, PMF.pure_map, PMF.pure_map]
  simp only [afterExpiry_drain_terminal, decide_true]

/-- Stopping after one ledger command need not expose the first source boundary. -/
example (leaks : MessageNetwork.LeakRule Unit (EnvelopeContent omissionGraph)) :
    ({ initialState with clock := 1 } : State omissionGraph).config.cut.IsPrefix 0 ∧
      ∃ next ∈ ((reactiveApplication omissionDeadlines leaks).environment
        { initialState with clock := 1 } (.expire firstEvent)).support,
        ¬ next.config.cut.IsPrefix 1 := by
  refine ⟨EventOrder.Cut.empty_isPrefix _, afterExpiry.drain, ?_, ?_⟩
  · change afterExpiry.drain ∈ ((environmentStep omissionDeadlines
      { initialState with clock := 1 } (.expire firstEvent)).map State.drain).support
    rw [expire_firstEvent, PMF.pure_map]
    exact (PMF.mem_support_pure_iff _ _).mpr rfl
  · intro ordered
    have completed : (⟨1, by decide⟩ : omissionGraph.EventId) ∈
        afterExpiry.drain.config.cut.completed := by
      rw [show afterExpiry.drain.config.cut.completed = Finset.univ from afterExpiry_drain_terminal]
      exact Finset.mem_univ _
    have below := (ordered.2 ⟨1, by decide⟩).mp completed
    exact Nat.lt_irrefl 1 below

/-- Disqualification rejects admission at an otherwise ready, timely binding. -/
example : afterExpiry.config.cut.Ready ⟨1, by decide⟩ ∧
    afterExpiry.WithinDeadline omissionDeadlines ⟨1, by decide⟩ ∧
    handle omissionDeadlines afterExpiry
      ⟨((), 1), .commitment ⟨1, by decide⟩ unusableHandle⟩ = none := by
  refine ⟨by decide, ?_, ?_⟩
  · change 0 < 1
    decide
  · simp only [handle, Message.sender]
    split
    · rfl
    · rename_i active
      exact (active (by decide)).elim

end VegasTests.LedgerDisqualification
