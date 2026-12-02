module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Pending.ReactiveCountVerdict

@[expose] public section

/-! # Count verdicts for a binding and its certified opening -/

noncomputable section
namespace Vegas.EventGraphRuntime

open Interaction EventGraph

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

theorem count_permits_single_binding (m : Message Player (WitnessedPacket graph))
    (event : graph.EventId) (serial : Nat)
    (owned : bindingOwnedBy graph m.sender event = true)
    (packet : m.payload = ⟨.commitment event (m.sender, .prepared serial), none, some ⟨event⟩⟩) :
    countPermits [m] m = true := by
  have absent (other : Message Player (WitnessedPacket graph)) :
      ¬ EarlierOwnPacket [m] m other := by
    rintro ⟨mem, _, lt⟩
    cases List.mem_singleton.mp mem
    exact (Nat.lt_irrefl _) lt
  apply (countPermits_eq_true_iff ..).mpr
  refine ⟨by rw [packet]; simp, ?_, fun other early => (absent other early).elim⟩
  simp only [CountCallCorrect, packet]
  exact ⟨owned, trivial, trivial, ⟨_, rfl⟩, fun other early => (absent other early).elim⟩

/-- One evidence-free commitment and its matching certified opening are both
count-permitted. The two own serials need only be in increasing order. -/
theorem count_permits_binding_and_opening (b o : Message Player (WitnessedPacket graph))
    (bind reveal : graph.EventId) (distinct : bind ≠ reveal) (serial : Nat)
    (owned : bindingOwnedBy graph b.sender bind = true)
    (committed : b.payload =
      ⟨.commitment bind (b.sender, .prepared serial), none, some ⟨bind⟩⟩)
    (same : o.sender = b.sender) (ordered : b.id.2 < o.id.2)
    (payload : L.Ty) (value : L.Val payload)
    (ref : FieldRef graph.layout (.binding b.sender payload)) (field : ref.field = .inr bind)
    (checks : List (GuardCheck graph.layout payload))
    (layout : graph.outputLayout reveal = .publication payload)
    (code : cast (congrArg (EventCode graph.layout) layout) (graph.nodes reveal) =
      .resolve b.sender payload ref checks)
    (opened : o.payload = ⟨.opening reveal (b.sender, .prepared serial) ⟨payload, value⟩,
      some ⟨(b.sender, .prepared serial), ⟨payload, value⟩⟩, some ⟨reveal⟩⟩) :
    ∀ m ∈ [b, o], countPermits [b, o] m = true := by
  intro m mem
  rcases List.mem_cons.mp mem with rfl | rest
  · rw [show [m, o] = [m] ++ [o] from rfl, countPermits_append_later _ _ _ (by
      intro other included _
      cases List.mem_singleton.mp included
      exact ordered.le)]
    exact count_permits_single_binding _ _ _ owned committed
  cases List.mem_singleton.mp rest
  have only (other) (earlier : EarlierOwnPacket [b, o] o other) : other = b := by
    rcases List.mem_cons.mp earlier.1 with first | last
    · exact first
    · cases List.mem_singleton.mp last
      exact ((Nat.lt_irrefl _) earlier.2.2).elim
  apply (countPermits_eq_true_iff ..).mpr
  refine ⟨by rw [opened]; simp, ?_, ?_⟩
  · simp only [CountCallCorrect, opened, nodeView_eq_resolve layout code]
    refine ⟨by simp [certifiedOpening], same, trivial, ?_⟩
    rw [field]
    exact ⟨b, ⟨List.mem_cons_self, same.symm, ordered⟩, congrArg WitnessedPacket.call committed⟩
  · intro other earlier
    rw [only other earlier, committed, opened]
    exact fun eq => distinct (Option.some.inj eq)

end Vegas.EventGraphRuntime
