module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Settlement

@[expose] public section

/-! # Recognition of the marked first pass from the signed transcript -/

noncomputable section
namespace Vegas.Examples.OffPathAudit

open Interaction Ledger Player

def firstPass (x y c d : app.Action) :=
  respondAt (respondAt (respondAt (respondAt start first x) second y) productCheck c)
    equalityCheck d

def Markers (inputs : List (Message Player (EnvelopeContent graph))) : Prop :=
  inputs.length = 4 ∧ (inputs.take 4).map (fun m => if isMarker m.sender m.payload.packet then
    some m.sender else none) = order.map some

private theorem packet_of_test (i : Player) (s : Submission graph)
    (h : (if isMarker i s.prepared.packet then some i else none) = some i) :
    s.prepared.packet = marker i := by
  split at h
  · exact (isMarker_iff ..).mp ‹_›
  · cases h

/-- Four admissions require an actual packet at every activation. The signed packets and
the empty first-pass evidence catalogue then identify all four raw actions. -/
theorem actions_of_markers (x y c d : app.Action)
    (legal : ∀ a ∈ [x, y, c, d], ∀ s, a.transmission = some s → s ∈ bounds.submissions [])
    (good : Markers (firstPass x y c d).network.inputs) :
    x = ⟨some (mark first)⟩ ∧ y = ⟨some (mark second)⟩ ∧
    c = ⟨some (mark productCheck)⟩ ∧ d = ⟨some (mark equalityCheck)⟩ := by
  obtain ⟨card, wire⟩ := good
  rcases x with ⟨_ | x⟩ <;> rcases y with ⟨_ | y⟩ <;>
    rcases c with ⟨_ | c⟩ <;> rcases d with ⟨_ | d⟩ <;> cases card
  change [if isMarker first x.prepared.packet then some first else none,
    if isMarker second y.prepared.packet then some second else none,
    if isMarker productCheck c.prepared.packet then some productCheck else none,
    if isMarker equalityCheck d.prepared.packet then some equalityCheck else none] = _ at wire
  change _ = [some first, some second, some productCheck, some equalityCheck] at wire
  simp only [List.cons.injEq, and_true] at wire
  obtain ⟨hx,hy,hc,hd⟩ := wire
  have unique (i : Player) (s : Submission graph)
      (mem : (⟨some s⟩ : app.Action) ∈ [⟨some x⟩, ⟨some y⟩, ⟨some c⟩, ⟨some d⟩])
      (test : (if isMarker i s.prepared.packet then some i else none) = some i) :
      s = mark i := unique_mark i s (legal _ mem _ rfl) (packet_of_test i s test)
  rw [unique _ x (by simp) hx, unique _ y (by simp) hy, unique _ c (by simp) hc,
    unique _ d (by simp) hd]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The fifth builder snapshot fixes whether any packet is disclosed later. -/
def Rejected (ex : app.Execution) : Prop :=
  ∃ entry, ex.environmentRecall[4]? = some entry ∧
    entry.beforeView.network.inputs <+: ex.network.inputs ∧
    ¬ Markers entry.beforeView.network.inputs

theorem rejected_announcement (ex : app.Execution) (rejected : Rejected ex) :
    announcement (ex.observationContext app) = ∅ := by
  obtain ⟨entry, atEntry, ⟨extra, tail⟩, bad⟩ := rejected
  unfold announcement
  split
  · rename_i good
    exfalso
    apply bad
    have snap := good.2.1
    change (((ex.environmentRecall.map _)[4]?).map Prod.snd).getD _ = 4 at snap
    rw [List.getElem?_map, atEntry] at snap
    change entry.beforeView.network.inputs.length = 4 at snap
    refine ⟨snap, ?_⟩
    have calls := good.2.2
    change (ex.network.inputs.take 4).map _ = _ at calls
    rw [← tail, ← snap, List.take_left] at calls
    have take : entry.beforeView.network.inputs.take 4 = entry.beforeView.network.inputs :=
      List.take_of_length_le snap.le
    exact (congrArg (List.map (fun m : Message Player app.Payload =>
      if isMarker m.sender m.payload.packet then some m.sender else none)) take).trans calls
  · rfl

theorem Rejected.extends {a b : app.Execution} (bad : Rejected a)
    (logs : a.environmentRecall <+: b.environmentRecall)
    (inputs : a.network.inputs <+: b.network.inputs) : Rejected b := by
  obtain ⟨entry, found, prev, missing⟩ := bad
  obtain ⟨rest, h⟩ := logs
  exact ⟨entry, h ▸ List.getElem?_append_left (List.getElem?_eq_some_iff.mp found).1 |>.trans found,
    prev.trans inputs, missing⟩

theorem failed_fifth (ex : app.Execution) (size : ex.environmentRecall.length = 4)
    (failed : ¬ Markers ex.network.inputs) :
    announcement (ex.observationContext app) = ∅ ∧ Rejected (activate first ex) := by
  have empty : announcement (ex.observationContext app) = ∅ := by
    unfold announcement
    split
    · rename_i good
      apply False.elim (failed ⟨?_, good.2.2⟩)
      have hits := good.2.1
      change (((ex.environmentRecall.map _)[4]?).map Prod.snd).getD _ = 4 at hits
      rwa [List.getElem?_eq_none (by simp [size])] at hits
    · rfl
  refine ⟨empty, ⟨⟨ex.observeEnvironment app, .activate first⟩, ?_, ⟨[], by simp [activate,
    ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn]; rfl⟩, failed⟩⟩
  change (ex.environmentRecall ++ [_])[4]? = _
  rw [← size, List.getElem?_append_right (le_refl _)]
  simp

def Quiet (ex : app.Execution) : Prop := ∀ i, ex.network.leaked i = []

theorem quiet_activate {ex : app.Execution} (q : Quiet ex) (i : Player)
    (empty : announcement (ex.observationContext app) = ∅) : Quiet (activate i ex) := by
  intro j
  simpa [activate, ReactiveApplication.Execution.sampledActivation, empty] using q j

theorem quiet_respond {ex : app.Execution} (q : Quiet ex) (i : Player) (a : app.Action) :
    Quiet (ex.respond app i a) := by
  rcases a with ⟨_ | s⟩ <;> exact q

theorem rejected_invariant : raw.RunInvariant builder (fun ex => Rejected ex ∧ Quiet ex) := by
  constructor
  · rintro ex i a ⟨bad,q⟩ _
    refine ⟨bad.extends ?_ ?_, quiet_respond q i a⟩
    · rw [app.respond_environmentRecall]
    · rcases a with ⟨_ | s⟩
      · exact ⟨[], by rw [List.append_nil]; rfl⟩
      · exact ⟨[_], rfl⟩
  · rintro ex next cmd ⟨bad,q⟩ _ moved
    refine ⟨bad.extends ?_ ?_, ?_⟩
    · rw [app.environmentStep_environmentRecall ex next cmd moved]
      exact ⟨[_], rfl⟩
    · rw [app.environmentStep_inputs ex next cmd moved]
    · apply app.environmentStep_cases ex next cmd moved (predicate := fun _ next => Quiet next)
      · exact q
      · intro i selected seen
        change selected ∈ (PMF.pure (announcement _)).support at seen
        rw [(PMF.mem_support_pure_iff ..).mp seen, rejected_announcement ex bad,
          MessageNetwork.learn_empty]
        exact q
      · intro id
        unfold Quiet ReactiveApplication.Execution.includePending
        simp only [MessageNetwork.includePending]
        cases ex.network.lookup id <;> exact q
      · intro cmd state _; exact q

abbrev proto := raw.protocol (initialDistribution setup) horizon builder
abbrev model := raw.information (initialDistribution setup) horizon builder
abbrev idle (n : Nat) (ex : app.Execution) : app.ProtocolState := some ⟨n, none, ex⟩
abbrev active (n : Nat) (i : Player) (ex : app.Execution) : app.ProtocolState :=
  some ⟨n, some i, ex⟩

abbrev Called (ex : app.Execution) (i : Player) :=
  builder ex.environmentRecall (ex.observeEnvironment app) = PMF.pure (.activate i)

theorem activation_step (n : Nat) (ex : app.Execution) (i : Player)
    (called : Called ex i) (joint : Player → Option app.Action) :
    app.transition (initialDistribution setup) horizon builder (idle (n+1) ex) joint =
      PMF.pure (active n i (activate i ex)) := by
  change (builder _ _).bind _ = _
  rw [called, PMF.pure_bind,
    ReactiveApplication.Execution.activation_samples]
  change ((PMF.pure _).map _).map _ = _
  erw [PMF.pure_map, PMF.pure_map]
  rfl

end Vegas.Examples.OffPathAudit
