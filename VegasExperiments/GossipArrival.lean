module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveMessageReadout
public import GameTheoryExtensions.Math.Probability.Support
public import GameTheoryExtensions.Math.Probability.Uniform

@[expose] public section

/-! # Independent pending arrivals between client decisions

At each modeled decision boundary a still-pending packet can reach the
client with its route's probability. Authenticated copies already known to
the client are retained in its recall. Sampling them again has no effect.
-/

noncomputable section

namespace VegasExperiments.GossipArrival

open Interaction GameTheory.Math.Probability

abbrev Rate := Set.Icc (0 : ℝ) 1

variable {Id : Type} [DecidableEq Id]

/-- Independent delivery trials for distinct packet identities. -/
def arrivals (rate : Id → Rate) : List Id → PMF (Finset Id)
  | [] => PMF.pure ∅
  | id :: rest =>
    let remaining := arrivals rate rest
    mix (rate id).val (rate id).property.1 (rate id).property.2
      (remaining.map (insert id)) remaining

theorem arrivals_subset (rate : Id → Rate) (ids : List Id) (sample : Finset Id)
    (reached : sample ∈ (arrivals rate ids).support) : sample ⊆ ids.toFinset := by
  induction ids generalizing sample with
  | nil =>
    have equal := (PMF.mem_support_pure_iff _ _).mp reached
    simp [equal]
  | cons id rest ih =>
    have supported := support_mix_subset (rate id).val (rate id).property.1
      (rate id).property.2 ((arrivals rate rest).map (insert id)) (arrivals rate rest) reached
    rcases supported with included | missed
    · obtain ⟨tail, law, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp included
      simpa only [List.toFinset_cons, Finset.insert_subset_iff] using
        ⟨Finset.mem_insert_self id rest.toFinset,
          (ih tail law).trans (Finset.subset_insert id rest.toFinset)⟩
    · exact (ih sample missed).trans (by
        simp only [List.toFinset_cons]
        exact Finset.subset_insert ..)

theorem empty_supported (rate : Id → Rate) (ids : List Id)
    (mayMiss : ∀ id ∈ ids, (rate id).val < 1) : ∅ ∈ (arrivals rate ids).support := by
  induction ids with
  | nil => exact (PMF.mem_support_pure_iff _ _).mpr rfl
  | cons id rest ih =>
    unfold arrivals
    exact mem_support_mix_right (rate id).val (rate id).property.1 (rate id).property.2
      (mayMiss id List.mem_cons_self) (ih fun other member =>
        mayMiss other (List.mem_cons_of_mem id member))

/-- Under nondegenerate route probabilities every subset of pending
identifiers is a possible arrival pattern. -/
theorem subset_supported (rate : Id → Rate) (ids : List Id)
    (nondegenerate : ∀ id ∈ ids, 0 < (rate id).val ∧ (rate id).val < 1)
    (sample : Finset Id) (sub : sample ⊆ ids.toFinset) :
    sample ∈ (arrivals rate ids).support := by
  induction ids generalizing sample with
  | nil =>
    have equal : sample = ∅ := Finset.subset_empty.mp sub
    exact (PMF.mem_support_pure_iff _ _).mpr equal
  | cons id rest ih =>
    have later := fun other member => nondegenerate other (List.mem_cons_of_mem id member)
    have atHead := nondegenerate id List.mem_cons_self
    have fromTail (other : Id) (member : other ∈ sample) (different : other ≠ id) :
        other ∈ rest.toFinset := by
      have present := sub member
      simpa only [List.toFinset_cons, Finset.mem_insert, different, false_or] using present
    by_cases delivered : id ∈ sample
    · have erased : sample.erase id ⊆ rest.toFinset := by
        intro other member
        exact fromTail other (Finset.mem_erase.mp member).2 (Finset.mem_erase.mp member).1
      exact mem_support_mix_left (rate id).val (rate id).property.1 (rate id).property.2
        atHead.1 ((PMF.mem_support_map_iff _ _ _).mpr
          ⟨sample.erase id, ih later _ erased, Finset.insert_erase delivered⟩)
    · exact mem_support_mix_right (rate id).val (rate id).property.1 (rate id).property.2
        atHead.2 (ih later sample fun other member =>
          fromTail other member (fun equal => delivered (equal ▸ member)))

section

variable {Player Payload : Type} [DecidableEq Player]

/-- Sample independent arrivals, counting copies of the same identity once. -/
def sample (rate : Player → Message Player Payload → Rate) (who : Player)
    (pending : List (Message Player Payload)) : PMF (Finset (MessageId Player)) :=
  let ids := (pending.map Message.id).toFinset.toList
  arrivals (fun id =>
    ((pending.find? fun message => message.id = id).map (rate who)).getD
      ⟨0, le_rfl, zero_le_one⟩) ids

def observe (rate : Player → Message Player Payload → Rate) :
    MessageNetwork.ObservationRule Player Payload :=
  MessageNetwork.ObservationRule.fromPending (sample rate)

theorem sample_finite (rate : Player → Message Player Payload → Rate) (who : Player)
    (pending : List (Message Player Payload)) : (sample rate who pending).support.Finite := by
  apply (pending.map Message.id).toFinset.powerset.finite_toSet.subset
  intro sample supported
  have included := arrivals_subset _ _ _ supported
  simpa only [Finset.mem_coe, Finset.mem_powerset, Finset.toList_toFinset] using included

instance (rate : Player → Message Player Payload → Rate) : (observe rate).FiniteSupport where
  support_finite who context := sample_finite rate who context.pending

theorem empty_observation_supported (rate : Player → Message Player Payload → Rate)
    (who : Player) (pending : List (Message Player Payload))
    (mayMiss : ∀ message ∈ pending, (rate who message).val < 1) :
    ∅ ∈ (sample rate who pending).support := by
  apply empty_supported
  intro id _
  cases found : pending.find? (fun message => message.id = id) with
  | none => exact zero_lt_one
  | some message => exact mayMiss message (List.mem_of_find?_eq_some found)

theorem observation_supported (rate : Player → Message Player Payload → Rate)
    (who : Player) (pending : List (Message Player Payload))
    (nondegenerate : ∀ message ∈ pending, 0 < (rate who message).val ∧ (rate who message).val < 1)
    (selected : Finset (MessageId Player)) :
    selected ∈ (sample rate who pending).support ↔
      selected ⊆ (pending.map Message.id).toFinset := by
  constructor
  · intro supported
    simpa only [Finset.toList_toFinset] using arrivals_subset _ _ _ supported
  · intro sub
    apply subset_supported
    · intro id member
      cases found : pending.find? (fun message => message.id = id) with
      | none =>
        have inPool := List.mem_toFinset.mp (Finset.mem_toList.mp member)
        obtain ⟨message, present, same⟩ := List.mem_map.mp inPool
        have absent := (List.find?_eq_none.mp found) message present
        simp [same] at absent
      | some message => exact nondegenerate message (List.mem_of_find?_eq_some found)
    · simpa only [Finset.toList_toFinset] using sub

end

section

variable {Player Payload : Type} [DecidableEq Player]

/-- Keep only pending foreign packets the recipient has yet to learn.
The visible archive's order is supplied by the pool. -/
def fresh (network : MessageNetwork Player Payload) (who : Player)
    (arrived : Finset (MessageId Player)) : Finset (MessageId Player) :=
  arrived.filter (fun id => id.1 ≠ who ∧
    id ∈ (network.pending.map Message.id).toFinset ∧
    ¬ (network.known who).any (fun packet => packet.id = id))

theorem learn_fresh (network : MessageNetwork Player Payload) (who : Player)
    (arrived : Finset (MessageId Player)) :
    network.learn who (fresh network who arrived) = network.learn who arrived := by
  let ids := (network.pending.map Message.id).eraseDups
  have same : (ids.filter fun id => id.1 ≠ who ∧ id ∈ fresh network who arrived ∧
        ¬ (network.known who).any (fun packet => packet.id = id)) =
      (ids.filter fun id => id.1 ≠ who ∧ id ∈ arrived ∧
        ¬ (network.known who).any (fun packet => packet.id = id)) := by
    apply List.filter_congr
    intro id member
    have pending : id ∈ (network.pending.map Message.id).toFinset :=
      List.mem_toFinset.mpr (List.mem_eraseDups.mp member)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, fresh, Finset.mem_filter, pending, true_and]
    tauto
  unfold MessageNetwork.learn
  rw [same]

end

/-- A more detailed transport may differ on internal arrival events. At
the same decision it is enough to match the conditional law of useful
arrivals. Replay, known copies, and the samples for the recipient's own
packets can differ without changing execution. -/
theorem decision_delivery_law {Player : Type} [DecidableEq Player]
    (app : ReactiveApplication Player) (execution : app.Execution) (who : Player)
    (physical : PMF (Finset (MessageId Player)))
    (matching : physical.map (fresh execution.network who) =
      (app.observePending who (execution.observationContext _)).map (fresh execution.network who)) :
    physical.map (execution.sampledActivation app who) =
      execution.environmentStep app (.activate who) := by
  have same (sample : Finset (MessageId Player)) :
      execution.sampledActivation app who (fresh execution.network who sample) =
        execution.sampledActivation app who sample := by
    simp only [ReactiveApplication.Execution.sampledActivation, learn_fresh]
  have projection := congrArg (fun law => law.map (execution.sampledActivation app who)) matching
  simpa only [PMF.map_comp, Function.comp_def, same,
    ReactiveApplication.Execution.activation_samples] using projection

/-- At a fixed decision, a private read with no effect on the runtime can
be absorbed into the policy. A private random choice to skip the read is
simulated by ignoring the observation in that branch. -/
theorem erase_local_read {View Action : Type} (view : View) (read : PMF Bool)
    (choose : Option View → PMF Action) :
    ((read.map fun requests => if requests then some view else none).bind choose) =
      read.bind (fun requests => if requests then choose (some view) else choose none) := by
  rw [PMF.bind_map]
  congr 1
  funext requests
  cases requests <;> rfl

end VegasExperiments.GossipArrival
