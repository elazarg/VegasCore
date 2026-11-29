module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.GossipArrival

@[expose] public section

/-! # Age-dependent gossip

The input ordinal identifies when an authenticated packet was admitted.
The same pending list can therefore yield different private observations
at different decision times. An arrival stays available in player recall.
-/

noncomputable section

namespace VegasExperiments.AgeGossip

open Interaction GameTheory.Math.Probability

variable {Player Payload : Type} [DecidableEq Player]

/-- The last service snapshot preceding the indexed transmission. -/
def emittedAt (context : MessageNetwork.ObservationContext Player Payload)
    (id : MessageId Player) : Option Nat := do
  let index ← (context.inputs.map Message.id).idxOf? id
  let snapshot ← context.history.reverse.find? (fun snapshot => snapshot.2 ≤ index)
  pure snapshot.1

/-- The sending interval is the last snapshot before the admission ordinal
became part of the recorded input prefix. -/
theorem emittedAt_of_admission_interval
    (context : MessageNetwork.ObservationContext Player Payload) (id : MessageId Player)
    (index sent count : Nat) (earlier later : List (Nat × Nat))
    (position : (context.inputs.map Message.id).idxOf? id = some index)
    (transcript : context.history = earlier ++ (sent, count) :: later)
    (before : count ≤ index) (after : ∀ mark ∈ later, index < mark.2) :
    emittedAt context id = some sent := by
  have missing : later.reverse.find? (fun mark => mark.2 ≤ index) = none := by
    apply List.find?_eq_none.mpr
    intro mark member
    simpa only [decide_eq_true_eq] using not_le_of_gt (after mark (List.mem_reverse.mp member))
  simp [emittedAt, position, transcript, List.reverse_append, missing, before]

/-- A recipient's arrival rate can depend on the age of an authentic
pending packet. The rate is evaluated at the decision's clock. -/
def byAge (rate : Player → Message Player Payload → Nat → GossipArrival.Rate) :
    MessageNetwork.ObservationRule Player Payload := fun who context =>
  GossipArrival.sample (fun reader packet => match emittedAt context packet.id with
    | some sent => rate reader packet (context.clock - sent)
    | none => ⟨0, le_rfl, zero_le_one⟩) who context.pending

instance (rate : Player → Message Player Payload → Nat → GossipArrival.Rate) :
    (byAge rate).FiniteSupport where
  support_finite who context := by
    unfold byAge
    exact GossipArrival.sample_finite _ _ _

/-- Each route uses the admission clock to place delivery at an absolute
clock, or to specify that the packet never arrives. Reads never resample
the resulting delivery. -/
def scheduled (arrival : Player → Message Player Payload → Nat → Option Nat) :
    MessageNetwork.ObservationRule Player Payload := fun who context =>
  PMF.pure ((context.pending.filter fun packet =>
    ((emittedAt context packet.id).bind (arrival who packet)).any (· ≤ context.clock)).map
      Message.id).toFinset

instance (arrival : Player → Message Player Payload → Nat → Option Nat) :
    (scheduled arrival).FiniteSupport where
  support_finite _ _ := by simp [scheduled]

/-- The stationary case with a fixed transit time for each packet and route. -/
abbrev fixedDelay (delay : Player → Message Player Payload → Nat) :
    MessageNetwork.ObservationRule Player Payload :=
  scheduled (fun who packet sent => some (sent + delay who packet))

/-- Transport can measure time by service event order, including between
decisions at the same ledger clock. Positions stay internal to delivery. -/
def serviceOrderContext (context : MessageNetwork.ObservationContext Player Payload) :
    MessageNetwork.ObservationContext Player Payload :=
  { context with
    clock := context.history.length
    history := context.history.mapIdx fun index snapshot => (index, snapshot.2) }

def onServiceOrder (observe : MessageNetwork.ObservationRule Player Payload) :
    MessageNetwork.ObservationRule Player Payload := fun who context =>
  observe who (serviceOrderContext context)

instance (observe : MessageNetwork.ObservationRule Player Payload) [observe.FiniteSupport] :
    (onServiceOrder observe).FiniteSupport where
  support_finite who _ := MessageNetwork.ObservationRule.FiniteSupport.support_finite
    (leaks := observe) who _

/-- On the same pending batch, observing earlier and observing later give
different laws as an actual delivery crosses the chosen boundary. -/
theorem fixedDelay_distinguishes_ages (recipient : Player) (packet : Message Player Payload)
    (sent delay : Nat) (positive : 0 < delay) :
    fixedDelay (fun _ _ => delay) recipient ⟨[packet], [packet], sent, [(sent, 0)]⟩ =
        PMF.pure ∅ ∧
    fixedDelay (fun _ _ => delay) recipient ⟨[packet], [packet], sent + delay, [(sent, 0)]⟩ =
        PMF.pure {packet.id} := by
  have early : ¬ sent + delay ≤ sent := by omega
  simp [fixedDelay, scheduled, emittedAt, List.idxOf?_cons, early]

/-- An ordered delivery can cross a decision even at a fixed ledger clock. -/
theorem ordered_delivery_at_same_clock (recipient : Player) (packet : Message Player Payload)
    (clock : Nat) :
    let observe := onServiceOrder (fixedDelay (fun _ _ => 2))
    observe recipient ⟨[packet], [packet], clock, [(clock, 0)]⟩ = PMF.pure ∅ ∧
    observe recipient ⟨[packet], [packet], clock, [(clock, 0), (clock, 1)]⟩ =
      PMF.pure {packet.id} := by
  simp [onServiceOrder, serviceOrderContext, fixedDelay, scheduled, emittedAt, List.idxOf?_cons]

end VegasExperiments.AgeGossip
