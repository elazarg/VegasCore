module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealService
public import Vegas.Pending.ReactiveBoundedValues

@[expose] public section

/-! # The initial candidates are within the message bounds

If the bounds cover the values of the initial bindings
(`Vegas.EventGraphRuntime.MessageBounds.CoversInputValues`), then every candidate that can be
opened at the start is within them (`Vegas.candidateValues_initial`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {bounds : MessageBounds setup.informationGraph}

/-- The message bounds cover every value of every initial binding input. -/
def EventGraphRuntime.MessageBounds.CoversInputValues (bounds : MessageBounds
  setup.informationGraph) :
    Prop :=
  ∀ input owner payload, setup.informationGraph.inputLayout input = .binding owner payload →
    ∀ value : L.Val payload, (⟨payload, value⟩ : Raw L) ∈ bounds.values

omit [IExpr.ResultTypes L] in
/-- A typed initial value makes openable only a value of a binding field. -/
private theorem openable_of_candidateOfValue (owner : Player)
    (kind : EventGraph.EventField Player L) (value : kind.Value) (raw : Raw L)
    (found : State.candidateOfValue owner kind value = .openable raw) :
    ∃ (inputOwner : Player) (payload : L.Ty) (typed : L.Val payload),
      kind = .binding inputOwner payload ∧ raw = ⟨payload, typed⟩ := by
  cases kind with
  | publicData | publication | privateInput => cases found
  | binding inputOwner payload =>
      simp only [State.candidateOfValue] at found
      split_ifs at found
      cases value with
      | failure => cases found
      | success typed => cases found; exact ⟨inputOwner, payload, typed, rfl, rfl⟩

variable {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- Every initial state of the supplied runtime has its openable candidates
within the bounds when the bounds cover the initial binding inputs. -/
theorem candidateValues_initial (covers : bounds.CoversInputValues)
    (state : EventGraphRuntime.State setup.informationGraph) (member : state ∈ (initialDistribution
      setup).support) :
    bounds.CandidateValues state := by
  rw [initialDistribution, serviceInitialDistribution, PMF.support_map] at member
  obtain ⟨initial, _, rfl⟩ := member
  rintro ⟨owner, slot⟩ raw found
  rw [EventGraphRuntime.State.initial_candidate] at found
  cases slot with
  | prepared serial => cases found
  | initial input =>
      obtain ⟨inputOwner, payload, typed, layoutEq, rfl⟩ :=
        openable_of_candidateOfValue owner _ _ raw found
      exact covers input inputOwner payload layoutEq typed

end Vegas
