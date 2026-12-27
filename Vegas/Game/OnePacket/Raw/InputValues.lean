module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Ledger.Basic
public import Vegas.Ledger.Menu.BoundedValues

@[expose] public section

/-! # The initial candidates are within the message bounds

If the bounds cover the values of the initial bindings
(`Vegas.Ledger.MessageBounds.CoversInputValues`), then every candidate that can be
opened at the start is within them (`Vegas.candidateValues_initial`).
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {bounds : MessageBounds setup.programOrderGraph}

/-- The message bounds cover every value of every initial binding input. -/
def Ledger.MessageBounds.CoversInputValues (bounds : MessageBounds
  setup.programOrderGraph) :
    Prop :=
  ∀ input owner payload, setup.programOrderGraph.inputLayout input = .binding owner payload →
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

variable {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}

variable {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}

/-- Every initial state of the supplied ledger has its openable candidates
within the bounds when the bounds cover the initial binding inputs. -/
theorem candidateValues_initial (covers : bounds.CoversInputValues)
    (state : Ledger.State setup.programOrderGraph) (member : state ∈ (initialDistribution
      setup).support) :
    bounds.CandidateValues state := by
  rw [initialDistribution, ledgerInitialDistribution, PMF.support_map] at member
  obtain ⟨initial, _, rfl⟩ := member
  rintro ⟨owner, slot⟩ raw found
  rw [Ledger.State.initial_candidate] at found
  cases slot with
  | prepared serial => cases found
  | initial input =>
      obtain ⟨inputOwner, payload, typed, layoutEq, rfl⟩ :=
        openable_of_candidateOfValue owner _ _ raw found
      exact covers input inputOwner payload layoutEq typed

end Vegas
