module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Replay.Points
public import Vegas.Source.AuthenticOpening

@[expose] public section

/-! # Decoded points carry the static data of the program

A point of the program that is decoded from the contract's state carries the guards and the
publication status that the program has at that point (`Vegas.decodedPoint_staticAt`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel GameTheory.Math.Probability Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- **The prefix decoder carries the program's static data.** A source point
decoded from a registry and a publication status carries, at its program point,
the registry and publication status the program carries there. -/
theorem decodeSourcePrefix?_staticAt {Field : Type} [DecidableEq Field]
    {layout : Field → EventGraph.EventField Player L} :
    ∀ (count : Nat) {Γ : SourceCtx Player L} {openNames : Finset VarId}
      (program : SourceProgram Player L Γ openNames) (refs : ContextRefs layout Γ)
      (registry : Registry Γ) (revelations : Revelations Γ)
      (outputs : ∀ event, EventGraph.FieldRef layout (outputLayout program event))
      (store : EventGraph.Store layout) (history : History Player L)
      (disqualifications : Disqualifications Player)
      (point : ProtocolState program),
      decodeSourcePrefix? program refs registry revelations outputs count store history
        disqualifications =
          some point →
        ProtocolState.StaticAt program registry revelations point
  | 0, _, _, program, refs, registry, revelations, outputs, store, history, disqualifications,
    point,
      decoded => by
      simp only [decodeSourcePrefix?] at decoded
      obtain ⟨state, _, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact ProtocolState.staticAt_entry program _ rfl rfl
  | _ + 1, _, _, .ret _, _, _, _, _, _, _, _, _, decoded => by
      simp only [decodeSourcePrefix?, reduceCtorEq] at decoded
  | count + 1, _, _, .sample _ _ _ next, refs, registry, revelations, outputs, store, history,
      disqualifications, point, decoded => by
      simp only [decodeSourcePrefix?] at decoded
      obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact decodeSourcePrefix?_staticAt count next _ _ _ _ store history disqualifications rest
        read
  | count + 1, _, _, .commit _ _ _ _ next, refs, registry, revelations, outputs, store, history,
      disqualifications, point, decoded => by
      simp only [decodeSourcePrefix?] at decoded
      obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact decodeSourcePrefix?_staticAt count next _ _ _ _ store history disqualifications rest
        read
  | count + 1, _, _, .reveal _ _ _ _ _ _ next, refs, registry, revelations, outputs, store,
      history, disqualifications, point, decoded => by
      simp only [decodeSourcePrefix?] at decoded
      obtain ⟨rest, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
      exact decodeSourcePrefix?_staticAt count next _ _ _ _ store history disqualifications rest
        read

variable {setup : Setup (Player := Player) (L := L)}

/-- A decoded point is the source prefix decoding at the configuration's
completed prefix. -/
theorem decodedPoint_isPrefix {config : setup.informationGraph.Config} {point : ProtocolState
  setup.program}
    (decoded : decodedPoint setup config = some point) :
    ∃ rank, config.cut.IsPrefix rank ∧ sourceServicePrefix? setup rank config = some point := by
  unfold decodedPoint at decoded
  split at decoded
  · rename_i ordered
    exact ⟨_, ordered.choose_spec, decoded⟩
  · cases decoded

/-- A decoded point carries the program's registry and publication status. -/
theorem decodedPoint_staticAt {config : setup.informationGraph.Config}
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) point := by
  obtain ⟨rank, _, read⟩ := decodedPoint_isPrefix decoded
  exact decodeSourcePrefix?_staticAt rank setup.program _ _ _ _ _ _ _ point read

end Vegas
