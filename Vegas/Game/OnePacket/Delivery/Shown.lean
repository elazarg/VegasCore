module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Replay.Cells
public import Vegas.Game.RecordForm.ProgramOutline
public import Vegas.Game.Graph.PublicCells
public import Vegas.Game.Graph.FieldCells
public import Vegas.Game.Graph.VisibleCells
public import Vegas.EventGraph.Canonical.Normalization
public import Vegas.Game.OnePacket.Replay
public import Vegas.Game.Ledger.Basic
public import Vegas.Source.Protocol.Termination

@[expose] public section

/-! # What the program shows

A program point shows what the contract shows the public there (`Vegas.pointObservation`,
`Vegas.publicObserve_eq_of_decoded`) and, if the next instruction opens a commitment, the
value in it (`Vegas.toOpen`). The value is hidden from the other players, and its owner is the
one who opens it.

The value is a function of what the opener knows, and what the opener knows matters as long as it
follows the rules (`Vegas.ProgramOutline.shown_eq`). Once the value is opened, it can be read off
the publication. So a history determines what its predecessor showed, unless somebody has left in
between (`Vegas.ProgramOutline.Moves.back`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Ledger

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- A revealed cell is a commitment, and its reveal writes a publication of its type. -/
theorem SourceProgram.revealedCell_eq_some : ∀ {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) {event : Fin (eventCount program)}
    {cell : VarId × CellTy Player L}, revealedCell program event = some cell →
      ∃ owner payload, cell = (cell.1, .commitment owner payload) ∧
        (eventCell program event).2 = .publication payload
  | _, _, .ret _, event, _, _ => Fin.elim0 event
  | _, _, .sample _ _ _ next, event, _, revealed
  | _, _, .commit _ _ _ _ next, event, _, revealed => by
      cases event using Fin.cases with
      | zero => cases revealed
      | succ event => exact revealedCell_eq_some next revealed
  | _, _, .reveal _ _ _ _ _ _ next, event, _, revealed => by
      cases event using Fin.cases with
      | zero => cases revealed; exact ⟨_, _, rfl, rfl⟩
      | succ event => exact revealedCell_eq_some next revealed

/-- A step past a reveal records the revealed commitment. -/
theorem SourceProgram.ProtocolState.revealedInto_of_step : ∀ {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) {before after : ProtocolState program}
    {joint : Player → Option (OwnAction Player L)} {event : Fin (eventCount program)}
    {name : VarId} {owner : Player} {payload : L.Ty},
    after ∈ (step program before joint).support →
    event.val + remaining program before = instructionCount program →
    revealedCell program event = some (name, .commitment owner payload) →
      RevealedInto program after owner payload name (eventCell program event).1 := by
  intro Γ O program
  induction program with
  | ret => exact fun {_ _ _ event} => Fin.elim0 event
  | sample _ _ _ next ih | commit _ _ _ _ next ih =>
      intro before after joint event name owner payload reached position revealed
      cases event using Fin.cases with
      | zero => cases revealed
      | succ event =>
      cases before with
      | inl _ =>
          change event.val + 1 + (instructionCount next + 1) = instructionCount next + 1 at position
          omega
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨_, inner, rfl⟩ := reached
          change event.val + 1 + remaining next rest = instructionCount next + 1 at position
          exact ih (event := event) inner (by omega) revealed
  | reveal published _ _ _ source _ next ih =>
      intro before after joint event name owner payload reached position revealed
      cases before with
      | inl config =>
          cases event using Fin.cases with
          | zero =>
              simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff] at reached
              subst reached
              cases revealed
              have current : ∀ {Γ : SourceCtx Player L} {O : Finset VarId}
                  (program : SourceProgram Player L Γ O) (config : Config Player L Γ),
                  currentConfig program (entry program config) = ⟨Γ, config⟩ := by
                intro _ _ program _
                cases program <;> rfl
              change ((currentConfig next (entry next _)).2).RevealedInto _ _ _ _
              rw [current]
              refine ⟨.there source, .here, ?_⟩
              dsimp only [revealSuccessor]
              exact Revelations.reveal_source _ source
          | succ event =>
              change event.val + 1 + (instructionCount next + 1) = instructionCount next + 1
                at position
              omega
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨_, inner, rfl⟩ := reached
          cases event using Fin.cases with
          | zero =>
              have bound := remaining_le next rest
              change 0 + remaining next rest = instructionCount next + 1 at position
              omega
          | succ event =>
              change event.val + 1 + remaining next rest = instructionCount next + 1 at position
              exact ih (event := event) inner (by omega) revealed

/-- The next instruction is skipped exactly if its owner has failed. -/
theorem SourceProgram.ProtocolState.skips_iff {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {state : ProtocolState program} :
    PublicState.Skips program (shown program state) ↔ ∃ event owner,
      event.val + remaining program state = instructionCount program ∧
        eventOwner? program event = some owner ∧ owner ∈ disqualified program state := by
  have first {count total rest : Nat} {next : Fin count → Option Player} {gone : Finset Player}
      {head : Option Player} (bound : rest = total + 1) {skips : Prop}
      (same : skips ↔ ∃ owner, head = some owner ∧ owner ∈ gone) :
      skips ↔ ∃ (event : Fin (count + 1)) (owner : Player), event.val + rest = total + 1 ∧
        Fin.cases head next event = some owner ∧ owner ∈ gone := by
    refine same.trans ⟨fun ⟨owner, owns, inside⟩ => ⟨0, owner, by simp [bound], owns, inside⟩, ?_⟩
    rintro ⟨event, owner, place, owns, inside⟩
    obtain rfl : event = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact ⟨owner, owns, inside⟩
  have later {count total rest : Nat} {next : Fin count → Option Player} {gone : Finset Player}
      {head : Option Player} (bound : rest ≤ total) :
      (∃ (event : Fin count) (owner : Player), event.val + rest = total ∧
        next event = some owner ∧ owner ∈ gone) ↔
      ∃ (event : Fin (count + 1)) (owner : Player), event.val + rest = total + 1 ∧
        Fin.cases head next event = some owner ∧ owner ∈ gone := by
    constructor
    · rintro ⟨event, owner, place, owns, inside⟩
      exact ⟨event.succ, owner, by rw [Fin.val_succ]; omega, owns, inside⟩
    · rintro ⟨event, owner, place, owns, inside⟩
      cases event using Fin.cases with
      | zero => rw [Fin.val_zero] at place; omega
      | succ event =>
          exact ⟨event, owner, by rw [Fin.val_succ] at place; omega, owns, inside⟩
  induction program with
  | ret => exact iff_of_false id fun ⟨event, _⟩ => Fin.elim0 event
  | sample _ _ _ next ih =>
      cases state with
      | inl => exact first rfl (iff_of_false id fun ⟨_, none_, _⟩ => nomatch none_)
      | inr rest => exact ih.trans (later (remaining_le next rest))
  | commit _ owner _ _ next ih | reveal _ owner _ _ _ _ next ih =>
      cases state with
      | inl => exact first rfl ⟨fun gone => ⟨owner, rfl, gone⟩,
          fun ⟨_, same, gone⟩ => Option.some.inj same ▸ gone⟩
      | inr rest => exact ih.trans (later (remaining_le next rest))

/-- Whoever acts owns the next instruction. -/
theorem SourceProgram.ProtocolState.exists_event_of_actor {Γ : SourceCtx Player L}
    {O : Finset VarId} {program : SourceProgram Player L Γ O} {state : ProtocolState program}
    {who : Player} (acts : ProtocolView.actor who program (observe who program state) = some who) :
    ∃ event, event.val + remaining program state = instructionCount program ∧
      eventOwner? program event = some who := by
  induction program with
  | ret => cases acts
  | sample _ _ _ next ih =>
      cases state with
      | inl => cases acts
      | inr rest =>
          obtain ⟨event, place, owns⟩ := ih acts
          exact ⟨event.succ, (Nat.add_right_comm _ _ _).trans (congrArg (· + 1) place), owns⟩
  | commit _ owner _ _ next ih | reveal _ owner _ _ _ _ next ih =>
      cases state with
      | inl =>
          refine ⟨(0 : Fin (eventCount next + 1)), Nat.zero_add _, ?_⟩
          change ite _ _ _ = _ at acts
          split_ifs at acts
          exact acts
      | inr rest =>
          obtain ⟨event, place, owns⟩ := ih acts
          exact ⟨event.succ, (Nat.add_right_comm _ _ _).trans (congrArg (· + 1) place), owns⟩

section Cells

variable [DecidableEq (CellTy Player L)]

/-- The cell of an instruction is found once the instruction is executed. -/
theorem SourceProgram.ProtocolState.cell?_eventCell_isSome {Γ : SourceCtx Player L}
    {O : Finset VarId} (program : SourceProgram Player L Γ O) (state : ProtocolState program)
    (distinct : (Γ.map Prod.fst).Nodup) (event : Fin (eventCount program)) :
    (cell? program state (eventCell program event).1 (eventCell program event).2).isSome ↔
      event.val + remaining program state < instructionCount program := by
  induction program with
  | ret => exact Fin.elim0 event
  | sample _ fresh _ next ih | commit _ _ fresh _ next ih | reveal _ _ _ fresh _ _ next ih =>
      cases state with
      | inl config =>
          refine iff_of_false (fun found => ?_) fun (below : event.val +
            (instructionCount next + 1) < instructionCount next + 1) => by omega
          obtain ⟨_, found⟩ := Option.isSome_iff_exists.mp found
          exact eventCell_fresh _ event (State.mem_of_cell?_eq_some found)
      | inr rest =>
          have distinctNext := List.nodup_cons.mpr ⟨fresh, distinct⟩
          cases event using Fin.cases with
          | zero =>
              have bound := remaining_le next rest
              refine iff_of_true (Option.isSome_iff_exists.mpr
                ⟨_, cell?_eq_of_base _ _ next rest distinctNext .here⟩) ?_
              change 0 + remaining next rest < instructionCount next + 1
              omega
          | succ event =>
              refine (ih rest distinctNext event).trans ?_
              change _ ↔ event.val + 1 + remaining next rest < instructionCount next + 1
              omega

variable {setup : Setup (Player := Player) (L := L)}

/-- A field holds a value once its event is executed. -/
theorem pointStore_isSome_iff (point : ProtocolState setup.program)
    (field : setup.programOrderGraph.Field) :
    (pointStore setup point field).isSome ↔ ∀ event : setup.programOrderGraph.EventId,
      field = .inr event →
        event.val + ProtocolState.remaining setup.program point <
          instructionCount setup.program := by
  have general : (pointStore setup point field).isSome =
      (ProtocolState.cell? setup.program point (fieldCell setup field).1
        (fieldCell setup field).2).isSome := Option.isSome_map
  rw [general]
  cases field with
  | inl input =>
      obtain ⟨name, kind, source, rfl⟩ := exists_hasVar_of_inputId setup.context input
      rw [show fieldCell setup (.inl (inputId source)) = (name, kind) from inputId_get source,
        ProtocolState.cell?_eq_of_base name kind setup.program point setup.namesNodup source]
      exact iff_of_true rfl fun _ same => by cases same
  | inr event =>
      refine (ProtocolState.cell?_eventCell_isSome setup.program point setup.namesNodup
        event).trans ⟨fun executed other same => ?_, fun all => all event rfl⟩
      cases same
      exact executed

/-- Which fields hold a value depends on the position only. -/
theorem pointStore_isSome_congr {p q : ProtocolState setup.program}
    (same : ProtocolState.remaining setup.program p = ProtocolState.remaining setup.program q)
    (field : setup.programOrderGraph.Field) :
    (pointStore setup p field).isSome = (pointStore setup q field).isSome := by
  rw [Bool.eq_iff_iff, pointStore_isSome_iff, pointStore_isSome_iff, same]

/-- A step keeps the stored values. -/
theorem pointStore_step {p q : ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    {field : setup.programOrderGraph.Field} (stored : (pointStore setup p field).isSome) :
    pointStore setup q field = pointStore setup p field := by
  refine pointStore_eq_of_cell?_eq ?_
  obtain ⟨value, found⟩ := Option.isSome_iff_exists.mp (Option.isSome_map.symm.trans stored)
  rw [found]
  exact ProtocolState.cell?_step setup.program reached found

end Cells

section Definitions

variable (setup : Setup (Player := Player) (L := L))

open Classical in
/-- What the public observes at a program point. -/
def pointObservation (point : ProtocolState setup.program) :
    setup.programOrderGraph.PublicObservation where
  completionOrder := (List.finRange setup.programOrderGraph.order.eventCount).filter fun event =>
    event.val + ProtocolState.remaining setup.program point < instructionCount setup.program
  store := setup.programOrderGraph.publicStore (pointStore setup point)
  disqualifications := ProtocolState.disqualifications setup.program point

variable {setup} in
/-- The value that an event opens. -/
def openedBy (store : EventGraph.Store setup.programOrderGraph.layout)
    (event : setup.programOrderGraph.EventId) : Option (Raw L) :=
  match nodeView setup.programOrderGraph event with
  | .resolve _ payload binding _ _ _ => (binding.get? store).bind fun result =>
      match result with
      | .success value => some ⟨payload, value⟩
      | .failure => none
  | .bind .. | .sample .. => none

open Classical in
/-- The value that the next instruction opens, if it opens one and its owner has not failed. -/
def toOpen (point : ProtocolState setup.program) : Option (Raw L) :=
  ((List.finRange setup.programOrderGraph.order.eventCount).find? fun event =>
    event.val + ProtocolState.remaining setup.program point = instructionCount setup.program ∧
      ∀ who, setup.programOrderGraph.actor? event = some who →
        who ∉ ProtocolState.disqualified setup.program point).bind
          (openedBy (pointStore setup point))

/-- What the public observes, and the value that is opened next. -/
@[ext] structure Shown where
  observation : setup.programOrderGraph.PublicObservation
  toOpen : Option (Raw L)

/-- **What the program shows.** -/
def shown (state : setup.ProtocolState) : Option (Shown setup) :=
  state.map fun point => ⟨pointObservation setup point, toOpen setup point⟩

end Definitions

variable {setup : Setup (Player := Player) (L := L)}

theorem shown_eq_none {state : setup.ProtocolState} (same : shown setup state = none) :
    state = none :=
  Option.map_eq_none_iff.mp same

open Classical in
/-- The value that is opened next, by the event that is next. -/
theorem toOpen_eq {point : ProtocolState setup.program} {event : setup.programOrderGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program point =
      instructionCount setup.program)
    (active : ∀ who, setup.programOrderGraph.actor? event = some who →
      who ∉ ProtocolState.disqualified setup.program point) :
    toOpen setup point = openedBy (pointStore setup point) event := by
  classical
  unfold toOpen
  cases first : (List.finRange setup.programOrderGraph.order.eventCount).find? (fun event =>
      event.val + ProtocolState.remaining setup.program point = instructionCount setup.program ∧
        ∀ who, setup.programOrderGraph.actor? event = some who →
          who ∉ ProtocolState.disqualified setup.program point) with
  | none =>
      exact (List.find?_eq_none.mp first event (List.mem_finRange event)
        (decide_eq_true ⟨place, active⟩)).elim
  | some other =>
      have place' := (of_decide_eq_true (List.find?_some
        (p := fun event : setup.programOrderGraph.EventId => decide (event.val +
          ProtocolState.remaining setup.program point = instructionCount setup.program ∧
            ∀ who, setup.programOrderGraph.actor? event = some who →
              who ∉ ProtocolState.disqualified setup.program point)) first)).1
      rw [show other = event from Fin.ext (by omega), Option.bind_some]

theorem openedBy_congr {left right : EventGraph.Store setup.programOrderGraph.layout}
    {event : setup.programOrderGraph.EventId}
    (same : ∀ field, (setup.programOrderGraph.nodes event).resolutionField? = some field →
      left field = right field) : openedBy left event = openedBy right event := by
  unfold openedBy
  cases node : nodeView setup.programOrderGraph event with
  | bind | sample => rfl
  | resolve owner payload binding checks outputEq codeEq =>
      simp only
      rw [binding.get?_congr left right (same _ ?_)]
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq]
      rfl

theorem openedBy_resolve {store : EventGraph.Store setup.programOrderGraph.layout}
    {event : setup.programOrderGraph.EventId} {owner : Player} {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.programOrderGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.programOrderGraph.layout payload)}
    {outputEq : setup.programOrderGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.programOrderGraph.layout) outputEq)
      (setup.programOrderGraph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView setup.programOrderGraph event =
      .resolve owner payload binding checks outputEq codeEq) {value : L.Val payload}
    (stored : binding.get? store = some (.success value)) :
    openedBy store event = some ⟨payload, value⟩ := by
  unfold openedBy
  simp only [node, stored]
  rfl

/-- A player sees the commitment that it opens. -/
theorem visible_of_opens {event : setup.programOrderGraph.EventId} {who : Player}
    (owned : setup.programOrderGraph.actor? event = some who)
    {field : setup.programOrderGraph.Field}
    (opens : (setup.programOrderGraph.nodes event).resolutionField? = some field) :
    setup.programOrderGraph.fieldVisibleTo who field := by
  cases node : nodeView setup.programOrderGraph event with
  | sample payload law outputEq codeEq | bind owner payload outputEq codeEq =>
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq] at opens
      cases opens
  | resolve owner payload binding checks outputEq codeEq =>
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq] at opens
      obtain rfl := Option.some.inj opens
      obtain rfl : owner = who :=
        Option.some.inj ((nodeView_resolve_actor outputEq codeEq).symm.trans owned)
      unfold EventGraph.fieldVisibleTo
      rw [binding.layout_eq]
      rfl

/-- The completed events tell the position. -/
theorem remaining_eq_of_order {p q : ProtocolState setup.program}
    (same : (pointObservation setup p).completionOrder =
      (pointObservation setup q).completionOrder) :
    ProtocolState.remaining setup.program p = ProtocolState.remaining setup.program q := by
  have count : setup.programOrderGraph.order.eventCount = instructionCount setup.program :=
    eventCount_eq_instructionCount setup.program
  have member (event : setup.programOrderGraph.EventId) :
      event.val + ProtocolState.remaining setup.program p < instructionCount setup.program ↔
        event.val + ProtocolState.remaining setup.program q < instructionCount setup.program := by
    have inside := congrArg (event ∈ ·) same
    simpa [pointObservation] using inside
  have boundP := ProtocolState.remaining_le setup.program p
  have boundQ := ProtocolState.remaining_le setup.program q
  rcases lt_trichotomy (ProtocolState.remaining setup.program p)
    (ProtocolState.remaining setup.program q) with less | same | more
  · have := member ⟨instructionCount setup.program - ProtocolState.remaining setup.program q,
      by omega⟩
    dsimp only at this
    omega
  · exact same
  · have := member ⟨instructionCount setup.program - ProtocolState.remaining setup.program p,
      by omega⟩
    dsimp only at this
    omega

/-- Whatever is opened has an owner. -/
theorem actor_of_opens {event : setup.programOrderGraph.EventId}
    {field : setup.programOrderGraph.Field}
    (opens : (setup.programOrderGraph.nodes event).resolutionField? = some field) :
    ∃ who, setup.programOrderGraph.actor? event = some who := by
  cases node : nodeView setup.programOrderGraph event with
  | sample payload law outputEq codeEq | bind owner payload outputEq codeEq =>
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq] at opens
      cases opens
  | resolve owner payload binding checks outputEq codeEq =>
      exact ⟨owner, nodeView_resolve_actor outputEq codeEq⟩

open Classical in
/-- What is opened next is the same at two points, if whoever opens it finds the same there. -/
theorem toOpen_congr {p q : ProtocolState setup.program}
    (same : ProtocolState.shown setup.program p = ProtocolState.shown setup.program q)
    (finds : ∀ {event who}, event.val + ProtocolState.remaining setup.program p =
      instructionCount setup.program → setup.programOrderGraph.actor? event = some who →
        who ∉ ProtocolState.disqualified setup.program p →
          openedBy (pointStore setup p) event = openedBy (pointStore setup q) event) :
    toOpen setup p = toOpen setup q := by
  classical
  unfold toOpen
  rw [← ProtocolState.remaining_shown same, show ProtocolState.disqualified setup.program q =
    ProtocolState.disqualified setup.program p by
      rw [← ProtocolState.disqualified_shown, ← same, ProtocolState.disqualified_shown]]
  cases found : (List.finRange setup.programOrderGraph.order.eventCount).find? (fun event =>
      event.val + ProtocolState.remaining setup.program p = instructionCount setup.program ∧
        ∀ who, setup.programOrderGraph.actor? event = some who →
          who ∉ ProtocolState.disqualified setup.program p) with
  | none => rfl
  | some event =>
      obtain ⟨place, active⟩ := of_decide_eq_true (List.find?_some
        (p := fun event : setup.programOrderGraph.EventId => decide (event.val +
          ProtocolState.remaining setup.program p = instructionCount setup.program ∧
            ∀ who, setup.programOrderGraph.actor? event = some who →
              who ∉ ProtocolState.disqualified setup.program p)) found)
      rw [Option.bind_some, Option.bind_some]
      cases owned : setup.programOrderGraph.actor? event with
      | some who => exact finds place owned (active who owned)
      | none =>
          refine openedBy_congr fun field opens => ?_
          obtain ⟨_, acts⟩ := actor_of_opens opens
          cases owned.symm.trans acts

/-- What an event opens is published as the value of the event. -/
theorem opened_public {event : setup.programOrderGraph.EventId}
    {field : setup.programOrderGraph.Field}
    (opens : (setup.programOrderGraph.nodes event).resolutionField? = some field) :
    setup.programOrderGraph.fieldPublic (.inr event) := by
  have revealed : revealedCell setup.program event = some (fieldCell setup field) := by
    rw [← nodes_revealedCell setup event, opens]
    rfl
  obtain ⟨owner, payload, cell, output⟩ := revealedCell_eq_some setup.program revealed
  unfold EventGraph.fieldPublic
  rw [layout_fieldCell, show fieldCell setup (.inr event) =
    ((eventCell setup.program event).1, .publication payload) from Prod.ext rfl output]
  trivial

open Classical in
/-- What a player who follows the rules opens can be read off the publication. -/
theorem pointStore_opened {p q : ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    {event : setup.programOrderGraph.EventId} {who : Player}
    (place : event.val + ProtocolState.remaining setup.program p = instructionCount setup.program)
    (owned : setup.programOrderGraph.actor? event = some who)
    (regular : ProtocolState.RegularFor who setup.program q)
    {field : setup.programOrderGraph.Field}
    (opens : (setup.programOrderGraph.nodes event).resolutionField? = some field)
    {p' q' : ProtocolState setup.program} {joint' : Player → Option (OwnAction Player L)}
    (reached' : q' ∈ (ProtocolState.step setup.program p' joint').support)
    (place' : event.val + ProtocolState.remaining setup.program p' = instructionCount setup.program)
    (regular' : ProtocolState.RegularFor who setup.program q')
    (same : pointStore setup q (.inr event) = pointStore setup q' (.inr event)) :
    pointStore setup q field = pointStore setup q' field := by
  have revealed : revealedCell setup.program event = some (fieldCell setup field) := by
    rw [← nodes_revealedCell setup event, opens]
    rfl
  obtain ⟨owner, payload, cell, output⟩ := revealedCell_eq_some setup.program revealed
  obtain rfl : owner = who := by
    have visible := visible_of_opens owned opens
    unfold EventGraph.fieldVisibleTo at visible
    rw [layout_fieldCell, cell] at visible
    exact visible
  rw [cell] at revealed
  have value := ProtocolState.cell?_eq_of_revealedInto regular
    (ProtocolState.revealedInto_of_step setup.program reached place revealed)
  have value' := ProtocolState.cell?_eq_of_revealedInto regular'
    (ProtocolState.revealedInto_of_step setup.program reached' place' revealed)
  have published := cell?_eq_of_pointStore_eq same
  rw [show fieldCell setup (.inr event) =
    ((eventCell setup.program event).1, .publication payload) from Prod.ext rfl output] at published
  refine pointStore_eq_of_cell?_eq ?_
  rw [cell]
  exact value.trans (published.trans value'.symm)

/-- What everyone sees of a program point is what the contract shows the public there. -/
theorem pointObservation_eq_iff {p q : ProtocolState setup.program} :
    pointObservation setup p = pointObservation setup q ↔
      ProtocolState.shown setup.program p = ProtocolState.shown setup.program q := by
  classical
  constructor
  · intro same
    have stored {field : setup.programOrderGraph.Field}
        (isPublic : setup.programOrderGraph.fieldPublic field) :
        pointStore setup p field = pointStore setup q field := by
      have here := congrFun (congrArg EventPublicObservation.store same) field
      exact (ite_eq_left isPublic).symm.trans (here.trans (ite_eq_left isPublic))
    refine ProtocolState.shown_eq_of_cells setup.namesNodup
      (remaining_eq_of_order (congrArg EventPublicObservation.completionOrder same))
      (congrArg EventPublicObservation.disqualifications same)
        (fun {name kind} source isPublic => ?_)
      fun event isPublic => cell?_eq_of_pointStore_eq (stored (field := .inr event) ?_)
    · have cell : fieldCell setup (.inl (inputId source)) = (name, kind) := inputId_get source
      have here := cell?_eq_of_pointStore_eq (stored (field := .inl (inputId source)) (by
        unfold EventGraph.fieldPublic
        rw [layout_fieldCell, cell]
        exact isPublic))
      rwa [cell] at here
    · unfold EventGraph.fieldPublic
      rw [layout_fieldCell]
      exact isPublic
  · intro same
    refine EventPublicObservation.ext ?_ ?_ (ProtocolState.disqualifications_shown same)
    · simp only [pointObservation, ProtocolState.remaining_shown same]
    · funext field
      simp only [pointObservation, EventGraph.publicStore]
      split
      · rename_i isPublic
        unfold EventGraph.fieldPublic at isPublic
        rw [layout_fieldCell] at isPublic
        exact pointStore_eq_of_cell?_eq (ProtocolState.cell?_eq_of_shown isPublic same)
      · rfl

theorem shown_eq_iff {first second : setup.ProtocolState} :
    shown setup first = shown setup second ↔ setup.shown first = setup.shown second ∧
      first.bind (toOpen setup) = second.bind (toOpen setup) := by
  cases first <;> cases second
  · exact iff_of_true rfl ⟨rfl, rfl⟩
  · exact iff_of_false nofun fun same => nomatch same.1
  · exact iff_of_false nofun fun same => nomatch same.1
  · refine Option.some_inj.trans (Shown.ext_iff.trans (and_congr ?_ Iff.rfl))
    exact pointObservation_eq_iff.trans Option.some_inj.symm

/-- If two steps show the same, and the player who moved follows the rules, then they come from
states that show the same. -/
theorem shown_step {before before' after after' : setup.ProtocolState}
    {joint joint' : Player → Option (OwnAction Player L)}
    (running : ¬ before.elim False (ProtocolState.terminal setup.program))
    (running' : ¬ before'.elim False (ProtocolState.terminal setup.program))
    (reached : after ∈ (setup.protocolStep before joint).support)
    (reached' : after' ∈ (setup.protocolStep before' joint').support)
    (abstract : ∀ {p q q' event who}, before = some p → after = some q → after' = some q' →
      event.val + ProtocolState.remaining setup.program p = instructionCount setup.program →
        setup.programOrderGraph.actor? event = some who →
          ProtocolState.RegularFor who setup.program q ∧
            ProtocolState.RegularFor who setup.program q')
    (same : setup.shown after = setup.shown after') : shown setup before = shown setup before' := by
  have shows := Setup.shown_back running running' reached reached' same
  refine shown_eq_iff.mpr ⟨shows, ?_⟩
  cases before with
  | none =>
      cases before' with
      | none => rfl
      | some => cases shows
  | some p =>
  cases before' with
  | none => cases shows
  | some p' =>
  obtain ⟨q, inner, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  obtain ⟨q', inner', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
  classical
  have after := pointObservation_eq_iff.mpr (Option.some.inj same)
  have positions := ProtocolState.remaining_shown (Option.some.inj shows)
  change toOpen setup p = toOpen setup p'
  have before := ProtocolState.remaining_step setup.program p q joint running inner
  have count : setup.programOrderGraph.order.eventCount = instructionCount setup.program :=
    eventCount_eq_instructionCount setup.program
  have bound := ProtocolState.remaining_le setup.program p
  refine toOpen_congr (Option.some.inj shows) fun {event who} place owned _ =>
    openedBy_congr fun field opens => ?_
  have stored := pointStore_isSome_congr positions field
  by_cases here : (pointStore setup p field).isSome
  · obtain ⟨follows, follows'⟩ := abstract rfl rfl rfl place owned
    have published := congrFun (congrArg EventPublicObservation.store after) (.inr event)
    simp only [pointObservation, EventGraph.publicStore, opened_public opens, ite_true] at published
    rw [← pointStore_step inner here, ← pointStore_step inner' (stored ▸ here)]
    exact pointStore_opened inner place owned follows opens inner' (positions ▸ place) follows'
      published
  · rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at here
    rw [here] at stored ⊢
    exact (Option.not_isSome_iff_eq_none.mp (by rw [← stored]; simp)).symm

/-- What is executed or open is executed later. -/
theorem mem_order_of_lt {p q : ProtocolState setup.program}
    (later : ProtocolState.remaining setup.program q < ProtocolState.remaining setup.program p)
    {view : PublicView setup.programOrderGraph}
    (order : view.observation.completionOrder = (pointObservation setup p).completionOrder)
    {event : setup.programOrderGraph.EventId}
    (old : event ∈ view.observation.completionOrder ∨ view.EventReady event) :
    event ∈ (pointObservation setup q).completionOrder := by
  have count : setup.programOrderGraph.order.eventCount = instructionCount setup.program :=
    eventCount_eq_instructionCount setup.program
  have member (point : ProtocolState setup.program) (event : setup.programOrderGraph.EventId) :
      event ∈ (pointObservation setup point).completionOrder ↔
        event.val + ProtocolState.remaining setup.program point <
          instructionCount setup.program := by
    simp [pointObservation]
  rw [member]
  rcases old with done | ⟨_, earlier⟩
  · rw [order, member] at done
    omega
  · by_contra late
    have bound := event.isLt
    have most := ProtocolState.remaining_le setup.program p
    let next : setup.programOrderGraph.EventId := ⟨event.val - 1, by omega⟩
    have inside := earlier next ((EventOrder.sequential.mem_predecessors _ _).mpr (by
      change event.val - 1 < event.val
      omega))
    rw [order, member] at inside
    change event.val - 1 + _ < _ at inside
    omega

/-- The open event is the next instruction. -/
theorem position_of_ready {config : setup.programOrderGraph.Config}
    {event : setup.programOrderGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    event.val + ProtocolState.remaining setup.program point = instructionCount setup.program :=
  (Nat.add_comm _ _).trans (decodeSourcePrefix?_remaining _ _ _ _ _ _ _ _ _ _
    (decodedPoint_decode ready decoded))

open Classical in
/-- The value that is opened next can be read from the contract. -/
theorem toOpen_of_ready {config : setup.programOrderGraph.Config}
    {event : setup.programOrderGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    (active : ∀ who, setup.programOrderGraph.actor? event = some who →
      who ∉ ProtocolState.disqualified setup.program point) :
    toOpen setup point = openedBy config.store event :=
  (toOpen_eq (position_of_ready ready decoded) active).trans
    (openedBy_congr fun field _ => (decodedPoint_store decoded field).symm)

/-- **What the contract shows the public** is what the program point shows. -/
theorem publicObserve_eq_of_decoded {inputs : setup.programOrderGraph.Inputs}
    {config : setup.programOrderGraph.Config} (reachable : config.Reachable inputs)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    setup.programOrderGraph.publicObserve config = pointObservation setup point := by
  classical
  refine EventPublicObservation.ext ?_ ?_ (decodedPoint_disqualifications decoded).symm
  · refine (EventGraph.rankSort_history_of_reachable (fun prior event earlier =>
      (EventOrder.sequential.mem_predecessors prior event).mpr earlier) reachable).symm.trans ?_
    refine List.filter_congr fun event _ => decide_eq_decide.mpr ?_
    rw [config.history_exact, ← config.output_available event]
    change (config.store (.inr event)).isSome ↔ _
    rw [decodedPoint_store decoded, pointStore_isSome_iff]
    exact ⟨fun all => all event rfl, fun executed other same => by cases same; exact executed⟩
  · funext field
    simp only [EventGraph.publicObserve, pointObservation, EventGraph.publicStore,
      decodedPoint_store decoded]

/-- **The player who opens next knows what is shown.** -/
theorem shown_eq_of_observe {who : Player} {p q : ProtocolState setup.program}
    {event : setup.programOrderGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program p = instructionCount setup.program)
    (owned : setup.programOrderGraph.actor? event = some who)
    (same : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program q) :
    shown setup (some p) = shown setup (some q) := by
  classical
  have shows := (ProtocolState.parts_of_observe same).1
  refine shown_eq_iff.mpr ⟨congrArg some shows, ?_⟩
  refine toOpen_congr shows fun {event' other} place' owned' _ =>
    openedBy_congr fun field opens => pointStore_eq_of_cell?_eq
      (visibleCellsAgree_of_observe same _ ?_)
  obtain rfl : event' = event := Fin.ext (by omega)
  rw [← layout_fieldCell]
  exact visible_of_opens owned opens

/-- Whoever acts knows what the program shows. -/
theorem shown_of_active {omits : Bool} {who : Player} {state other : setup.ProtocolState}
    (acts : (setup.offeredProtocol omits).active state who)
    (same : setup.protocolObserve who other = setup.protocolObserve who state) :
    shown setup other = shown setup state := by
  cases state with
  | none => exact acts.elim
  | some p =>
      cases other with
      | none => cases same
      | some q =>
          obtain ⟨event, place, owns⟩ := ProtocolState.exists_event_of_actor acts
          exact (shown_eq_of_observe place ((eventOwner?_eq_actor _ _).symm.trans owns)
            (Option.some.inj same).symm).symm

namespace ProgramOutline

variable {omits : Bool} (O : ProgramOutline setup omits)
  {x y y' : (setup.offeredProtocol omits).History}

/-- The owner of an instruction that matters has not failed. -/
theorem active_of_rests {point : ProtocolState setup.program} (here : x.state = some point)
    (rests : ¬ O.outline.skips x) {event : setup.programOrderGraph.EventId} {who : Player}
    (place : event.val + ProtocolState.remaining setup.program point =
      instructionCount setup.program) (owned : setup.programOrderGraph.actor? event = some who) :
    who ∉ ProtocolState.disqualified setup.program point := fun gone => rests (O.skips_iff.mpr (by
  rw [here]
  exact ProtocolState.skips_iff.mpr
    ⟨event, who, place, (eventOwner?_eq_actor _ _).trans owned, gone⟩))

/-- **What matters of a history tells what it shows.** -/
theorem shown_eq (same : O.outline.spot x = O.outline.spot y) :
    shown setup x.state = shown setup y.state := by
  classical
  have shows := O.shown_congr same
  refine shown_eq_iff.mpr ⟨shows, ?_⟩
  cases here : x.state with
  | none =>
      rw [here] at shows
      cases there : y.state with
      | none => rfl
      | some => rw [there] at shows; cases shows
  | some p =>
      cases there : y.state with
      | none => rw [here, there] at shows; cases shows
      | some q =>
          rw [here, there] at shows
          refine toOpen_congr (Option.some.inj shows) fun {event who} place owned active => ?_
          have observes := O.observe_congr same (who := who)
            (by rwa [here, Setup.mem_out])
          rw [here, there] at observes
          refine openedBy_congr fun field opens => pointStore_eq_of_cell?_eq
            (visibleCellsAgree_of_observe (Option.some.inj observes) _ ?_)
          rw [← layout_fieldCell]
          exact visible_of_opens owned opens

include O in
/-- If two histories show the same, and the player who moved last has not failed, then they come
from histories that show the same. -/
private theorem shown_prior (moved : y ≠ (setup.offeredProtocol omits).initHistory)
    (moved' : y' ≠ (setup.offeredProtocol omits).initHistory)
    (same : setup.shown y.state = setup.shown y'.state)
    (inside : ∀ {point event who}, y.prior.state = some point →
      event.val + ProtocolState.remaining setup.program point = instructionCount setup.program →
        setup.programOrderGraph.actor? event = some who →
          who ∉ Setup.out (setup.shown y.state)) :
    shown setup y.prior.state = shown setup y'.prior.state := by
  obtain ⟨_, legal, state, reached, here⟩ := History.exists_extend moved rfl
  obtain ⟨_, legal', state', reached', there⟩ := History.exists_extend moved' rfl
  obtain rfl : y.state = state := congrArg History.state here
  obtain rfl : y'.state = state' := congrArg History.state there
  refine shown_step legal.1 legal'.1 reached reached' (fun prior after after' place owned => ?_)
    same
  have stays := inside prior place owned
  exact ⟨O.sound after _ (by rwa [after, Setup.mem_out] at stays),
    O.sound after' _ (by rwa [same, after', Setup.mem_out] at stays)⟩

/-- If a history shows the same as one after some steps that do not matter, then it is one too. -/
private theorem exists_passage (passes : Relation.ReflTransGen O.outline.Skipped x y)
    (moved : x ≠ (setup.offeredProtocol omits).initHistory)
    (same : setup.shown y'.state = setup.shown y.state) :
    ∃ x', x' ≠ (setup.offeredProtocol omits).initHistory ∧
      setup.shown x'.state = setup.shown x.state ∧
        Relation.ReflTransGen O.outline.Skipped x' y' := by
  cases O with
  | omissions => exact RecordForm.Omissions.exists_passage _ passes moved same
  | whole =>
      obtain rfl : y = x := (Relation.ReflTransGen.cases_head passes).elim Eq.symm
        fun ⟨_, step, _⟩ => step.1.elim
      refine ⟨y', ?_, same, .refl⟩
      rintro rfl
      refine moved (setup.offered_state_injective ?_)
      exact Option.map_eq_none_iff.mp same.symm

/-- **What a history shows determines what its predecessor showed**, if nobody left. -/
theorem Moves.back {O : ProgramOutline setup omits} (moves : O.Moves x y)
    (rests : ¬ O.outline.skips x) (same : shown setup y'.state = shown setup y.state) :
    ∃ x', ¬ O.outline.skips x' ∧ shown setup x'.state = shown setup x.state ∧ O.Moves x' y' := by
  obtain ⟨⟨first, moved, rfl, settles⟩, stays⟩ := moves
  have shows := (shown_eq_iff.mp same).1
  obtain ⟨first', moved', shows', passes⟩ :=
    O.exists_passage (settles ▸ Outline.passes_settle (O := O.outline) first) moved shows
  have before := O.shown_prior moved moved' shows'.symm fun here place owned gone => by
    rw [← O.out_settle, settles] at gone
    have gone := stays gone
    rw [here, Setup.mem_out] at gone
    exact O.active_of_rests here rests place owned gone
  have settled : ¬ O.outline.skips y' := by
    rw [O.skips_iff, shows, ← O.skips_iff, ← settles]
    exact Outline.rests_settle (setup.offered_bounded omits).wellFoundedHistories first
  have before' := (shown_eq_iff.mp before).1
  refine ⟨first'.prior, ?_, before.symm,
    ⟨first', moved', rfl, Outline.settle_eq passes settled⟩, ?_⟩
  · rw [O.skips_iff, ← before', ← O.skips_iff]
    exact rests
  · rw [shows, ← before']
    exact stays

/-- **What a history shows after a player left determines what was shown before.** -/
theorem left_back (may : omits = true) {who : Player}
    (acts : (setup.offeredProtocol omits).active x.state who)
    (same : setup.shown y.state = setup.shown (O.left x).state) :
    ∃ z, shown setup z.state = shown setup x.state ∧
      O.outline.spot (O.left z) = O.outline.spot y ∧
        ∀ {w}, O.Moves x w → ∃ w', O.Moves z w' := by
  obtain ⟨z, _, observes, spot⟩ := O.exists_left may acts same
  exact ⟨z, shown_of_active acts observes, spot, O.exists_moves may acts observes⟩

/-- A step that matters leaves fewer instructions. -/
theorem remaining_of_onward (onward : O.outline.Onward x y) :
    setup.protocolRemaining y.state < setup.protocolRemaining x.state := by
  have step {y : (setup.offeredProtocol omits).History}
      (moved : y ≠ (setup.offeredProtocol omits).initHistory) :
      setup.protocolRemaining y.state < setup.protocolRemaining y.prior.state := by
    obtain ⟨joint, legal, state, reached, here⟩ := History.exists_extend moved rfl
    rw [here]
    exact Nat.lt_of_succ_le (setup.protocol_remaining_step _ state joint legal.1 reached).le
  obtain ⟨first, moved, rfl, settles⟩ := onward
  refine lt_of_le_of_lt ?_ (step moved)
  have passes := Outline.passes_settle (O := O.outline) first
  rw [settles] at passes
  clear settles
  induction passes with
  | refl => exact le_rfl
  | tail _ skipped ih =>
      obtain ⟨moved, rfl⟩ := skipped.prior
      exact (step moved).le.trans ih

end ProgramOutline

end Vegas
