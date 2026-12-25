module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.DecodedCells
public import Vegas.Game.SourceFieldCells
public import Vegas.Game.VisibleCells
public import Vegas.EventGraph.SequentialNormalization
public import Vegas.Game.OnePacket.Replay.Exists
public import Vegas.Game.RevealService
public import Vegas.Source.ProtocolTermination

@[expose] public section

/-! # What the program shows

A program point shows what the contract shows the public there (`Vegas.pointObservation`,
`Vegas.publicObserve_eq_of_decoded`) and, if the next instruction opens a commitment, the
value in it (`Vegas.toOpen`). The value is hidden from the other players, and its owner is the
one who opens it.

Two facts are used later. What the public observes at a history of the intended game
determines what its predecessor showed (`Vegas.shown_prior`): an opened value can be read off
the publication. And the player who opens next knows what is shown
(`Vegas.shown_eq_of_observe`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol EventGraphRuntime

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
    (field : setup.informationGraph.Field) :
    (pointStore setup point field).isSome ↔ ∀ event : setup.informationGraph.EventId,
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
    (field : setup.informationGraph.Field) :
    (pointStore setup p field).isSome = (pointStore setup q field).isSome := by
  rw [Bool.eq_iff_iff, pointStore_isSome_iff, pointStore_isSome_iff, same]

/-- A step keeps the stored values. -/
theorem pointStore_step {p q : ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    {field : setup.informationGraph.Field} (stored : (pointStore setup p field).isSome) :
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
    setup.informationGraph.PublicObservation where
  completionOrder := (List.finRange setup.informationGraph.order.eventCount).filter fun event =>
    event.val + ProtocolState.remaining setup.program point < instructionCount setup.program
  store := setup.informationGraph.publicStore (pointStore setup point)
  defaults := ProtocolState.defaults setup.program point

variable {setup} in
/-- The value that an event opens. -/
def openedBy (store : EventGraph.Store setup.informationGraph.layout)
    (event : setup.informationGraph.EventId) : Option (Raw L) :=
  match nodeView setup.informationGraph event with
  | .resolve _ payload binding _ _ _ => (binding.get? store).bind fun result =>
      match result with
      | .success value => some ⟨payload, value⟩
      | .failure => none
  | .bind .. | .sample .. => none

open Classical in
/-- The value that the next instruction opens, if it opens one. -/
def toOpen (point : ProtocolState setup.program) : Option (Raw L) :=
  ((List.finRange setup.informationGraph.order.eventCount).find? fun event =>
    event.val + ProtocolState.remaining setup.program point =
      instructionCount setup.program).bind (openedBy (pointStore setup point))

/-- What the public observes, and the value that is opened next. -/
@[ext] structure Shown where
  observation : setup.informationGraph.PublicObservation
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
theorem toOpen_eq {point : ProtocolState setup.program} {event : setup.informationGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program point =
      instructionCount setup.program) :
    toOpen setup point = openedBy (pointStore setup point) event := by
  have found : (List.finRange setup.informationGraph.order.eventCount).find? (fun event =>
      event.val + ProtocolState.remaining setup.program point =
        instructionCount setup.program) = some event := by
    cases first : (List.finRange setup.informationGraph.order.eventCount).find? (fun event =>
        event.val + ProtocolState.remaining setup.program point =
          instructionCount setup.program) with
    | none =>
        exact (List.find?_eq_none.mp first event (List.mem_finRange event)
          (decide_eq_true place)).elim
    | some other =>
        have place' := of_decide_eq_true (List.find?_some
          (p := fun event : setup.informationGraph.EventId =>
            decide (event.val + ProtocolState.remaining setup.program point =
              instructionCount setup.program)) first)
        exact congrArg some (Fin.ext (by omega))
  rw [toOpen, found, Option.bind_some]

theorem openedBy_congr {left right : EventGraph.Store setup.informationGraph.layout}
    {event : setup.informationGraph.EventId}
    (same : ∀ field, (setup.informationGraph.nodes event).resolutionField? = some field →
      left field = right field) : openedBy left event = openedBy right event := by
  unfold openedBy
  cases node : nodeView setup.informationGraph event with
  | bind | sample => rfl
  | resolve owner payload binding checks outputEq codeEq =>
      simp only
      rw [binding.get?_congr left right (same _ ?_)]
      rw [← EventGraph.EventCode.resolutionField?_cast outputEq, codeEq]
      rfl

theorem openedBy_resolve {store : EventGraph.Store setup.informationGraph.layout}
    {event : setup.informationGraph.EventId} {owner : Player} {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks}
    (node : nodeView setup.informationGraph event =
      .resolve owner payload binding checks outputEq codeEq) {value : L.Val payload}
    (stored : binding.get? store = some (.success value)) :
    openedBy store event = some ⟨payload, value⟩ := by
  unfold openedBy
  simp only [node, stored]
  rfl

/-- A player sees the commitment that it opens. -/
theorem visible_of_opens {event : setup.informationGraph.EventId} {who : Player}
    (owned : setup.informationGraph.actor? event = some who)
    {field : setup.informationGraph.Field}
    (opens : (setup.informationGraph.nodes event).resolutionField? = some field) :
    setup.informationGraph.fieldVisibleTo who field := by
  cases node : nodeView setup.informationGraph event with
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
  have count : setup.informationGraph.order.eventCount = instructionCount setup.program :=
    eventCount_eq_instructionCount setup.program
  have member (event : setup.informationGraph.EventId) :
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

/-- What an event opens is published as the value of the event. -/
theorem opened_public {event : setup.informationGraph.EventId}
    {field : setup.informationGraph.Field}
    (opens : (setup.informationGraph.nodes event).resolutionField? = some field) :
    setup.informationGraph.fieldPublic (.inr event) := by
  have revealed : revealedCell setup.program event = some (fieldCell setup field) := by
    rw [← nodes_revealedCell setup event, opens]
    rfl
  obtain ⟨owner, payload, cell, output⟩ := revealedCell_eq_some setup.program revealed
  unfold EventGraph.fieldPublic
  rw [layout_fieldCell, show fieldCell setup (.inr event) =
    ((eventCell setup.program event).1, .publication payload) from Prod.ext rfl output]
  trivial

open Classical in
/-- After an opening, the published values agree exactly if the opened ones do. -/
theorem opened_agree {p p' q q' : ProtocolState setup.program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    (reached' : q' ∈ (ProtocolState.step setup.program p' joint').support)
    (intended : ProtocolState.Intended setup.program q)
    (intended' : ProtocolState.Intended setup.program q')
    {event : setup.informationGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program p = instructionCount setup.program)
    (place' : event.val + ProtocolState.remaining setup.program p' = instructionCount setup.program)
    {field : setup.informationGraph.Field}
    (opens : (setup.informationGraph.nodes event).resolutionField? = some field) :
    pointStore setup q (.inr event) = pointStore setup q' (.inr event) ↔
      pointStore setup q field = pointStore setup q' field := by
  classical
  have revealed : revealedCell setup.program event = some (fieldCell setup field) := by
    rw [← nodes_revealedCell setup event, opens]
    rfl
  obtain ⟨owner, payload, cell, output⟩ := revealedCell_eq_some setup.program revealed
  rw [cell] at revealed
  have publishes : fieldCell setup (.inr event) =
      ((eventCell setup.program event).1, .publication payload) := Prod.ext rfl output
  have value := ProtocolState.cell?_eq_of_revealedInto intended
    (ProtocolState.revealedInto_of_step setup.program reached place revealed)
  have value' := ProtocolState.cell?_eq_of_revealedInto intended'
    (ProtocolState.revealedInto_of_step setup.program reached' place' revealed)
  constructor
  · intro same
    have published := cell?_eq_of_pointStore_eq same
    rw [publishes] at published
    refine pointStore_eq_of_cell?_eq ?_
    rw [cell]
    exact value.trans (published.trans value'.symm)
  · intro same
    have opened := cell?_eq_of_pointStore_eq same
    rw [cell] at opened
    refine pointStore_eq_of_cell?_eq ?_
    rw [publishes]
    exact value.symm.trans (opened.trans value')

/-- A step executes the next instruction. -/
theorem mem_order_step {p q : ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (running : ¬ ProtocolState.terminal setup.program p)
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    {view : PublicView setup.informationGraph}
    (order : view.observation.completionOrder = (pointObservation setup p).completionOrder)
    {event : setup.informationGraph.EventId}
    (old : event ∈ view.observation.completionOrder ∨ view.EventReady event) :
    event ∈ (pointObservation setup q).completionOrder := by
  have before := ProtocolState.remaining_step setup.program p q joint running reached
  have count : setup.informationGraph.order.eventCount = instructionCount setup.program :=
    eventCount_eq_instructionCount setup.program
  have member (point : ProtocolState setup.program) (event : setup.informationGraph.EventId) :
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
    let next : setup.informationGraph.EventId := ⟨event.val - 1, by omega⟩
    have inside := earlier next ((EventOrder.sequential.mem_predecessors _ _).mpr (by
      change event.val - 1 < event.val
      omega))
    rw [order, member] at inside
    change event.val - 1 + _ < _ at inside
    omega

/-- What the public observes after two steps into intended points determines what was shown
before. -/
theorem shown_step {p p' q q' : ProtocolState setup.program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (running : ¬ ProtocolState.terminal setup.program p)
    (running' : ¬ ProtocolState.terminal setup.program p')
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    (reached' : q' ∈ (ProtocolState.step setup.program p' joint').support)
    (intended : ProtocolState.Intended setup.program q)
    (intended' : ProtocolState.Intended setup.program q')
    (same : pointObservation setup q = pointObservation setup q') :
    shown setup (some p) = shown setup (some p') := by
  classical
  have before := ProtocolState.remaining_step setup.program p q joint running reached
  have before' := ProtocolState.remaining_step setup.program p' q' joint' running' reached'
  have positions : ProtocolState.remaining setup.program p =
      ProtocolState.remaining setup.program p' := by
    have := remaining_eq_of_order (congrArg EventPublicObservation.completionOrder same)
    omega
  have agree {field : setup.informationGraph.Field}
      (later : pointStore setup q field = pointStore setup q' field) :
      pointStore setup p field = pointStore setup p' field := by
    have stored := pointStore_isSome_congr positions field
    by_cases here : (pointStore setup p field).isSome
    · rw [← pointStore_step reached here, ← pointStore_step reached' (stored ▸ here), later]
    · rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at here
      rw [here] at stored ⊢
      exact (Option.not_isSome_iff_eq_none.mp (by rw [← stored]; simp)).symm
  have shows {field : setup.informationGraph.Field}
      (isPublic : setup.informationGraph.fieldPublic field) :
      pointStore setup q field = pointStore setup q' field := by
    have here := congrFun (congrArg EventPublicObservation.store same) field
    exact (ite_eq_left isPublic).symm.trans (here.trans (ite_eq_left isPublic))
  refine congrArg some (Shown.ext (EventPublicObservation.ext ?_ ?_ ?_) ?_)
  · simp only [pointObservation, positions]
  · funext field
    simp only [pointObservation, EventGraph.publicStore]
    split
    · exact agree (shows ‹_›)
    · rfl
  · obtain ⟨_, step⟩ := ProtocolState.defaults_step setup.program running reached
    obtain ⟨_, step'⟩ := ProtocolState.defaults_step setup.program running' reached'
    have defaults := congrArg (fun view => view.defaults.back) same
    simp only [pointObservation, step, step', DefaultHistory.back_record] at defaults
    exact defaults
  · have count : setup.informationGraph.order.eventCount = instructionCount setup.program :=
      eventCount_eq_instructionCount setup.program
    have bound := ProtocolState.remaining_le setup.program p
    let event : setup.informationGraph.EventId :=
      ⟨instructionCount setup.program - ProtocolState.remaining setup.program p, by omega⟩
    have place : event.val + ProtocolState.remaining setup.program p =
        instructionCount setup.program := Nat.sub_add_cancel bound
    change toOpen setup p = toOpen setup p'
    rw [toOpen_eq place, toOpen_eq (positions ▸ place)]
    exact openedBy_congr fun field opens => agree ((opened_agree reached reached' intended
      intended' place (positions ▸ place) opens).mp (shows (opened_public opens)))

/-- A history of the intended game is empty exactly before the initial draw. -/
theorem eq_initHistory_of_state {y : setup.intendedProtocol.History} (before : y.state = none) :
    y = setup.intendedProtocol.initHistory :=
  setup.intended_state_injective before

/-- **What the public observes at a history determines what its predecessor showed.** -/
theorem shown_prior (wellFormed : setup.WellFormed)
    {y y' : setup.intendedProtocol.History} (moved : y ≠ setup.intendedProtocol.initHistory)
    (same : shown setup y.state = shown setup y'.state) :
    y' ≠ setup.intendedProtocol.initHistory ∧
      shown setup y.prior.state = shown setup y'.prior.state := by
  have moved' : y' ≠ setup.intendedProtocol.initHistory := by
    rintro rfl
    exact moved (eq_initHistory_of_state (shown_eq_none same))
  refine ⟨moved', ?_⟩
  obtain ⟨state, trace⟩ := y
  obtain ⟨state', trace'⟩ := y'
  cases trace with
  | start => exact (moved rfl).elim
  | @extend before _ prior joint legal reached =>
  cases trace' with
  | start => exact (moved' rfl).elim
  | @extend before' _ prior' joint' legal' reached' =>
  change shown setup state = shown setup state' at same
  change shown setup before = shown setup before'
  have consumed := setup.protocol_remaining_step before state joint legal.1 reached
  have consumed' := setup.protocol_remaining_step before' state' joint' legal'.1 reached'
  have positions : setup.protocolRemaining state = setup.protocolRemaining state' := by
    cases state with
    | none => rw [shown_eq_none same.symm]
    | some q =>
        cases state' with
        | none => cases shown_eq_none same
        | some q' => exact remaining_eq_of_order (congrArg
            (fun shown : Shown setup => shown.observation.completionOrder) (Option.some.inj same))
  cases before with
  | none =>
      cases before' with
      | none => rfl
      | some p' =>
          have bound := ProtocolState.remaining_le setup.program p'
          simp only [Setup.protocolRemaining] at consumed consumed' positions
          omega
  | some p =>
      cases before' with
      | none =>
          have bound := ProtocolState.remaining_le setup.program p
          simp only [Setup.protocolRemaining] at consumed consumed' positions
          omega
      | some p' =>
          obtain ⟨q, inner, rfl⟩ := PMF.support_map .. ▸ reached
          obtain ⟨q', inner', rfl⟩ := PMF.support_map .. ▸ reached'
          exact shown_step legal.1 legal'.1 inner inner'
            (setup.intended_of_history wellFormed (prior.extend joint legal reached) q rfl)
            (setup.intended_of_history wellFormed (prior'.extend joint' legal' reached') q' rfl)
            (congrArg Shown.observation (Option.some.inj same))

/-- **A step of the program executes the open event**: what was executed or open before is
executed after it. -/
theorem mem_order_next {y : setup.intendedProtocol.History}
    (moved : y ≠ setup.intendedProtocol.initHistory) {point : ProtocolState setup.program}
    (before : y.prior.state = some point) {after : Shown setup}
    (shows : shown setup y.state = some after) {view : PublicView setup.informationGraph}
    (order : view.observation.completionOrder = (pointObservation setup point).completionOrder)
    {event : setup.informationGraph.EventId}
    (old : event ∈ view.observation.completionOrder ∨ view.EventReady event) :
    event ∈ after.observation.completionOrder := by
  obtain ⟨state, trace⟩ := y
  cases trace with
  | start => exact (moved rfl).elim
  | @extend source _ prior joint legal reached =>
  change source = some point at before
  subst before
  obtain ⟨next, inner, rfl⟩ := PMF.support_map .. ▸ reached
  obtain rfl := Option.some.inj shows
  exact mem_order_step legal.1 inner order old

/-- The open event is the next instruction. -/
theorem position_of_ready {config : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    event.val + ProtocolState.remaining setup.program point = instructionCount setup.program :=
  (Nat.add_comm _ _).trans (decodeSourcePrefix?_remaining _ _ _ _ _ _ _ _ _ _
    (decodedPoint_decode ready decoded))

open Classical in
/-- The value that is opened next can be read from the contract. -/
theorem toOpen_of_ready {config : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    toOpen setup point = openedBy config.store event :=
  (toOpen_eq (position_of_ready ready decoded)).trans
    (openedBy_congr fun field _ => (decodedPoint_store decoded field).symm)

/-- **What the contract shows the public** is what the program point shows. -/
theorem publicObserve_eq_of_decoded {inputs : setup.informationGraph.Inputs}
    {config : setup.informationGraph.Config} (reachable : config.Reachable inputs)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    setup.informationGraph.publicObserve config = pointObservation setup point := by
  classical
  refine EventPublicObservation.ext ?_ ?_ (decodedPoint_defaults decoded).symm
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
    {event : setup.informationGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program p = instructionCount setup.program)
    (owned : setup.informationGraph.actor? event = some who)
    (same : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program q) :
    shown setup (some p) = shown setup (some q) := by
  classical
  have positions := ProtocolState.remaining_eq_of_observe who _ same
  have agree {field : setup.informationGraph.Field}
      (visible : setup.informationGraph.fieldVisibleTo who field) :
      pointStore setup p field = pointStore setup q field := by
    refine pointStore_eq_of_cell?_eq (visibleCellsAgree_of_observe same _ ?_)
    rw [← layout_fieldCell]
    exact visible
  refine congrArg some (Shown.ext (EventPublicObservation.ext ?_ ?_ ?_) ?_)
  · simp only [pointObservation, positions]
  · funext field
    simp only [pointObservation, EventGraph.publicStore]
    split
    · exact agree (EventGraph.fieldVisibleTo_of_fieldPublic who ‹_›)
    · rfl
  · exact (ProtocolState.defaults_observe who _ p).symm.trans ((congrArg _ same).trans
      (ProtocolState.defaults_observe who _ q))
  · change toOpen setup p = toOpen setup q
    rw [toOpen_eq place, toOpen_eq (positions ▸ place)]
    exact openedBy_congr fun field opens => agree (visible_of_opens owned opens)

end Vegas
