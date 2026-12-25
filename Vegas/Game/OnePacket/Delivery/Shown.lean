module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.DecodedCells
public import Vegas.Game.SourceFieldCells
public import Vegas.Game.VisibleCells
public import Vegas.Game.OnePacket.Replay.Exists
public import Vegas.Source.ProtocolTermination

@[expose] public section

/-! # What the program shows

What a program point shows is its position, its public store and, if the next
instruction opens a commitment, the value in it (`Vegas.shown`). The value is hidden
from the other players, and its owner is the one who opens it. Once the owner has sent
the opening, the value is public and the next hidden value is not yet at stake, so a
second form of what is shown leaves it out.

Two facts are used later. What a history of the intended game shows determines what
its predecessor showed (`Vegas.shown_prior`): an opened value can be read off the
publication. And the player who opens next knows what is shown
(`Vegas.shown_eq_of_observe`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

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

variable (setup : Setup (Player := Player) (L := L))

/-- The next instruction at the point opens the commitment in the field. -/
def OpensNext (point : ProtocolState setup.program) (field : setup.informationGraph.Field) :
    Prop :=
  ∃ event : setup.informationGraph.EventId,
    event.val + ProtocolState.remaining setup.program point = instructionCount setup.program ∧
      (setup.informationGraph.nodes event).resolutionField? = some field

/-- A position in the program and the values shown there. -/
structure Shown where
  /-- Instructions left. -/
  remaining : Nat
  /-- The values shown. -/
  store : EventGraph.Store setup.informationGraph.layout

open Classical in
/-- **What the program shows**: its position, the public values, and the value that is
opened next, unless the opening is still to come. -/
def shown (early : Prop) (state : setup.ProtocolState) : Option (Shown setup) :=
  state.map fun point =>
    { remaining := ProtocolState.remaining setup.program point
      store := fun field =>
        if setup.informationGraph.fieldPublic field ∨ ¬ early ∧ OpensNext setup point field then
          pointStore setup point field
        else none }

variable {setup}

open Classical in
theorem shown_some_eq_iff {early : Prop} {p q : ProtocolState setup.program} :
    shown setup early (some p) = shown setup early (some q) ↔
      ProtocolState.remaining setup.program p = ProtocolState.remaining setup.program q ∧
        ∀ field, setup.informationGraph.fieldPublic field ∨
          ¬ early ∧ OpensNext setup p field →
            pointStore setup p field = pointStore setup q field := by
  simp only [shown, Option.map_some, Option.some.injEq, Shown.mk.injEq]
  refine and_congr_right fun position => ?_
  have opens : ∀ field, OpensNext setup p field ↔ OpensNext setup q field := fun field => by
    simp only [OpensNext, position]
  constructor
  · intro same field condition
    have here := congrFun same field
    simp only [← opens, condition, ite_true] at here
    exact here
  · intro same
    funext field
    simp only [← opens]
    split
    · exact same field ‹_›
    · rfl

theorem shown_eq_none {early : Prop} {state : setup.ProtocolState}
    (same : shown setup early state = shown setup early none) : state = none :=
  Option.map_eq_none_iff.mp same

/-- Leaving out the value to be opened keeps agreement. -/
theorem shown_mono {early late : Prop} (later : early → late)
    {first second : setup.ProtocolState}
    (same : shown setup early first = shown setup early second) :
    shown setup late first = shown setup late second := by
  cases first with
  | none => rw [shown_eq_none same.symm]
  | some p =>
      cases second with
      | none => cases shown_eq_none same
      | some q =>
          obtain ⟨position, values⟩ := shown_some_eq_iff.mp same
          exact shown_some_eq_iff.mpr ⟨position, fun field condition =>
            values field (condition.imp id fun opening => ⟨mt later opening.1, opening.2⟩)⟩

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

/-- What two steps into intended points show determines what was shown before. -/
theorem shown_step {early : Prop} {p p' q q' : ProtocolState setup.program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (running : ¬ ProtocolState.terminal setup.program p)
    (running' : ¬ ProtocolState.terminal setup.program p')
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    (reached' : q' ∈ (ProtocolState.step setup.program p' joint').support)
    (intended : ProtocolState.Intended setup.program q)
    (intended' : ProtocolState.Intended setup.program q')
    (same : shown setup early (some q) = shown setup early (some q')) :
    shown setup False (some p) = shown setup False (some p') := by
  classical
  obtain ⟨position, values⟩ := shown_some_eq_iff.mp same
  have before := ProtocolState.remaining_step setup.program p q joint running reached
  have before' := ProtocolState.remaining_step setup.program p' q' joint' running' reached'
  have positions : ProtocolState.remaining setup.program p =
      ProtocolState.remaining setup.program p' := by omega
  refine shown_some_eq_iff.mpr ⟨positions, fun field condition => ?_⟩
  have stored := pointStore_isSome_congr positions field
  by_cases here : (pointStore setup p field).isSome
  · rw [← pointStore_step reached here, ← pointStore_step reached' (stored ▸ here)]
    rcases condition with isPublic | ⟨_, event, place, opens⟩
    · exact values field (Or.inl isPublic)
    · exact (opened_agree reached reached' intended intended' place (positions ▸ place) opens).mp
        (values (.inr event) (Or.inl (opened_public opens)))
  · rw [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at here
    rw [here] at stored ⊢
    exact (Option.not_isSome_iff_eq_none.mp (by rw [← stored]; simp)).symm

/-- A player's event that writes a public value opens a commitment. -/
theorem opens_of_public {event : setup.informationGraph.EventId}
    (owned : setup.informationGraph.actor? event ≠ none)
    (isPublic : setup.informationGraph.fieldPublic (.inr event)) :
    ∃ field, (setup.informationGraph.nodes event).resolutionField? = some field ∧
      field ∈ (setup.informationGraph.nodes event).readFields := by
  have general : ∀ {output : EventGraph.EventField Player L}
      (code : EventGraph.EventCode setup.informationGraph.layout output),
      code.actor ≠ none → output.IsPublic → ∃ field, code.resolutionField? = some field := by
    intro output code acts shows
    cases code with
    | sample => exact (acts rfl).elim
    | bind => exact shows.elim
    | resolve => exact ⟨_, rfl⟩
  obtain ⟨field, opens⟩ := general (setup.informationGraph.nodes event) owned isPublic
  exact ⟨field, opens, EventGraph.EventCode.resolutionField?_mem_readFields _ _ opens⟩

/-- **What is shown before a player acts determines what the public sees after it.** -/
theorem shown_next {p p' q q' : ProtocolState setup.program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (running : ¬ ProtocolState.terminal setup.program p)
    (running' : ¬ ProtocolState.terminal setup.program p')
    (reached : q ∈ (ProtocolState.step setup.program p joint).support)
    (reached' : q' ∈ (ProtocolState.step setup.program p' joint').support)
    (intended : ProtocolState.Intended setup.program q)
    (intended' : ProtocolState.Intended setup.program q')
    {event : setup.informationGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program p = instructionCount setup.program)
    (owned : setup.informationGraph.actor? event ≠ none)
    (same : shown setup False (some p) = shown setup False (some p')) :
    shown setup True (some q) = shown setup True (some q') := by
  classical
  obtain ⟨position, values⟩ := shown_some_eq_iff.mp same
  have before := ProtocolState.remaining_step setup.program p q joint running reached
  have before' := ProtocolState.remaining_step setup.program p' q' joint' running' reached'
  have positions : ProtocolState.remaining setup.program q =
      ProtocolState.remaining setup.program q' := by omega
  have kept : ∀ field, setup.informationGraph.fieldPublic field ∨
      ¬ False ∧ OpensNext setup p field → (pointStore setup p field).isSome →
        pointStore setup q field = pointStore setup q' field := fun field condition here => by
    rw [pointStore_step reached here,
      pointStore_step reached' (pointStore_isSome_congr position field ▸ here)]
    exact values field condition
  refine shown_some_eq_iff.mpr ⟨positions, fun field condition => ?_⟩
  have isPublic := condition.resolve_right fun opening => opening.1 trivial
  by_cases here : (pointStore setup p field).isSome
  · exact kept field (Or.inl isPublic) here
  by_cases later : (pointStore setup q field).isSome
  · rw [pointStore_isSome_iff] at here later
    push Not at here
    obtain ⟨other, rfl, unexecuted⟩ := here
    obtain rfl : other = event := Fin.ext (by have := later other rfl; omega)
    obtain ⟨opened, opens, read⟩ := opens_of_public owned isPublic
    refine (opened_agree reached reached' intended intended' place (position ▸ place) opens).mpr
      (kept opened (Or.inr ⟨id, other, place, opens⟩) ((pointStore_isSome_iff _ _).mpr ?_))
    rintro producer rfl
    have earlier := (EventOrder.sequential.mem_predecessors _ _).mp
      (setup.informationGraph.reads_available other (.inr producer) read)
    omega
  · have absent := pointStore_isSome_congr positions field ▸ later
    rw [Option.not_isSome_iff_eq_none.mp later, Option.not_isSome_iff_eq_none.mp absent]

/-- A history of the intended game is empty exactly before the initial draw. -/
theorem eq_initHistory_of_state {y : setup.intendedProtocol.History} (before : y.state = none) :
    y = setup.intendedProtocol.initHistory := by
  obtain ⟨state, trace⟩ := y
  have count := setup.protocol_history_length _ (restrictAvailable.trace trace)
  have whole : setup.protocolRemaining state = instructionCount setup.program + 1 :=
    congrArg setup.protocolRemaining before
  rw [restrictAvailable.trace_length] at count
  cases trace with
  | start => rfl
  | extend => simp only [Trace.length] at count; omega

/-- **What a history shows determines what its predecessor showed.** -/
theorem shown_prior (wellFormed : setup.WellFormed) {early : Prop}
    {y y' : setup.intendedProtocol.History} (moved : y ≠ setup.intendedProtocol.initHistory)
    (same : shown setup early y.state = shown setup early y'.state) :
    y' ≠ setup.intendedProtocol.initHistory ∧
      shown setup False y.prior.state = shown setup False y'.prior.state := by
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
  change shown setup early state = shown setup early state' at same
  change shown setup False before = shown setup False before'
  have consumed := setup.protocol_remaining_step before state joint legal.1 reached
  have consumed' := setup.protocol_remaining_step before' state' joint' legal'.1 reached'
  have positions : setup.protocolRemaining state = setup.protocolRemaining state' := by
    cases state with
    | none => rw [shown_eq_none same.symm]
    | some q =>
        cases state' with
        | none => cases shown_eq_none same
        | some q' => exact (shown_some_eq_iff.mp same).1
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
            same

/-- What the public sees after a player's step, from what was shown before it. -/
theorem shown_after (wellFormed : setup.WellFormed) {y y' : setup.intendedProtocol.History}
    (moved : y ≠ setup.intendedProtocol.initHistory)
    (moved' : y' ≠ setup.intendedProtocol.initHistory) {point : ProtocolState setup.program}
    (before : y.prior.state = some point) {event : setup.informationGraph.EventId}
    (place : event.val + ProtocolState.remaining setup.program point =
      instructionCount setup.program)
    (owned : setup.informationGraph.actor? event ≠ none)
    (same : shown setup False y.prior.state = shown setup False y'.prior.state) :
    shown setup True y.state = shown setup True y'.state := by
  obtain ⟨state, trace⟩ := y
  obtain ⟨state', trace'⟩ := y'
  cases trace with
  | start => exact (moved rfl).elim
  | @extend source _ prior joint legal reached =>
  cases trace' with
  | start => exact (moved' rfl).elim
  | @extend source' _ prior' joint' legal' reached' =>
  change source = some point at before
  change shown setup False source = shown setup False source' at same
  subst before
  cases source' with
  | none => cases shown_eq_none same
  | some p' =>
      obtain ⟨q, inner, rfl⟩ := PMF.support_map .. ▸ reached
      obtain ⟨q', inner', rfl⟩ := PMF.support_map .. ▸ reached'
      exact shown_next legal.1 legal'.1 inner inner'
        (setup.intended_of_history wellFormed (prior.extend joint legal reached) q rfl)
        (setup.intended_of_history wellFormed (prior'.extend joint' legal' reached') q' rfl)
        place owned same

/-- The open event is the next instruction. -/
theorem position_of_ready {config : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point) :
    event.val + ProtocolState.remaining setup.program point = instructionCount setup.program :=
  (Nat.add_comm _ _).trans (decodeSourcePrefix?_remaining _ _ _ _ _ _ _ _ _ _
    (decodedPoint_decode ready decoded))

/-- The commitment that the open event resolves is the one that is opened next. -/
theorem opensNext_of_ready {config : setup.informationGraph.Config}
    {event : setup.informationGraph.EventId} (ready : config.cut.Ready event)
    {point : ProtocolState setup.program} (decoded : decodedPoint setup config = some point)
    {field : setup.informationGraph.Field}
    (resolves : (setup.informationGraph.nodes event).resolutionField? = some field) :
    OpensNext setup point field := ⟨event, position_of_ready ready decoded, resolves⟩

/-- **The player who opens next knows what is shown.** -/
theorem shown_eq_of_observe {who : Player} {p q : ProtocolState setup.program}
    (own : ∀ field, OpensNext setup p field → setup.informationGraph.fieldVisibleTo who field)
    (same : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program q) :
    shown setup False (some p) = shown setup False (some q) := by
  classical
  refine shown_some_eq_iff.mpr ⟨ProtocolState.remaining_eq_of_observe who _ same,
    fun field condition => ?_⟩
  have visible : (cellField (fieldCell setup field).2).VisibleTo who := by
    rw [← layout_fieldCell]
    exact condition.elim (EventGraph.fieldVisibleTo_of_fieldPublic who) fun opens => own _ opens.2
  exact pointStore_eq_of_cell?_eq (visibleCellsAgree_of_observe same _ visible)

end Vegas
