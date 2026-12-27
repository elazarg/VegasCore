module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Lost
public import Vegas.Game.OnePacket.Delivery.Passing
public import Vegas.Game.OnePacket.Choice.PendingEvent
public import Vegas.Ledger.Event.PacketSettlement

@[expose] public section

/-! # Only a late player fails

An event expires at its deadline. By then its owner has had a turn, by the reaction bound
condition. If the owner sent its packet at the first turn, the packet was acceptable
(`Vegas.Replayed.acceptable`) and early enough, so protected inclusion delivered it before
the deadline (`Vegas.Stands.withinDeadline`). Hence an event expires only if its owner let its
first turn pass (`Vegas.Stands.late_of_due`). So only a late delivery fails
(`Vegas.delivery_fails`) or is dropped (`Vegas.delivery_drops`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction Ledger

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {deadlines : EventDeadlines setup.programOrderGraph}
  {leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)}
  {bounds : MessageBounds setup.programOrderGraph} {horizon : Nat}
  {builder : (application setup deadlines leaks).Builder}
  {h : (onePacketProtocol setup deadlines leaks bounds horizon builder).History}
  {control : (application setup deadlines leaks).Control}
  {x y : (setup.offeredProtocol omits).History}
  {point : ProtocolState setup.program} {who : Player}
  {d : DeliveryRecord setup deadlines leaks}
  {p : Passage (setup.offeredProtocol omits) (DeliveryRecord setup deadlines leaks)}
  {delay bound : setup.programOrderGraph.EventId → Nat}

local notation "E" => onePacketProtocol setup deadlines leaks bounds horizon builder
local notation "N" => onePacketInformation setup deadlines leaks bounds horizon builder
local notation "D" => delivery O deadlines leaks bounds horizon builder

/-- **Where a response was made.** Every entry of a player's log was written at an earlier
regular history, at which the player was activated and its log ended just before. -/
theorem Stands.exists_response (stands : Stands O h control x point y)
    {earlier later : List (application setup deadlines leaks).PlayerEntry}
    {entry : (application setup deadlines leaks).PlayerEntry}
    (split : control.execution.logs who = earlier ++ entry :: later) :
    ∃ (h₀ h₁ : (E).History) (before : (application setup deadlines leaks).Control)
      (x₁ : (setup.offeredProtocol omits).History) (point₁ : ProtocolState setup.program),
      Ends h₀ before ∧ Replayed h₁ (answered setup deadlines leaks before who entry.action)
        x₁ point₁ ∧
      before.actor = some who ∧ before.execution.logs who = earlier ∧
      entry = respondEntry deadlines leaks before.execution who entry.action := by
  obtain ⟨state, trace⟩ := h
  induction trace generalizing control x point y later with
  | start => cases stands.current
  | @extend source target prior joint legal reached ih =>
      have moved := ExecutionProtocol.History.extend_ne_initHistory ⟨_, prior⟩ legal reached
      cases placed : place O ⟨source, prior⟩ with
      | none =>
          cases (ExecutionProtocol.History.readAll_eq_none
            (h := ⟨target, prior.extend joint legal reached⟩) placed).symm.trans stands.placed
      | some found =>
          rcases place_cases (d := found.2) placed with ⟨empty, _, _⟩ |
            ⟨before, _, _, there, _⟩
          · obtain rfl : source = none := empty
            obtain ⟨draw, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            obtain rfl := Option.some.inj (same.trans stands.current)
            cases earlier <;> cases split
          · rcases there.later_cases (later := ⟨target, prior.extend joint legal reached⟩) moved
                rfl with ⟨actor, action, acting, _, state⟩ |
                  ⟨remaining, execution, command, next, rfl, moved, state⟩
            · obtain rfl := Option.some.inj (stands.current.symm.trans state)
              have split := (respond_recall deadlines leaks before.execution actor who
                action).symm.trans split
              split at split
              · rename_i same
                subst same
                rcases List.eq_nil_or_concat later with rfl | ⟨later, last, rfl⟩
                · obtain ⟨rfl, same⟩ := List.append_inj' split rfl
                  obtain rfl := (List.cons.inj same).1.symm
                  exact ⟨_, _, _, _, _, there.toEnds, stands.toReplayed, acting, rfl, rfl⟩
                · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at split
                  exact ih (List.append_inj' split rfl).1 there
              · exact ih split there
            · obtain rfl := Option.some.inj (stands.current.symm.trans state)
              exact ih ((application setup deadlines leaks).environmentStep_recall execution next
                command moved ▸ split) there

namespace Replayed

variable (stands : Replayed h control x point)
include stands

/-- A packet for the open event is acceptable until the deadline. -/
theorem acceptable {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (input : message ∈ control.execution.network.inputs)
    {event : setup.programOrderGraph.EventId}
    (named : message.payload.packet.event? setup.programOrderGraph = some event)
    (ready : control.execution.application.config.cut.Ready event)
    (meets : control.execution.application.WithinDeadline deadlines event) :
    freshPacketAcceptable deadlines control.execution.application.publicView message := by
  obtain ⟨onLedger, handled⟩ := stands.handle_isSome input named ready meets
  obtain ⟨valid, correct, _⟩ := (countPermits_eq_true_iff _ _).mp (stands.clean.2 message input)
  obtain ⟨other, named', credential⟩ := (EnvelopeContent.credentialValid_iff _).mp valid
  obtain rfl := Option.some.inj (named'.symm.trans named)
  obtain ⟨id, ⟨call, evidence, _⟩⟩ := message
  cases credential
  cases call with
  | malformed raw => cases named
  | commitment event candidate =>
      cases named
      exact ⟨(State.publicView_bindingIncludable deadlines _ id _ candidate).mpr
        (Option.isSome_iff_exists.mpr ⟨onLedger, handled⟩), rfl⟩
  | opening event candidate raw =>
      cases named
      obtain ⟨_, _, _, owner, payload, binding, checks, outputEq, codeEq, value, _, node, sender,
        handleOwner, accepted, rfl, _⟩ := (handle_opening_iff deadlines _ _ id _ candidate _).mp
          handled
      exact (freshPacketAcceptable_opening_iff deadlines _ id _ owner payload binding checks
        outputEq codeEq node candidate _ evidence _).mpr
          ⟨(State.publicView_eventReady _ _).mpr ready, meets, correct.1, sender, handleOwner,
            accepted, rfl, rfl⟩

end Replayed

/-- **What is sent at the first turn arrives in time.** While the event is open, its
deadline has not passed. -/
theorem Stands.withinDeadline
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (inclusion : InclusionBound deadlines leaks (initialDistribution setup) horizon builder
      bound)
    (meets : MeetsDeadlines deadlines delay bound) (stands : Stands O h control x point y)
    {event : setup.programOrderGraph.EventId}
    (ready : control.execution.application.config.cut.Ready event)
    {earlier later : List (application setup deadlines leaks).PlayerEntry}
    {entry : (application setup deadlines leaks).PlayerEntry}
    (split : control.execution.logs who = earlier ++ entry :: later)
    (turn : entry.beforeView.application.publicView.ownTurn? who = some event)
    (first : ∀ entry ∈ earlier, entry.beforeView.application.publicView.ownTurn? who ≠ some event)
    {message : Message Player (EnvelopeContent setup.programOrderGraph)}
    (emitted : entry.emitted = some message) :
    control.execution.application.WithinDeadline deadlines event := by
  have owned := (PublicView.ownTurn?_spec _ _ _ turn).2
  have opened := (PublicView.ownTurn?_spec _ _ _ turn).1
  have recorded : entry ∈ control.execution.logs who := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨input, sender, _, named, own⟩ := stands.emitted_at_turn recorded emitted
  obtain rfl := Option.some.inj (turn.symm.trans own)
  have call : FreshPacket deadlines leaks who event bound entry message := by
    obtain ⟨_, _, ⟨remaining, actor, before⟩, _, _, there, after, acting, log, same⟩ :=
      stands.exists_response split
    cases acting
    have view : entry.beforeView.application.publicView = before.application.publicView :=
      congrArg (fun entry => entry.beforeView.application.publicView) same
    have fits : before.application.publicView.InclusionFitsDeadline deadlines bound event :=
      firstActivation_inclusionFits setup deadlines leaks bounds horizon builder delay bound
        reaction meets there.trace rfl event (view ▸ turn)
        (fun entry member => first entry (log ▸ member))
    have contract := (reactive_respond_application deadlines leaks before who entry.action).2
    have member : entry ∈ (answered setup deadlines leaks ⟨remaining, some who, before⟩ who
        entry.action).execution.logs who := by
      change entry ∈ (before.respond (application setup deadlines leaks) who entry.action).logs who
      rw [respond_recall, ite_eq_left rfl]
      exact List.mem_append_right _ (List.mem_singleton.mpr same)
    have within : (before.respond (application setup deadlines leaks) who
        entry.action).application.WithinDeadline deadlines event := by
      have fits := fits.withinDeadline
      rw [← contract] at fits
      exact fits
    have accepted := after.acceptable (after.emitted_at_turn member emitted).1 named
      ((State.publicView_eventReady _ _).mp (contract ▸ view ▸ opened)) within
    exact
      { fresh := (stands.signed.emissions who entry recorded message emitted).2.imp
          fun _ => And.left
        emitted, authored := sender, addressed := named, ready := opened
        fits := view ▸ fits
        conforming := by
          change freshPacketAcceptable deadlines entry.beforeView.application.publicView message
          exact (view.trans contract.symm) ▸ accepted }
  have sole : ∀ other ∈ earlier ++ later,
      ¬ EmitsOtherFor deadlines leaks other event message.id := by
    rintro other member ⟨packet, emitted', _, named', different⟩
    have member : other ∈ control.execution.logs who := by
      rw [split]
      rcases List.mem_append.mp member with before | after
      · exact List.mem_append_left _ before
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ after)
    exact different (congrArg Message.id (stands.input_unique
      (stands.emitted_at_turn member emitted').1 input named' named))
  have trace := stands.rawTrace
  exact Ledger.FreshPacket.withinDeadline deadlines leaks who event owned trace
    (inclusion control trace) earlier entry later message split call sole
    (Ledger.settlesFreshPackets_history deadlines leaks inclusion who event
      (setup.programOrderGraph.sequentialize_solitary event).ownerSolitary owned trace earlier entry
        later message split call sole) ready.1

/-- **An event expires only if its owner is late.** -/
theorem Stands.late_of_due
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (inclusion : InclusionBound deadlines leaks (initialDistribution setup) horizon builder
      bound)
    (meets : MeetsDeadlines deadlines delay bound) (stands : Stands O h control x point y)
    (waiting : control.actor = none) {event : setup.programOrderGraph.EventId}
    (opened : control.execution.application.publicView.EventReady event)
    (due : control.execution.application.publicView.Due deadlines event)
    (acts : setup.programOrderGraph.actor? event = some who) :
    (deliveryRecord setup deadlines leaks (some control)).late = some who := by
  obtain ⟨entered, activated, due⟩ := due
  have ready := (State.publicView_eventReady _ _).mp opened
  have margin := meets event (Option.isSome_iff_exists.mpr ⟨who, acts⟩)
  obtain ⟨entry, recorded, own⟩ := recalled_turn_of_ownerActivatedSince deadlines leaks
    (initialDistribution setup) horizon builder control stands.rawTrace waiting event
    (setup.programOrderGraph.sequentialize_solitary event).ownerSolitary who entered acts
    (reaction control stands.rawTrace event who entered acts opened activated (by
      change deadlines.duration event ≤ control.execution.application.clock - entered at due
      omega))
  let there := fun turn : TurnRecord setup deadlines leaks =>
    decide (turn.1.1.ownTurn? who = some event)
  let read := fun entry : (application setup deadlines leaks).PlayerEntry =>
    (operationalView setup deadlines leaks entry.beforeView, entry.emitted)
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome
    (p := there ∘ read) |>.mpr ⟨entry, recorded, decide_eq_true own⟩)
  obtain ⟨own, earlier, later, split, before⟩ := List.find?_eq_some_iff_append.mp found
  refine (RunRecord.late_eq_some_iff _).mpr ⟨event, _, opened, acts,
    List.find?_map.trans (congrArg (Option.map read) found), ?_⟩
  cases emitted : first.emitted with
  | none => exact emitted
  | some message =>
      have within := stands.withinDeadline reaction inclusion meets ready split
        (of_decide_eq_true own) (fun entry member => of_decide_eq_false
          (Bool.not_eq_eq_eq_not.mp (before entry member))) emitted
      obtain ⟨_, activated', early⟩ := (State.timely_iff deadlines _ _).mpr within
      obtain rfl := Option.some.inj (activated'.symm.trans activated)
      omega

/-- The passages that end a delivery happen when the open event expires. -/
private theorem late_of_ends
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (inclusion : InclusionBound deadlines leaks (initialDistribution setup) horizon builder
      bound)
    (meets : MeetsDeadlines deadlines delay bound) (possible : (D).Possible x d p)
    (stops : ∀ next, p ≠ .stays next ∧ p ≠ .moves next) : ∃ i, (D).late d = some i := by
  classical
  rcases possible_cases possible with ⟨_, _, rfl⟩ | ⟨h, control, before, point,
    stands, rfl, ⟨who, event, way, turn, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨command, waiting, _, member⟩⟩
  · exact ((stops _).2 rfl).elim
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨_, _, act⟩
    · exact ((stops _).1 act).elim
    · exact ((stops _).2 act).elim
  · exact ((stops _).1 rfl).elim
  · rcases stands.passage_cases member with ⟨_, who, _, opened, due, acts, _⟩ |
      ⟨_, _, _, rfl⟩ | ⟨_, _, ⟨_, rfl⟩ | ⟨_, rfl, _⟩⟩
    · exact ⟨who, stands.late_of_due reaction inclusion meets waiting opened due acts⟩
    · exact ((stops _).1 rfl).elim
    · exact ((stops _).1 rfl).elim
    · exact ((stops _).2 rfl).elim

/-- **A failure is due to a late player**, and happens only if players may not omit actions. -/
theorem delivery_fails
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (inclusion : InclusionBound deadlines leaks (initialDistribution setup) horizon builder
      bound)
    (meets : MeetsDeadlines deadlines delay bound) (possible : (D).Possible x d .fails) :
    (∃ i, (D).late d = some i) ∧ ∀ i info, (D).omission i info = none := by
  refine ⟨late_of_ends reaction inclusion meets possible fun _ => ⟨nofun, nofun⟩, ?_⟩
  rcases possible_shape possible with ⟨never, _⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ |
    ⟨_, _, _, _, same⟩ | ⟨_, _, _, _, _, same⟩
  · exact O.omission_eq_none never
  · cases same
  · split_ifs at same
  · cases same
  · cases same

/-- **What is dropped is late**, and afterwards nothing is. -/
theorem delivery_drops
    (reaction : ReactionBound deadlines leaks (initialDistribution setup) horizon builder delay)
    (inclusion : InclusionBound deadlines leaks (initialDistribution setup) horizon builder
      bound)
    (meets : MeetsDeadlines deadlines delay bound)
    {back : (setup.offeredProtocol omits).History → (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup deadlines leaks}
    (possible : (D).Possible x d (.drops back next)) :
    (∃ i, (D).late d = some i) ∧ (D).late (next (back x)) = none := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, punctual⟩ := delivery_leaves possible
  exact ⟨late_of_ends reaction inclusion meets possible fun _ => ⟨nofun, nofun⟩, punctual⟩

end Vegas
