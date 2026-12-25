module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Delivery.Late

@[expose] public section

/-! # Where passages lead

The passages that can happen at a place have few shapes (`Vegas.possible_cases`,
`Vegas.Replayed.passage_cases`): the program stays and the service record changes, or the program
moves and the service record changes, or the open event expires. In the last case the player who
was to act leaves the program, or the delivery fails (`Vegas.Replayed.expiring_cases`). From this
follow the laws about passages:

* a record determines what the program showed before (`Vegas.delivery_recalls`);
* only the player at its turn can make a delivery late (`Vegas.delivery_punctual`);
* while something is late, the next record does not depend on the hidden values
  (`Vegas.delivery_steady`).
-/

noncomputable section

namespace Vegas

open SourceProgram GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Protocol.InformationModel Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] [Fintype Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool} {O : ProgramOutline setup omits}
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History}
  {control : (application setup timeouts leaks).Control}
  {x y : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
  {who : Player} {d : DeliveryRecord setup timeouts leaks}
  {p : Passage (setup.offeredProtocol omits) (DeliveryRecord setup timeouts leaks)}

local notation "D" => delivery O timeouts leaks bounds horizon scheduler

/-- What the contract shows is what the program shows at the point that it has reached. -/
theorem Replayed.shown_eq (stands : Replayed h control x point) :
    (deliveryRecord setup timeouts leaks (some control)).shown = shown setup x.state := by
  obtain ⟨_, invariant⟩ := invariant_of_trace stands.rawTrace
  rw [stands.record, stands.state]
  exact congrArg (fun observation => some (Shown.mk observation _))
    (publicObserve_eq_of_decoded invariant.reachable stands.decoded)

/-- **A record fits the program history where it is.** -/
theorem delivery_fits (placed : (D).place h = some (x, d)) : (D).Fits x d := by
  classical
  rcases place_cases placed with ⟨_, rfl, rfl⟩ | ⟨control, before, _, stands, rfl⟩
  · exact ⟨_, O.skips_iff.not.mpr id, rfl,
      (ite_eq_right (by rintro ⟨_, none_, _⟩; cases none_)).mpr rfl⟩
  · refine ⟨before, stands.rests, stands.shown_eq.symm, ?_⟩
    have moved := stands.sent
    cases sent : openPacket control.execution.network.inputs
        control.execution.application.publicView with
    | none =>
        refine (ite_eq_right ?_).mpr (Stands.eq_of_unsent moved sent)
        rintro ⟨_, same, sent'⟩
        obtain rfl := Option.some.inj same
        exact Option.not_isSome_iff_eq_none.mpr sent sent'
    | some message =>
        refine (ite_eq_left ⟨_, rfl, Option.isSome_iff_exists.mpr ⟨_, sent⟩⟩).mpr ?_
        simp only [withSent, sentChoice?, sent, Option.map_some, Option.elim_some] at moved
        exact moves_of_ahead? (fun _ => sent_of_callContent) moved

omit [Fintype Player] in
variable (d) in
/-- The service record that a completed event leaves shows what the public observes then, and
everything is new: nothing is sent, and nothing is late. -/
structure Renews
    (r : setup.informationGraph.PublicObservation → ServiceRecord setup timeouts leaks) : Prop where
  observes : ∀ observation, (r observation).contract.observation = observation
  new : ∀ {before after : setup.ProtocolState} {shows}, shown setup before = d.shown →
    setup.protocolRemaining after < setup.protocolRemaining before →
      shown setup after = some shows →
        ¬ (r shows.observation).Sent ∧ (r shows.observation).late = none

namespace Renews

variable {r : setup.informationGraph.PublicObservation → ServiceRecord setup timeouts leaks}
  {d' : DeliveryRecord setup timeouts leaks}

omit [Fintype Player] in
theorem shown_reaching (renews : Renews d r) (x : (setup.offeredProtocol omits).History) :
    (reaching r x).shown = shown setup x.state := by
  unfold DeliveryRecord.shown reaching
  cases shown setup x.state with
  | none => rfl
  | some after => exact congrArg some (Shown.ext (renews.observes _) rfl)

omit [Fintype Player] in
theorem reaching_new (renews : Renews d r) (before : shown setup x.state = d.shown)
    (onward : O.outline.Onward x y) : ¬ (reaching r y).Sent ∧ (reaching r y).late = none := by
  cases after : shown setup y.state with
  | none => simp [reaching, after, DeliveryRecord.Sent, DeliveryRecord.late]
  | some after' =>
      simpa [reaching, after, DeliveryRecord.Sent, DeliveryRecord.late] using
        renews.new before (O.remaining_of_onward onward) after

open Classical in
/-- Where the passage leads in which the contract completes the open event. The program has
moved before, if a player sent its choice, and otherwise it moves now. -/
theorem leads (fits : (D).Fits x d) (leads : (D).Leads
      (if d.Sent then .stays (reaching r) else .moves (reaching r)) x y d') :
    ∃ before, ¬ O.outline.skips before ∧ shown setup before.state = d.shown ∧
      O.outline.Onward before y ∧ (if d.Sent then O.Moves before y else before = x) ∧
        d' = reaching r y := by
  obtain ⟨reached, rests, shows, here⟩ := fits
  refine ⟨reached, rests, shows, ?_⟩
  split at leads
  · rename_i sent
    obtain ⟨rfl, rfl⟩ := leads
    have moves := (ite_eq_left sent).mp here
    exact ⟨moves.1, (ite_eq_left sent).mpr moves, rfl⟩
  · rename_i unsent
    obtain ⟨onward, rfl⟩ := leads
    obtain rfl := (ite_eq_right unsent).mp here
    exact ⟨onward, (ite_eq_right unsent).mpr rfl, rfl⟩

end Renews

variable (setup timeouts leaks) in
/-- A round in which nothing is submitted and nothing is completed. -/
structure QuietRound (r : ServiceRecord setup timeouts leaks)
    (outside : (application setup timeouts leaks).EnvironmentView) : Prop where
  inputs : outside.network.inputs = r.outside.network.inputs
  observation : outside.application.observation = r.contract.observation

/-- **A round that completes the open event renews the record.** -/
theorem Replayed.renews (stands : Replayed h control x point)
    {command : (application setup timeouts leaks).Command}
    {network : MessageNetwork.PublicView Player (WitnessedPacket setup.informationGraph)}
    (inputs : network.inputs = control.execution.network.inputs)
    {accepted : AcceptedHandles setup.informationGraph}
    {receipts : List (MessageId Player × Bool)} :
    Renews (deliveryRecord setup timeouts leaks (some control))
      ((serviceRecord setup timeouts leaks control).completing command network accepted
        receipts) where
  observes _ := rfl
  new := by
    intro before after shows same fewer seen
    rw [stands.shown_eq, stands.state] at same
    cases before with
    | none => cases same
    | some p =>
        cases after with
        | none => cases seen
        | some q =>
            cases seen
            refine stands.completed_new inputs rfl fun event old =>
              mem_order_of_lt fewer ?_ old
            obtain ⟨_, invariant⟩ := invariant_of_trace stands.rawTrace
            exact congrArg EventPublicObservation.completionOrder
              ((publicObserve_eq_of_decoded invariant.reachable stands.decoded).trans
                (congrArg Shown.observation (Option.some.inj same)).symm)

open Classical in
/-- **The passages of a scheduler round.** -/
theorem Replayed.passage_cases (stands : Replayed h control x point)
    {toOpen : Option (Raw L)} {command : (application setup timeouts leaks).Command}
    (member : p ∈
      ((serviceRecord setup timeouts leaks control).passage O toOpen command).support) :
    (∃ event who, command = .application (.expire event) ∧
        control.execution.application.publicView.EventReady event ∧
        control.execution.application.publicView.Due timeouts event ∧
          setup.informationGraph.actor? event = some who ∧
            p = (serviceRecord setup timeouts leaks control).expiring O event) ∨
      (∃ outside leaked, QuietRound setup timeouts leaks (serviceRecord setup timeouts leaks
          control) outside ∧ p = stayAt ((serviceRecord setup timeouts leaks control).round command
            outside leaked) toOpen) ∨
      ∃ r, Renews (deliveryRecord setup timeouts leaks (some control)) r ∧
        (((serviceRecord setup timeouts leaks control).Sent ∧ p = .stays (reaching r)) ∨
          ¬ (serviceRecord setup timeouts leaks control).Sent ∧ p = .moves (reaching r) ∧
            ∃ event, control.execution.application.publicView.EventReady event ∧
              setup.informationGraph.actor? event = none) := by
  cases command with
  | wait =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
  | activate who =>
      obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
  | «include» id =>
      obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
      have inputs : (control.execution.network.includePending id).2.inputs =
          control.execution.network.inputs := by
        unfold MessageNetwork.includePending
        split <;> rfl
      unfold ServiceRecord.including
      rw [serviceRecord_network]
      split
      · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
      · rename_i message found
        split
        · rename_i event chosen
          obtain ⟨named, conditions⟩ := Option.filter_eq_some_iff.mp chosen
          have opened := (of_decide_eq_true conditions).1
          refine Or.inr (Or.inr ⟨_, stands.renews inputs, Or.inl ⟨?_, rfl⟩⟩)
          exact Option.isSome_iff_exists.mpr ⟨_, stands.openPacket_eq
            (stands.input_of_pending (List.mem_of_find?_eq_some found)) named
              ((control.execution.application.publicView_eventReady event).mp opened)⟩
        · refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
          exact ⟨inputs, rfl⟩
  | application command =>
      cases command with
      | advanceClock =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          refine Or.inr (Or.inl ⟨_, _, ?_, rfl⟩)
          exact ⟨rfl, rfl⟩
      | expire event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i failing
            obtain ⟨who, acts⟩ := Option.isSome_iff_exists.mp failing.2.2
            exact Or.inl ⟨event, who, rfl, failing.1, failing.2.1, acts, rfl⟩
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)
      | executeSample event =>
          obtain rfl := (PMF.mem_support_pure_iff _ _).mp member
          split
          · rename_i samples
            refine Or.inr (Or.inr ⟨_, stands.renews rfl, Or.inr ⟨?_, rfl, event, samples⟩⟩)
            exact Option.not_isSome_iff_eq_none.mpr (stands.openPacket_sample
              ((control.execution.application.publicView_eventReady event).mp samples.1) samples.2)
          · exact Or.inr (Or.inl ⟨_, _, ⟨rfl, rfl⟩, rfl⟩)

open Classical in
/-- **What happens when the open event expires**: the player who was to act leaves the program, if
the program offers that, and otherwise the delivery fails. -/
theorem Replayed.expiring_cases (stands : Replayed h control x point)
    {event : setup.informationGraph.EventId}
    (opened : control.execution.application.publicView.EventReady event)
    (acts : setup.informationGraph.actor? event = some who) :
    (omits = false ∧ (serviceRecord setup timeouts leaks control).expiring O event = .fails) ∨
      omits = true ∧ ∃ r, Renews (deliveryRecord setup timeouts leaks (some control)) r ∧
        (∀ state, shown setup state = (deliveryRecord setup timeouts leaks (some control)).shown →
          (setup.offeredProtocol omits).active state who) ∧
          (serviceRecord setup timeouts leaks control).expiring O event = .drops (fun x => O.left
            (if (deliveryRecord setup timeouts leaks (some control)).Sent then O.before x else x))
              (reaching r) := by
  cases omits
  · exact Or.inl ⟨rfl, rfl⟩
  · refine Or.inr ⟨rfl, _, stands.renews (command := .application (.expire event))
      (network := control.execution.network.publicView) rfl
      (accepted := control.execution.application.publicView.accepted)
      (receipts := control.execution.receipts), fun state shows => ?_, ?_⟩
    · rw [stands.shown_eq, stands.state] at shows
      exact Setup.active_shown (admission := .values setup.program) (shown_eq_iff.mp shows).1.symm
        (stands.acting ((control.execution.application.publicView_eventReady event).mp opened) acts)
    · have sent : (deliveryRecord setup timeouts leaks (some control)).Sent ↔
          (serviceRecord setup timeouts leaks control).Sent :=
        ⟨fun ⟨_, same, sent⟩ => Option.some.inj same ▸ sent, fun sent => ⟨_, rfl, sent⟩⟩
      simp only [sent]
      rfl

/-- **What can happen next**: the initial draw, or an act at a turn, or silence of a player
who has nothing to send, or a scheduler round. -/
theorem possible_cases (possible : (D).Possible x d p) :
    (x = (setup.offeredProtocol omits).initHistory ∧ d = ⟨none, none⟩ ∧
        p = .moves (reaching (ServiceRecord.start horizon))) ∨
      ∃ (h : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).History)
          (control : (application setup timeouts leaks).Control) (before : _) (point : _),
        Stands O h control before point x ∧ d = deliveryRecord setup timeouts leaks (some control) ∧
          ((∃ who event o, AtTurn O h control x point who event ∧ p = (D).act d o) ∨
            (∃ who, control.actor = some who ∧ d.turn = none ∧
              p = stayAt ((serviceRecord setup timeouts leaks control).respond who none)
                d.toOpen) ∨
            ∃ command, control.actor = none ∧ d.turn = none ∧
              p ∈ ((serviceRecord setup timeouts leaks control).passage O d.toOpen command).support)
      := by
  obtain ⟨⟨h, placed, running⟩, next⟩ := possible
  rcases place_cases placed with ⟨_, first, rfl⟩ | ⟨control, before, point, stands, rfl⟩
  · refine Or.inl ⟨first, rfl, ?_⟩
    rcases next with ⟨_, member⟩ | ⟨⟨_, turn⟩, _⟩
    · exact (PMF.mem_support_pure_iff _ _).mp member
    · cases turn
  · refine Or.inr ⟨h, control, before, point, stands, rfl, ?_⟩
    rcases next with ⟨idle, member⟩ | ⟨⟨who, turn⟩, same⟩
    · refine Or.inr ?_
      have member : p ∈ (match control.actor with
        | some who => PMF.pure (stayAt ((serviceRecord setup timeouts leaks control).respond who
            none) (deliveryRecord setup timeouts leaks (some control)).toOpen)
        | none => (scheduler control.execution.environmentRecall
            (control.execution.observeEnvironment (application setup timeouts leaks))).bind
              ((serviceRecord setup timeouts leaks control).passage O
                (deliveryRecord setup timeouts leaks (some control)).toOpen)).support :=
        member
      cases acting : control.actor with
      | some who =>
          rw [acting] at member
          exact Or.inl ⟨who, rfl, idle, (PMF.mem_support_pure_iff _ _).mp member⟩
      | none =>
          rw [acting] at member
          obtain ⟨command, _, member⟩ := (PMF.mem_support_bind_iff _ _ _).mp member
          exact Or.inr ⟨command, rfl, idle, member⟩
    · obtain ⟨other, point', event, here, _⟩ := atTurn_of_turn placed turn
      obtain rfl := Option.some.inj (stands.current.symm.trans here.current)
      obtain rfl := Option.some.inj (stands.decoded.symm.trans here.decoded)
      rcases same with same | ⟨way, same⟩
      · exact Or.inl ⟨who, event, none, here, same⟩
      · exact Or.inl ⟨who, event, some way, here, same⟩

omit [Fintype Player] in
/-- A quiet round does not change what was sent for the open event. -/
theorem QuietRound.sent_iff {r : ServiceRecord setup timeouts leaks}
    {outside : (application setup timeouts leaks).EnvironmentView}
    (quiet : QuietRound setup timeouts leaks r outside)
    {command : (application setup timeouts leaks).Command}
    {leaked : Player → List (Message Player (WitnessedPacket setup.informationGraph))} :
    (r.round command outside leaked).Sent ↔ r.Sent := by
  unfold ServiceRecord.Sent
  change (openPacket outside.network.inputs outside.application).isSome ↔ _
  rw [quiet.inputs, openPacket_congr (second := r.contract)
    (congrArg EventPublicObservation.completionOrder quiet.observation)]

open Classical in
/-- **The shapes of the passages that can happen.** -/
theorem possible_shape (possible : (D).Possible x d p) :
    (omits = false ∧ p = .fails) ∨
      (∃ d', d'.shown = d.shown ∧ (d'.Sent ↔ d.Sent) ∧ p = .stays fun _ => d') ∨
      (∃ r, Renews d r ∧ (d.Sent ∨ (setup.offeredProtocol omits).IsChance x.state) ∧
        p = if d.Sent then .stays (reaching r) else .moves (reaching r)) ∨
      (∃ d', d'.shown = d.shown ∧ d'.Sent ∧ ¬ d.Sent ∧ p = .moves fun _ => d') ∨
      omits = true ∧ ∃ r who, Renews d r ∧ (∀ state, shown setup state = d.shown →
        (setup.offeredProtocol omits).active state who) ∧
          p = .drops (fun x => O.left (if d.Sent then O.before x else x)) (reaching r) := by
  have sent_iff {r : ServiceRecord setup timeouts leaks} {toOpen} :
      (DeliveryRecord.mk (some r) toOpen).Sent ↔ r.Sent :=
    ⟨fun ⟨_, same, sent⟩ => Option.some.inj same ▸ sent, fun sent => ⟨r, rfl, sent⟩⟩
  have silent {r : ServiceRecord setup timeouts leaks} {who : Player} {toOpen} :
      (DeliveryRecord.mk (some (r.respond who none)) toOpen).Sent ↔
        (DeliveryRecord.mk (some r) toOpen).Sent :=
    sent_iff.trans (show (r.respond who none).Sent ↔ _ from (sent_iff (r := r)).symm)
  rcases possible_cases possible with ⟨rfl, rfl, rfl⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, way, turn, rfl⟩ | ⟨who, _, _, rfl⟩ | ⟨command, _, _, member⟩⟩
  · refine Or.inr (Or.inr (Or.inl ⟨_, ⟨fun _ => rfl, fun _ _ _ => ⟨?_, ?_⟩⟩,
      Or.inr ⟨id, fun _ => id⟩, (ite_eq_right ?_).symm⟩))
    · exact fun sent => by cases sent
    · refine Option.eq_none_iff_forall_ne_some.mpr fun who late => ?_
      obtain ⟨_, _, _, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
      cases found
    · rintro ⟨_, none_, _⟩
      cases none_
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨number, _, act⟩
    · exact Or.inr (Or.inl ⟨_, by rw [turn.record]; rfl,
        by rw [turn.record]; exact silent, act⟩)
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨_, by rw [turn.record]; rfl, sent_iff.mpr ?_,
        by rw [turn.record, sent_iff]; exact turn.not_sent, act⟩)))
      obtain ⟨packet, same, named⟩ := turn.packet_names number
      rw [same]
      exact turn.sent_respond named
  · refine Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)
    · rfl
    · exact silent
  · rcases stands.passage_cases member with ⟨event, who, rfl, opened, _, acts, rfl⟩ |
      ⟨_, _, quiet, rfl⟩ | ⟨r, renews, ⟨sent, rfl⟩ | ⟨unsent, rfl, event, opened, chance⟩⟩
    · exact (stands.expiring_cases opened acts).imp id fun ⟨may, r, renews, active, same⟩ =>
        Or.inr (Or.inr (Or.inr ⟨may, r, who, renews, active, same⟩))
    · refine Or.inr (Or.inl ⟨_, ?_, by rw [stands.record, sent_iff, sent_iff, quiet.sent_iff], rfl⟩)
      exact congrArg (fun observation => some (Shown.mk observation _)) quiet.observation
    · exact Or.inr (Or.inr (Or.inl ⟨r, renews, Or.inl ⟨_, rfl, sent⟩,
        (ite_eq_left ⟨_, rfl, sent⟩).symm⟩))
    · obtain rfl := Stands.eq_of_unsent stands.sent (Option.not_isSome_iff_eq_none.mp unsent)
      refine Or.inr (Or.inr (Or.inl ⟨r, renews, Or.inr (stands.isChance
        ((control.execution.application.publicView_eventReady event).mp opened) chance),
          (ite_eq_right ?_).symm⟩))
      exact fun sent => unsent (sent_iff.mp (stands.record ▸ sent))

open Classical in
/-- Where a dropped delivery leads: the player left before the event completed. -/
theorem drops_leads (fits : (D).Fits x d) {who : Player} (may : omits = true)
    (acts : ∀ state, shown setup state = d.shown → (setup.offeredProtocol omits).active state who) :
    ∃ before, ¬ O.outline.skips before ∧ shown setup before.state = d.shown ∧
      (if d.Sent then O.Moves before x else before = x) ∧
        (setup.offeredProtocol omits).active before.state who ∧
          O.left (if d.Sent then O.before x else x) = O.left before ∧
            O.outline.Onward before (O.left before) := by
  obtain ⟨reached, rests, shows, here⟩ := fits
  have active := acts _ shows
  refine ⟨reached, rests, shows, here, active, ?_, O.onward_left may active⟩
  split at here
  · rename_i sent
    rw [ite_eq_left sent, O.before_eq rests here]
  · rename_i unsent
    rw [ite_eq_right unsent, here]

open Classical in
/-- **Where a dropped delivery leads**: the player whose choice was due has left the program, and
nothing is sent or late. -/
theorem delivery_leaves
    {back : (setup.offeredProtocol omits).History → (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.drops back next)) :
    omits = true ∧ ∃ who before, ¬ O.outline.skips before ∧ shown setup before.state = d.shown ∧
      (if d.Sent then O.Moves before x else before = x) ∧
        (setup.offeredProtocol omits).active before.state who ∧ back x = O.left before ∧
          O.outline.Onward before (O.left before) ∧
            ¬ (next (back x)).Sent ∧ (next (back x)).late = none := by
  rcases possible_shape possible with ⟨_, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ |
    ⟨_, _, _, _, same⟩ | ⟨may, r, who, renews, acts, same⟩
  · cases same
  · cases same
  · split_ifs at same
  · cases same
  · cases same
    obtain ⟨before, rests, shows, moves, active, same, onward⟩ :=
      drops_leads (delivery_fits possible.1.choose_spec.1) may acts
    refine ⟨may, who, before, rests, shows, moves, active, same, onward, ?_⟩
    simp only [same]
    exact renews.reaching_new shows onward

/-- At a history that fits a record, the next step matters. -/
theorem delivery_rests (fits : (D).Fits x d) : ¬ O.outline.skips x := by
  obtain ⟨reached, rests, _, here⟩ := fits
  split_ifs at here
  · exact O.rests_of_onward here.1
  · exact here ▸ rests

/-- Whether a record fits depends only on what matters. -/
theorem delivery_fits_spot (same : O.outline.spot x = O.outline.spot y) (fits : (D).Fits x d) :
    (D).Fits y d := by
  have shows := O.shown_eq same
  have rests : ¬ O.outline.skips y := by
    rw [O.skips_iff, ← O.shown_congr same, ← O.skips_iff]
    exact delivery_rests fits
  obtain ⟨reached, rests', before, here⟩ := fits
  by_cases sent : d.Sent
  · obtain ⟨prior, rests'', earlier, moves⟩ := ((ite_eq_left sent).mp here).back rests' shows.symm
    exact ⟨prior, rests'', earlier.trans before, (ite_eq_left sent).mpr moves⟩
  · obtain rfl := (ite_eq_right sent).mp here
    exact ⟨y, rests, shows.symm.trans before, (ite_eq_right sent).mpr rfl⟩

/-- **The program moves by itself only where it draws.** -/
theorem delivery_chance {next : (setup.offeredProtocol omits).History →
      DeliveryRecord setup timeouts leaks} (idle : d.turn = none)
    (possible : (D).Possible x d (.moves next)) :
    (setup.offeredProtocol omits).IsChance x.state := by
  rcases possible_cases possible with ⟨rfl, _, _⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨who, event, way, turn, _⟩ | ⟨_, _, _, same⟩ | ⟨command, _, _, member⟩⟩
  · exact ⟨fun over => over, fun who active => by cases active⟩
  · cases idle.symm.trans turn.turn_eq
  · cases same
  · rcases stands.passage_cases member with ⟨_, _, _, opened, _, acts, same⟩ | ⟨_, _, _, same⟩ |
      ⟨_, _, ⟨_, same⟩ | ⟨_, _, event, ready, chance⟩⟩
    · rcases stands.expiring_cases opened acts with ⟨_, ends⟩ | ⟨_, _, _, _, ends⟩ <;>
        cases same.trans ends
    · cases same
    · cases same
    · have ready := (control.execution.application.publicView_eventReady event).mp ready
      have unsent := stands.openPacket_sample ready chance
      exact Stands.eq_of_unsent stands.sent unsent ▸ stands.isChance ready chance

/-- **At a turn the player moves in both games.** -/
theorem delivery_acting (acting : (D).Acting who h x d) :
    ¬ (onePacketProtocol setup timeouts leaks bounds horizon scheduler).terminal h.state ∧
      (onePacketProtocol setup timeouts leaks bounds horizon scheduler).active h.state who ∧
        ¬ (setup.offeredProtocol omits).terminal x.state ∧
          (setup.offeredProtocol omits).active x.state who := by
  obtain ⟨control, point, event, turn, _⟩ := atTurn_of_turn acting.1 acting.2
  refine ⟨turn.running turn.acting, turn.active_iff.mpr turn.acting, ?_⟩
  rw [turn.state]
  exact ⟨ProtocolState.not_terminal_of_actor _ _ _ _ turn.acts, turn.acts⟩

/-- **The next record tells where the program came from.** -/
theorem delivery_reached {x' y' : (setup.offeredProtocol omits).History}
    {next : (setup.offeredProtocol omits).History → DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d (.moves next)) (spots : O.outline.spot x = O.outline.spot x')
    (here : (D).Fits x' d) (onward : O.outline.Onward x' y) (fits : (D).Fits y' (next y)) :
    next y' = next y ∧ ∃ z, (D).Fits z d ∧ O.Moves z y' := by
  classical
  rcases possible_shape possible with ⟨_, same⟩ | ⟨_, _, _, same⟩ | ⟨r, renews, chance, same⟩ |
    ⟨_, shows, sent, unsent, same⟩ | ⟨_, _, _, _, _, same⟩
  · cases same
  · cases same
  · split_ifs at same with unsent
    cases same
    obtain ⟨reached, rests, shows, here⟩ := here
    obtain rfl := (ite_eq_right unsent).mp here
    obtain ⟨_, _, shows', after⟩ := fits
    obtain rfl := (ite_eq_right (renews.reaching_new shows onward).1).mp after
    rw [renews.shown_reaching] at shows'
    obtain ⟨prior, rests', earlier, moves⟩ :=
      (O.moves_of_chance (O.outline.isChance spots (chance.resolve_left unsent))
        onward).back rests shows'
    exact ⟨by simp only [reaching, shows'], prior,
      ⟨_, rests', earlier.trans shows, (ite_eq_right unsent).mpr rfl⟩, moves⟩
  · cases same
    obtain ⟨reached, rests, before, after⟩ := fits
    exact ⟨rfl, reached, ⟨_, rests, before.trans shows, (ite_eq_right unsent).mpr rfl⟩,
      (ite_eq_left sent).mp after⟩
  · cases same

/-- **What a record recalls.** -/
theorem delivery_recalls {y' : (setup.offeredProtocol omits).History}
    {d' : DeliveryRecord setup timeouts leaks} (possible : (D).Possible x d p)
    (leads : (D).Leads p x y d') (fits : (D).Fits y' d') :
    ∃ x' z, (D).Fits x' d ∧ (D).Leads p x' z d' ∧ (D).spot z = (D).spot y' := by
  classical
  have here := delivery_fits possible.1.choose_spec.1
  rcases possible_shape possible with ⟨_, rfl⟩ | ⟨_, shows, sent, rfl⟩ |
    ⟨r, renews, chance, rfl⟩ | ⟨_, shows, sent, unsent, rfl⟩ | ⟨may, r, who, renews, acts, rfl⟩
  · exact leads.elim
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨reached, rests, before, after⟩ := fits
    refine ⟨y', y', ⟨reached, rests, before.trans shows, ?_⟩, ⟨rfl, rfl⟩, rfl⟩
    simpa only [sent] using after
  · obtain ⟨before, rests, shows, onward, here, rfl⟩ := Renews.leads here leads
    obtain ⟨reached, _, shows', after⟩ := fits
    obtain rfl := (ite_eq_right (renews.reaching_new shows onward).1).mp after
    rw [renews.shown_reaching] at shows'
    have moves : O.Moves before y := by
      by_cases sent : d.Sent
      · exact (ite_eq_left sent).mp here
      · obtain rfl := (ite_eq_right sent).mp here
        exact O.moves_of_chance (chance.resolve_left sent) onward
    obtain ⟨prior, rests', earlier, moves'⟩ := moves.back rests shows'
    have same : reaching r y = reaching r reached := by simp only [reaching, shows']
    by_cases sent : d.Sent
    · refine ⟨reached, reached, ⟨_, rests', earlier.trans shows, (ite_eq_left sent).mpr moves'⟩,
        ?_, rfl⟩
      rw [ite_eq_left sent]
      exact ⟨rfl, same⟩
    · refine ⟨prior, reached, ⟨_, rests', earlier.trans shows, (ite_eq_right sent).mpr rfl⟩,
        ?_, rfl⟩
      rw [ite_eq_right sent]
      exact ⟨moves'.1, same⟩
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨reached, rests, before, after⟩ := fits
    exact ⟨reached, y', ⟨reached, rests, before.trans shows, (ite_eq_right unsent).mpr rfl⟩,
      ⟨((ite_eq_left sent).mp after).1, rfl⟩, rfl⟩
  · obtain ⟨before, rests, shows, moves, active, same, onward⟩ := drops_leads here may acts
    obtain rfl : d' = reaching r (O.left before) :=
      leads.2.trans (congrArg (reaching r) (leads.1.trans same))
    obtain ⟨reached, _, shows', after⟩ := fits
    obtain rfl := (ite_eq_right (renews.reaching_new shows onward).1).mp after
    rw [renews.shown_reaching] at shows'
    obtain ⟨z, earlier, spot, stays⟩ := O.left_back may active (shown_eq_iff.mp shows').1
    have rests' : ¬ O.outline.skips z := by
      rw [O.skips_iff, (shown_eq_iff.mp earlier).1, ← O.skips_iff]
      exact rests
    have after := O.shown_eq spot
    have record : reaching r (O.left before) = reaching r (O.left z) := by
      simp only [reaching, after, shows']
    by_cases sent : d.Sent
    · obtain ⟨x', moves'⟩ := stays ((ite_eq_left sent).mp moves)
      exact ⟨x', _, ⟨z, rests', earlier.trans shows, (ite_eq_left sent).mpr moves'⟩,
        ⟨by simp only [ite_eq_left sent, O.before_eq rests' moves'], record⟩, spot⟩
    · exact ⟨z, _, ⟨z, rests', earlier.trans shows, (ite_eq_right sent).mpr rfl⟩,
        ⟨by simp only [ite_eq_right sent], record⟩, spot⟩

/-- **While something is late, the next record does not depend on the hidden values.** -/
theorem delivery_steady {x' y' : (setup.offeredProtocol omits).History}
    {r r' : DeliveryRecord setup timeouts leaks}
    (possible : (D).Possible x d p) (possible' : (D).Possible x' d p)
    (leads : (D).Leads p x y r) (leads' : (D).Leads p x' y' r') :
    r = r' ∨ (r.late = none ∧ r'.late = none) := by
  classical
  have here := delivery_fits possible.1.choose_spec.1
  have here' := delivery_fits possible'.1.choose_spec.1
  rcases possible_shape possible with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨r, renews, _, rfl⟩ |
    ⟨_, _, _, _, rfl⟩ | ⟨may, r, who, renews, acts, rfl⟩
  · exact leads.elim
  · exact Or.inl (leads.2.trans leads'.2.symm)
  · obtain ⟨_, _, shows, onward, _, rfl⟩ := Renews.leads here leads
    obtain ⟨_, _, shows', onward', _, rfl⟩ := Renews.leads here' leads'
    exact Or.inr ⟨(renews.reaching_new shows onward).2, (renews.reaching_new shows' onward').2⟩
  · exact Or.inl (leads.2.trans leads'.2.symm)
  · obtain ⟨_, _, shows, _, _, same, onward⟩ := drops_leads here may acts
    obtain ⟨_, _, shows', _, _, same', onward'⟩ := drops_leads here' may acts
    rw [leads.2.trans (congrArg (reaching r) (leads.1.trans same)),
      leads'.2.trans (congrArg (reaching r) (leads'.1.trans same'))]
    exact Or.inr ⟨(renews.reaching_new shows onward).2, (renews.reaching_new shows' onward').2⟩

/-- A player who has sent the packet for the open event did so at an earlier turn. -/
theorem Replayed.earlier_turn (stands : Replayed h control x point)
    {event : setup.informationGraph.EventId}
    (own : control.execution.application.publicView.ownTurn? who = some event)
    (sent : (serviceRecord setup timeouts leaks control).Sent) :
    ∃ turn ∈ (serviceRecord setup timeouts leaks control).turns who,
      turn.1.1.ownTurn? who = some event := by
  obtain ⟨message, first⟩ := Option.isSome_iff_exists.mp sent
  obtain ⟨input, other, named, opened⟩ := openPacket_names first
  obtain ⟨ready, acts⟩ := PublicView.ownTurn?_spec _ who event own
  obtain rfl := PublicView.eventReady_unique opened ready
  obtain ⟨entry, member, _, turn⟩ := stands.exists_turn_of_input input named
  obtain rfl : message.sender = who := Option.some.inj
    ((PublicView.ownTurn?_spec _ _ _ turn).2.symm.trans acts)
  exact ⟨_, List.mem_map.mpr ⟨entry, member, rfl⟩, turn⟩

/-- **Only the player at its turn can make a delivery late.** -/
theorem delivery_punctual {d' : DeliveryRecord setup timeouts leaks} (possible : (D).Possible x d p)
    (leads : (D).Leads p x y d') (late : d'.late = some who) :
    d.late = some who ∨ d.turn = some who := by
  classical
  have respond : ∀ {r : ServiceRecord setup timeouts leaks} {actor packet},
      d.service = some r → (r.respond actor packet).late = some who →
        ((r.contract.ownTurn? actor).isSome → (∀ event, r.contract.ownTurn? actor = some event →
          ∀ turn ∈ r.turns actor, turn.1.1.ownTurn? actor ≠ some event) →
            d.turn = some actor) → d.late = some who ∨ d.turn = some who := by
    intro r actor packet service late here
    rcases r.late_respond late with before | ⟨rfl, _, own, first⟩
    · left
      unfold DeliveryRecord.late
      rw [service]
      exact before
    · exact Or.inr (here own first)
  rcases possible_cases possible with ⟨_, _, rfl⟩ | ⟨h, control, before, point, stands,
    rfl, ⟨actor, event, way, turn, same⟩ | ⟨actor, acting, idle, rfl⟩ | ⟨command, _, _, member⟩⟩
  · obtain ⟨_, rfl⟩ := leads
    obtain ⟨_, _, late⟩ := Option.bind_eq_some_iff.mp late
    obtain ⟨_, shows, rfl⟩ := Option.map_eq_some_iff.mp ‹_ = some _›
    obtain ⟨_, _, _, _, found, _⟩ := (ServiceRecord.late_eq_some_iff _).mp late
    cases found
  · rcases turn.act_cases way with ⟨_, act⟩ | ⟨_, _, act⟩
    · rw [same.trans act] at leads
      obtain ⟨_, rfl⟩ := leads
      exact respond rfl late fun _ _ => turn.turn_eq
    · rw [same.trans act] at leads
      obtain ⟨_, rfl⟩ := leads
      exact respond rfl late fun _ _ => turn.turn_eq
  · obtain ⟨_, rfl⟩ := leads
    refine respond rfl late fun own first => ?_
    obtain ⟨event, own'⟩ := Option.isSome_iff_exists.mp own
    by_cases sent : (serviceRecord setup timeouts leaks control).Sent
    · obtain ⟨turn, member, again⟩ := stands.earlier_turn own' sent
      exact (first event own' turn member again).elim
    · change (if _ then _ else _) = _
      rw [ite_eq_right sent]
      exact Option.filter_eq_some_iff.mpr ⟨acting, decide_eq_true own⟩
  · have here := delivery_fits possible.1.choose_spec.1
    have none_ {r} (renews : Renews (deliveryRecord setup timeouts leaks (some control)) r)
        (leads : (D).Leads (if (deliveryRecord setup timeouts leaks (some control)).Sent then
          .stays (reaching r) else .moves (reaching r)) x y d') : False := by
      obtain ⟨_, _, shows, onward, _, rfl⟩ := Renews.leads here leads
      cases (renews.reaching_new shows onward).2.symm.trans late
    rcases stands.passage_cases member with ⟨event, who, _, opened, _, acts, rfl⟩ |
      ⟨_, _, quiet, rfl⟩ | ⟨r, renews, ⟨sent, rfl⟩ | ⟨unsent, rfl, _⟩⟩
    · rcases stands.expiring_cases opened acts with ⟨_, same⟩ | ⟨may, r, renews, active, same⟩
      · rw [same] at leads
        exact leads.elim
      · rw [same] at leads
        obtain ⟨_, _, shows, _, _, left, onward⟩ := drops_leads here may active
        rw [leads.2.trans (congrArg (reaching r) (leads.1.trans left))] at late
        cases (renews.reaching_new shows onward).2.symm.trans late
    · obtain ⟨_, rfl⟩ := leads
      exact Or.inl ((ServiceRecord.late_round _
        (congrArg EventPublicObservation.completionOrder quiet.observation)).symm.trans late)
    · exact (none_ renews (by rw [ite_eq_left ⟨_, rfl, sent⟩]; exact leads)).elim
    · refine (none_ renews ?_).elim
      rw [ite_eq_right fun ⟨_, same, sent⟩ => unsent (Option.some.inj same ▸ sent)]
      exact leads

end Vegas
