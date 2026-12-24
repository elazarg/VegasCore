module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.AcceptedInjective
public import Vegas.Game.OnePacket.Beliefs.AcceptedOwner
public import Vegas.Game.OnePacket.Beliefs.OwnBindings
public import Vegas.Game.OnePacket.Beliefs.OwnerSettled
public import Vegas.Game.OnePacket.Beliefs.SwapInputs

@[expose] public section

/-! # The swap of all hidden values between two histories of a player

Take two native histories at which `who` owes no failure and has one
late-delivery key, a source point `p` whose cells the first history stores, and
a source point `q` whose cells `who` sees at the second
(`Vegas.SwapEnds`). The site swap (`Vegas.siteSwap`) exchanges every hidden
value: at a field, the values of its cell at `p` and `q`; at a handle of `who`,
the values `who` prepared there in the two histories; at another player's
accepted handle, the values of the commitment cell accepting it.

On everything `who` sees, does or prepares, the site swap is the owner swap
between the two views of `who` (`Vegas.SwapEnds.agreesOn`).

When the first history replays an intended history ending at `p`, the point `q`
ends another intended history of the same length, and `who` is to move, the
swap guard holds at the end of the first history (`Vegas.SwapEnds.guard`):

* the inputs are allowed, since both points find the cells of a setup draw;
* the pair at an accepted handle is the pair of the commitment cell accepting
  it (`Vegas.SwapEnds.readsAccepted`), so accepted commitments and initial
  handles are compatible;
* a completed reveal reads a commitment both points publish alike, and a ready
  reveal is `who`'s turn, whose binding both keys deliver alike
  (`Vegas.SwapEnds.bindingCellsAgree`);
* a recalled request for owned evidence of `who` was emitted in both histories,
  so its handle holds one value in both; another player's opens a ready or
  completed reveal, whose binding is the only field accepting the handle.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} [DecidableEq (CellTy Player L)]

section Swap

variable (who : Player) (first second : PlayerView setup.informationGraph)
  (p q : ProtocolState setup.program)

/-- The handle pairs of the site swap: the values `who` prepared at its own
handles in the two views, and at another player's accepted handle the values of
the commitment cell accepting it. -/
def siteHandlePairs (handle : Handle setup.informationGraph) : Option (Raw L × Raw L) :=
  if handle.1 = who then ownerHandlePairs who first second handle
  else betweenHandlePairs setup p q first.publicView.accepted handle

variable {p q}

/-- **The site swap**: the swap of every hidden value between two source points
and two views of `who`. -/
def siteSwap (publicAgree : PublicCellsAgree setup p q)
    (succeed : CommitmentCellsSucceed setup p q) : HiddenSwap setup.informationGraph :=
  HiddenSwap.ofPairs (betweenPairs publicAgree succeed) (siteHandlePairs who first second p q)

end Swap

section OwnPairs

open Classical in
/-- At two points storing values at a binding field, the pair of the field's
commitment cell is the pair of the candidates of the two values. -/
private theorem commitmentRawPair_of_pointStore {p q : ProtocolState setup.program}
    {field : setup.informationGraph.Field} {owner : Player} {payload : L.Ty}
    (layoutEq : setup.informationGraph.layout field = .binding owner payload)
    {left right : (setup.informationGraph.layout field).Value}
    (firstStore : pointStore setup p field = some left)
    (secondStore : pointStore setup q field = some right) :
    commitmentRawPair setup p q (fieldCell setup field) =
      match State.candidateOfValue owner (setup.informationGraph.layout field) left,
        State.candidateOfValue owner (setup.informationGraph.layout field) right with
      | .openable first, .openable second =>
          if first = second then none else some (first, second)
      | _, _ => none := by
  unfold pointStore at firstStore secondStore
  have general : ∀ (kind : EventGraph.EventField Player L) (cell : VarId × CellTy Player L)
      (kindEq : kind = cellField cell.2) (_ : kind = .binding owner payload)
      (left right : kind.Value),
      (ProtocolState.cell? setup.program p cell.1 cell.2).map (fun value =>
        cast (congrArg EventGraph.EventField.Value kindEq.symm) (cellValue value)) = some left →
      (ProtocolState.cell? setup.program q cell.1 cell.2).map (fun value =>
        cast (congrArg EventGraph.EventField.Value kindEq.symm) (cellValue value)) = some right →
      commitmentRawPair setup p q cell =
        match State.candidateOfValue owner kind left, State.candidateOfValue owner kind right with
        | .openable first, .openable second =>
            if first = second then none else some (first, second)
        | _, _ => none := by
    rintro _ ⟨name, kind⟩ rfl bindingEq left right leftFound rightFound
    obtain rfl := cellField_eq_binding bindingEq
    obtain ⟨leftValue, leftCell, rfl⟩ := Option.map_eq_some_iff.mp leftFound
    obtain ⟨rightValue, rightCell, rfl⟩ := Option.map_eq_some_iff.mp rightFound
    change ProtocolState.cell? setup.program p name (.commitment owner payload) = _ at leftCell
    change ProtocolState.cell? setup.program q name (.commitment owner payload) = _ at rightCell
    simp only [commitmentRawPair, leftCell, rightCell]
    change PublicationResult (L.Val payload) at leftValue rightValue
    cases leftValue with
    | failure => simp [State.candidateOfValue, cellValue, cellField]
    | success leftValue =>
        cases rightValue with
        | failure => simp [State.candidateOfValue, cellValue, cellField]
        | success rightValue => simp [State.candidateOfValue, cellValue, cellField]
  exact general _ _ (layout_fieldCell setup field) layoutEq left right firstStore secondStore

end OwnPairs

variable [Fintype Player]
  {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

variable (setup timeouts leaks bounds horizon scheduler) in
/-- **The two ends of a site swap.** Two native histories at which `who` owes no
failure and has one late-delivery key, a point `p` whose cells the first stores,
and a point `q` whose cells `who` sees at the second. -/
structure SwapEnds (who : Player) (first second : (application setup timeouts leaks).Control)
    (p q : ProtocolState setup.program) : Prop where
  firstTrace : Nonempty ((onePacketProtocol setup timeouts leaks bounds horizon
    scheduler).Trace (some first))
  secondTrace : Nonempty ((onePacketProtocol setup timeouts leaks bounds horizon
    scheduler).Trace (some second))
  firstDebtFree : ∀ point, nativeDecodedState setup timeouts leaks (some first) = some point →
    ¬ ProtocolState.OwesFailure who setup.program point
  secondDebtFree : ∀ point, nativeDecodedState setup timeouts leaks (some second) = some point →
    ¬ ProtocolState.OwesFailure who setup.program point
  sameKey : lateKey setup timeouts leaks who (some (first.execution.logs who,
      first.execution.observe (application setup timeouts leaks) who)) =
    lateKey setup timeouts leaks who (some (second.execution.logs who,
      second.execution.observe (application setup timeouts leaks) who))
  firstStore : ∀ field, first.execution.application.config.store field = pointStore setup p field
  secondStore : ∀ field, setup.informationGraph.fieldVisibleTo who field →
    second.execution.application.config.store field = pointStore setup q field

namespace SwapEnds

variable {who : Player} {first second : (application setup timeouts leaks).Control}
  {p q : ProtocolState setup.program}
  (ends : SwapEnds setup timeouts leaks bounds horizon scheduler who first second p q)

include ends

/-- Both ends have one public view. -/
theorem publicView_eq : first.execution.application.publicView =
    second.execution.application.publicView := by
  have key := ends.sameKey
  simp only [lateKey, Option.some.injEq, LateKey.mk.injEq] at key
  obtain ⟨-, currentEq, -, -⟩ := key
  simp only [operationalView, Prod.mk.injEq] at currentEq
  exact currentEq.1

/-- Both ends accept one table of handles. -/
theorem accepted_eq : first.execution.application.accepted =
    second.execution.application.accepted :=
  congrArg PublicView.accepted ends.publicView_eq

/-- The two points store one value at every public field. -/
theorem public_eq {field : setup.informationGraph.Field}
    (isPublic : setup.informationGraph.fieldPublic field) :
    pointStore setup p field = pointStore setup q field := by
  have publicStore := congrArg (fun view : PublicView setup.informationGraph =>
    view.observation.store field) ends.publicView_eq
  change (if setup.informationGraph.fieldPublic field then
      first.execution.application.config.store field else none) =
    (if setup.informationGraph.fieldPublic field then
      second.execution.application.config.store field else none) at publicStore
  simp only [isPublic, ↓reduceIte] at publicStore
  have visible : setup.informationGraph.fieldVisibleTo who field := by
    unfold EventGraph.fieldPublic at isPublic
    unfold EventGraph.fieldVisibleTo
    revert isPublic
    cases setup.informationGraph.layout field <;>
      simp [EventGraph.EventField.IsPublic, EventGraph.EventField.VisibleTo]
  rw [← ends.firstStore, ← ends.secondStore field visible, publicStore]

/-- The two points agree on public cells. -/
theorem publicAgree : PublicCellsAgree setup p q := by
  intro field isPublic left right leftFound rightFound
  have same := cell?_eq_of_pointStore_eq (ends.public_eq isPublic)
  rw [leftFound, rightFound] at same
  exact Option.some.inj same

/-- **The site swap reads the accepted handles**: the pair at an accepted handle
is the pair of the commitment cell accepting it. -/
theorem readsAccepted :
    ReadsAccepted setup p q first.execution.application.accepted
      (siteHandlePairs who (first.execution.application.playerView who)
        (second.execution.application.playerView who) p q) := by
  obtain ⟨firstTrace⟩ := ends.firstTrace
  obtain ⟨secondTrace⟩ := ends.secondTrace
  rintro field ⟨owner, slot⟩ accepted
  unfold siteHandlePairs
  by_cases owned : owner = who
  · subst owned
    simp only [↓reduceIte]
    obtain ⟨payload, layoutEq⟩ := accepted_owner_of_trace (timeouts := timeouts) firstTrace accepted
    have visible := (privateTo_of_binding layoutEq).1
    obtain ⟨left, leftStore, leftCandidate⟩ := ownBinding_candidate (timeouts := timeouts)
      firstTrace ends.firstDebtFree accepted rfl
    obtain ⟨right, rightStore, rightCandidate⟩ := ownBinding_candidate (timeouts := timeouts)
      secondTrace ends.secondDebtFree (ends.accepted_eq ▸ accepted) rfl
    rw [ends.firstStore] at leftStore
    rw [ends.secondStore field visible] at rightStore
    rw [commitmentRawPair_of_pointStore layoutEq leftStore rightStore, ← leftCandidate,
      ← rightCandidate]
    unfold ownerHandlePairs
    simp only [↓reduceIte]
    rfl
  · simp only [owned, ↓reduceIte]
    exact betweenHandlePairs_of_accepted
      (acceptedInjective_of_trace (timeouts := timeouts) bounds firstTrace) accepted

/-- **On what `who` sees, does and prepares, the site swap is the owner swap**
between the two views of `who`. -/
theorem agreesOn (succeed : CommitmentCellsSucceed setup p q) :
    (siteSwap who (first.execution.application.playerView who)
        (second.execution.application.playerView who) ends.publicAgree succeed).AgreesOn
      (ownerSwap who (first.execution.application.playerView who)
        (second.execution.application.playerView who)) who := by
  classical
  obtain ⟨firstTrace⟩ := ends.firstTrace
  obtain ⟨secondTrace⟩ := ends.secondTrace
  have pairs : ∀ field, setup.informationGraph.fieldVisibleTo who field →
      (betweenPairs ends.publicAgree succeed).pair field =
        (ownerPairs who (first.execution.application.playerView who)
          (second.execution.application.playerView who)).pair field := by
    intro field visible
    by_cases isPublic : setup.informationGraph.fieldPublic field
    · rw [(betweenPairs ends.publicAgree succeed).public_none field isPublic,
        (ownerPairs who _ _).public_none field isPublic]
    · have privateTo : PrivateTo who field := ⟨visible, isPublic⟩
      change betweenPair setup p q field = ownerValuePair who _ _ field
      unfold ownerValuePair
      simp only [privateTo, ↓reduceIte]
      have firstSeen : (first.execution.application.playerView who).observation.store field =
          pointStore setup p field :=
        (EventGraph.playerStore_of_visible _ who _ field visible).trans (ends.firstStore field)
      have secondSeen : (second.execution.application.playerView who).observation.store field =
          pointStore setup q field :=
        (EventGraph.playerStore_of_visible _ who _ field visible).trans
          (ends.secondStore field visible)
      rw [betweenPair_eq_pointStore, firstSeen, secondSeen]
      cases leftStore : pointStore setup p field with
      | none => rfl
      | some left =>
          cases rightStore : pointStore setup q field with
          | none => rfl
          | some right =>
              have leftFine := noFailure_of_debtFree (timeouts := timeouts) firstTrace
                ends.firstDebtFree field privateTo left ((ends.firstStore field).trans leftStore)
              have rightFine := noFailure_of_debtFree (timeouts := timeouts) secondTrace
                ends.secondDebtFree field privateTo right
                ((ends.secondStore field visible).trans rightStore)
              simp only [foundPair, leftFine, rightFine, or_false]
  refine ⟨fun field visible => ?_, fun event acting => ?_, fun slot => ?_⟩
  · change EventGraph.pairSwap ((betweenPairs ends.publicAgree succeed).pair field) =
      EventGraph.pairSwap ((ownerPairs who _ _).pair field)
    rw [pairs field visible]
  · change (betweenPairs ends.publicAgree succeed).action event = (ownerPairs who _ _).action event
    unfold EventGraph.SwapPairs.action
    cases nodeView setup.informationGraph event with
    | resolve | sample => rfl
    | bind owner payload outputEq codeEq =>
        rw [nodeView_bind_actor outputEq codeEq] at acting
        cases Option.some.inj acting
        have visible : setup.informationGraph.fieldVisibleTo who (.inr event) := by
          change (setup.informationGraph.outputLayout event).VisibleTo who
          rw [outputEq]
          rfl
        simp only [pairs _ visible]
  · change EventGraph.pairSwap (siteHandlePairs who _ _ p q (who, slot)) =
      EventGraph.pairSwap (ownerHandlePairs who _ _ (who, slot))
    unfold siteHandlePairs
    simp only [↓reduceIte]

/-- **Ready and completed reveals read commitments both points hold alike.** A
completed reveal published its binding, and both points store the publication. A
ready reveal is `who`'s turn, and both keys deliver the value of its binding. -/
theorem bindingCellsAgree (wellFormed : setup.WellFormed)
    {x y : setup.intendedProtocol.History} (firstState : x.state = some p)
    (secondState : y.state = some q) (sameLength : x.trace.length = y.trace.length)
    (decoded : decodedPoint setup first.execution.application.config = some p)
    (readyOwn : ∀ event, first.execution.application.config.cut.Ready event →
      ∀ owner payload binding checks outputEq codeEq,
        nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
          codeEq → owner = who)
    {event : setup.informationGraph.EventId}
    (active : first.execution.application.config.cut.Ready event ∨
      event ∈ first.execution.application.config.cut.completed)
    {owner : Player} {payload : L.Ty}
    {binding : EventGraph.FieldRef setup.informationGraph.layout (.binding owner payload)}
    {checks : List (EventGraph.GuardCheck setup.informationGraph.layout payload)}
    {outputEq : setup.informationGraph.outputLayout event = .publication payload}
    {codeEq : cast (congrArg (EventGraph.EventCode setup.informationGraph.layout) outputEq)
      (setup.informationGraph.nodes event) = .resolve owner payload binding checks}
    (view : nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
      codeEq) :
    ProtocolState.cell? setup.program p (fieldCell setup binding.field).1
        (.commitment owner payload) =
      ProtocolState.cell? setup.program q (fieldCell setup binding.field).1
        (.commitment owner payload) := by
  obtain ⟨name, -, -, cell⟩ := fieldCell_resolveBinding outputEq codeEq
  rcases active with ready | completed
  · obtain rfl := readyOwn event ready owner payload binding checks outputEq codeEq view
    have firstTurn := ownTurn?_of_ready setup first.execution.application ready
      (nodeView_resolve_actor outputEq codeEq)
    have secondTurn := ends.publicView_eq ▸ firstTurn
    have key := ends.sameKey
    simp only [lateKey, Option.some.injEq, LateKey.mk.injEq] at key
    obtain ⟨-, -, -, deliveredEq⟩ := key
    rw [deliveredValue_of_turn (timeouts := timeouts)
        (view := first.execution.observe (application setup timeouts leaks) owner) firstTurn view,
      deliveredValue_of_turn (timeouts := timeouts)
        (view := second.execution.observe (application setup timeouts leaks) owner) secondTurn
        view] at deliveredEq
    have viewGet := eq_of_heq (Sigma.mk.inj (Option.some.inj deliveredEq)).2
    unfold EventGraph.FieldRef.get? at viewGet
    have stores := (cast_inj _).mp viewGet
    have visible := (privateTo_of_binding binding.layout_eq).1
    change setup.informationGraph.playerStore owner first.execution.application.config.store
        binding.field =
      setup.informationGraph.playerStore owner second.execution.application.config.store
        binding.field at stores
    rw [EventGraph.playerStore_of_visible _ owner _ _ visible,
      EventGraph.playerStore_of_visible _ owner _ _ visible, ends.firstStore,
      ends.secondStore _ visible] at stores
    have same := cell?_eq_of_pointStore_eq stores
    rw [cell] at same ⊢
    exact same
  · refine revealedCellsAgree wellFormed firstState secondState sameLength
      (decodedPoint_revealedInto decoded completed outputEq codeEq) ?_
    have isPublic : setup.informationGraph.fieldPublic (.inr event) := by
      unfold EventGraph.fieldPublic
      change (setup.informationGraph.outputLayout event).IsPublic
      rw [outputEq]
      trivial
    have same := cell?_eq_of_pointStore_eq (ends.public_eq isPublic)
    change ProtocolState.cell? setup.program p (eventCell setup.program event).1
        (eventCell setup.program event).2 =
      ProtocolState.cell? setup.program q (eventCell setup.program event).1
        (eventCell setup.program event).2 at same
    have kindEq : (eventCell setup.program event).2 = .publication payload := by
      have layoutEq := (outputLayout_eventCell setup.program event).symm.trans outputEq
      revert layoutEq
      rcases (eventCell setup.program event).2 with _ | _ | _ | _
      all_goals intro layoutEq
      all_goals cases layoutEq
      rfl
    rw [kindEq] at same
    exact same

/-- **The swap guard of the site swap** at the end of the first history, when it
replays an intended history ending at `p`, `q` ends an intended history of the
same length, and every ready reveal is `who`'s. -/
theorem guard (wellFormed : setup.WellFormed) {x y : setup.intendedProtocol.History}
    (firstState : x.state = some p) (secondState : y.state = some q)
    (sameLength : x.trace.length = y.trace.length)
    (succeed : CommitmentCellsSucceed setup p q)
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some first))
    (replayed : intendedHistory? setup timeouts leaks bounds horizon scheduler trace = some x)
    (readyOwn : ∀ event, first.execution.application.config.cut.Ready event →
      ∀ owner payload binding checks outputEq codeEq,
        nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
          codeEq → owner = who) :
    SwapGuardState setup timeouts
      (siteSwap who (first.execution.application.playerView who)
        (second.execution.application.playerView who) ends.publicAgree succeed)
      (swapAllowed (siteSwap who (first.execution.application.playerView who)
        (second.execution.application.playerView who) ends.publicAgree succeed))
      (some first) := by
  have reads := ends.readsAccepted
  have decoded : decodedPoint setup first.execution.application.config = some p := by
    rw [← firstState, intendedHistory?_state (timeouts := timeouts) trace replayed]
    rfl
  have agree := fun (event : setup.informationGraph.EventId) active owner payload binding checks
      outputEq codeEq view =>
    ends.bindingCellsAgree wellFormed firstState secondState sameLength decoded readyOwn
      (event := event) active (owner := owner) (payload := payload) (binding := binding)
      (checks := checks) (outputEq := outputEq) (codeEq := codeEq) view
  refine ⟨?_, fun event candidate accepted => bindCompatible_of_readsAccepted reads accepted,
    fun event active => revealFixed_of_readsAccepted reads _ (fun _ _ held => held) event
      (agree event active), fun player recalled member submission sent => ?_,
    HiddenSwap.expired_ofPairs _ _ _⟩
  · exact inputs_mem_swapAllowed (timeouts := timeouts) firstState secondState _
      (initialHandlesCompatible_of_readsAccepted reads
        (fun _ _ _ layoutEq => accepted_initial_of_trace (timeouts := timeouts) trace layoutEq))
      trace replayed
  · cases owned : submission.evidence with
    | none | forward => trivial
    | owned fact =>
        change EventGraph.pairSwap (siteHandlePairs who _ _ p q fact.handle) fact.raw = fact.raw
        have own := ownedRequestsOwn_history (timeouts := timeouts) trace player recalled member
          submission sent fact owned
        by_cases same : player = who
        · -- The envelope carrying the fact is recalled at both ends, so the fact holds at both.
          subst same
          obtain ⟨secondTrace⟩ := ends.secondTrace
          have key := ends.sameKey
          simp only [lateKey, Option.some.injEq, LateKey.mk.injEq] at key
          obtain ⟨-, -, recalledEq, -⟩ := key
          obtain ⟨message, emitted, evidence, -⟩ := ownedRequestsEmitted_history
            (timeouts := timeouts) bounds trace player recalled member submission sent
          have carried : fact ∈ message.payload.evidence.toList := by
            rw [evidence fact owned]
            exact List.mem_singleton_self fact
          have holds : ∀ {control : (application setup timeouts leaks).Control}
              (_ : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
                (some control)) (entry : (application setup timeouts leaks).PlayerEntry),
              entry ∈ control.execution.logs player → entry.emitted = some message →
                fact.Holds control.execution.application := by
            intro control nativeTrace entry entryMember entryEmitted
            have sound : ((packetEvidence timeouts) leaks).Sound control.execution :=
              ((packetEvidence timeouts) leaks).history_sound (initialDistribution setup) horizon
                scheduler ((bounds.onePacketMenu timeouts leaks).toRawTrace
                  (initialDistribution setup) horizon scheduler nativeTrace)
            exact sound.inputs message (output_mem_inputs_of_trace (timeouts := timeouts) bounds
              nativeTrace player message
              (List.mem_filterMap.mpr ⟨entry, entryMember, entryEmitted⟩)) fact carried
          have mapped := recalledEq ▸ List.mem_map_of_mem
            (f := fun entry : (application setup timeouts leaks).PlayerEntry =>
              (operationalView setup timeouts leaks entry.beforeView, entry.emitted)) member
          obtain ⟨entry, entryMember, entryEq⟩ := List.mem_map.mp mapped
          have firstHolds := holds trace recalled member emitted
          have secondHolds := holds secondTrace entry entryMember
            ((congrArg Prod.snd entryEq).trans emitted)
          have handleEq : fact.handle = (player, fact.handle.2) := Prod.ext own rfl
          unfold OpeningFact.Holds at firstHolds secondHolds
          rw [handleEq] at firstHolds secondHolds ⊢
          unfold siteHandlePairs
          simp only [↓reduceIte]
          rw [ownerHandlePairs_of_candidates_eq _ _ _ (firstHolds.trans secondHolds.symm)]
          rfl
        · -- The opened reveal reads the only field accepting the handle.
          have foreign : fact.handle.1 ≠ who := fun equal => same (own.symm.trans equal)
          obtain ⟨event, owner, payload, binding, checks, outputEq, codeEq, view, active,
            onlyField⟩ := certificate_field (timeouts := timeouts) bounds trace player recalled
              member submission sent fact owned
          by_cases found : ∃ field, first.execution.application.accepted field =
              some fact.handle
          · obtain ⟨field, accepted⟩ := found
            cases onlyField field accepted
            obtain ⟨name, _, _, cell⟩ := fieldCell_resolveBinding outputEq codeEq
            have equal := agree event active owner payload binding checks outputEq codeEq view
            rw [cell] at equal
            rw [reads _ _ accepted, cell, commitmentRawPair_eq_none_of_agree equal]
            rfl
          · have notFound : ¬ ∃ field, (first.execution.application.playerView
                who).publicView.accepted field = some fact.handle := found
            unfold siteHandlePairs betweenHandlePairs
            simp only [foreign, ↓reduceIte, notFound, ↓reduceDIte]
            rfl

end SwapEnds

end Vegas
