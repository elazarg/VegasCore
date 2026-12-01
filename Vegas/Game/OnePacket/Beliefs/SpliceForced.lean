module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.SequentialPrior
public import Vegas.Game.OnePacket.Beliefs.SplicePoint
public import Vegas.Game.OnePacket.Beliefs.SwapFiberSum
public import Vegas.Game.OnePacket.Beliefs.SwapBaseWeight
public import Vegas.Game.OnePacket.Beliefs.CellObservation
public import Vegas.Game.SourceDebtObservation
public import Vegas.Source.FailedBindingDeviation
public import Vegas.Source.IntendedPrefixSwap

@[expose] public section

/-! # Responders along a history at a forced site are forced

Fix a history `h` ending at an own turn of `who`, with decoded point `p`, and an
intended point `w` that `who` observes like `p` and at which nobody owes a
failure. A responder `r ≠ who` at a state along `h` may owe at `p` (its own
cells may be the ones that went wrong), and the swap between `p` and `w` may
move what `r` sees. Splicing `p` and `w` for `r`
(`Vegas.SourceProgram.ProtocolState.splicePoint`) keeps `r`'s hidden cells and
takes everybody else's from `w`. Conditional independence gives a supported initial draw
for the splice. With at most two players the draw at `p` itself suffices. The guarded swap
maps `h` and each of its prefixes to histories (`Vegas.forcedAgent_of_splice`):

* it fixes `r`, so the image of each prefix carries `r`'s information there;
* at the image of the end of `h`, every player other than `r` observes its cells
  as at `w`, so nobody but `r` owes a failure or is excluded; and `r`'s failed
  reveals are publications, which `who` observes as at `w`, where none failed
  (`Vegas.not_revealFailed_splice`). So the image is in a forced state of `r`
  (`Vegas.forcedPoint_splice`), and so is the image of every prefix, since
  forced states reach back along transitions.

Hence every responder along `h` acts at an information state forced for it.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph} [DecidableEq (CellTy Player L)]

section Points

variable {p q w : ProtocolState setup.program} {r : Player}

/-- **The swap between two points at the same position finds the second point's
cells at the first.** -/
theorem cell?_between_self (shape : ProtocolState.SameShape setup.program p q) (name : VarId)
    (kind : CellTy Player L) :
    ProtocolState.cell? setup.program
        ((CellSwap.between setup.program p q).protocolState setup.program p) name kind =
      ProtocolState.cell? setup.program q name kind := by
  have found := ProtocolState.isSome_cell?_eq_of_sameShape name kind setup.program p q shape
  rw [ProtocolState.cell?_swap]
  cases pFound : ProtocolState.cell? setup.program p name kind with
  | none =>
      rw [pFound] at found
      cases qFound : ProtocolState.cell? setup.program q name kind with
      | none => rfl
      | some _ => rw [qFound] at found; cases found
  | some left =>
      rw [pFound] at found
      cases qFound : ProtocolState.cell? setup.program q name kind with
      | none => rw [qFound] at found; cases found
      | some right =>
          simp [CellSwap.between, pFound, qFound, swapFound]

/-- At the swap of `p` toward its splice with `w` for `r`, every player other
than `r` observes its cells as at `w`. -/
theorem observedAlike_between_splice (shape : ProtocolState.SameShape setup.program p w)
    {other : Player} (different : other ≠ r) :
    ProtocolState.ObservedAlike other setup.program
      ((CellSwap.between setup.program p
        (ProtocolState.splicePoint setup.program r p w)).protocolState setup.program p) w := by
  have spliceShape : ProtocolState.SameShape setup.program p
      (ProtocolState.splicePoint setup.program r p w) :=
    ProtocolState.sameShape_swap _ setup.program p
  refine ProtocolState.observedAlike_of_cell? other setup.program setup.namesNodup _ _
    (ProtocolState.sameShape_swap_left _ setup.program p w shape) fun name kind visible => ?_
  rw [cell?_between_self spliceShape]
  refine ProtocolState.cell?_splicePoint_of_not_hidden ?_ shape
  cases kind with
  | publicData => simp [CellTy.hiddenOwner?]
  | publication => simp [CellTy.hiddenOwner?]
  | commitment owner payload =>
      cases (visible : owner = other)
      simpa [CellTy.hiddenOwner?] using different
  | privateInput owner payload =>
      cases (visible : owner = other)
      simpa [CellTy.hiddenOwner?] using different

/-- **No failed reveal of `r` at the splice image.** The swap of `p` toward its
splice with an intended point `w` for `r` holds no failed reveal of `r`: failed
reveals are publications, which any other player `who` observes there as at
`w`, and an intended point has none. This holds even when `r` itself owes at
`p`. -/
theorem not_revealFailed_splice (shape : ProtocolState.SameShape setup.program p w)
    (intendedW : ProtocolState.Intended setup.program w) {who : Player} (different : who ≠ r) :
    ¬ ProtocolState.RevealFailed r setup.program
      ((CellSwap.between setup.program p
        (ProtocolState.splicePoint setup.program r p w)).protocolState setup.program p) :=
  fun failed => ProtocolState.Intended.not_owesFailure r setup.program w intendedW
    (Or.inl (ProtocolState.RevealFailed.indebted setup.program w
      ((ProtocolState.revealFailed_iff_of_observedAlike r who setup.program _ _
        (observedAlike_between_splice shape different)).mp failed)))

/-- **The splice image is forced for `r`.** At the swap of a point `p`, carrying
the registry and publication status of its program point, toward its splice with
an intended point `w` for `r`, both carrying the registry and publication status
of their program point and agreeing on public default status, `r` has no failed
reveal and nobody else is excluded or owes a failure, provided some player other
than `r` exists. -/
theorem forcedPoint_splice (shape : ProtocolState.SameShape setup.program p w)
    (sameDefaulted : ProtocolState.defaulted setup.program p =
      ProtocolState.defaulted setup.program w)
    (staticP : ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) p)
    (staticW : ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) w)
    (intendedW : ProtocolState.Intended setup.program w) {who : Player} (different : who ≠ r) :
    ForcedPoint setup r
      ((CellSwap.between setup.program p
        (ProtocolState.splicePoint setup.program r p w)).protocolState setup.program p) := by
  refine ⟨not_revealFailed_splice shape intendedW different, fun other otherDifferent =>
    ⟨fun excluded => ProtocolState.not_excluded_of_intended other setup.program w intendedW
      (by
        unfold ProtocolState.Excluded at excluded ⊢
        rwa [ProtocolState.defaulted_swap, sameDefaulted] at excluded),
    fun owes => ProtocolState.Intended.not_owesFailure other setup.program w intendedW
      ((ProtocolState.owesFailure_iff_of_observedAlike other setup.program _ _ _ _
        (ProtocolState.staticAt_swap _ setup.program _ _ p staticP) staticW
        (observedAlike_between_splice shape otherDifferent)).mp owes)⟩⟩

end Points

section Native

variable [Fintype Player]
  {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

omit [DecidableEq (CellTy Player L)] in
/-- An initialized history is no prefix of the empty history. -/
theorem not_tracePrefix_start {control : (application setup timeouts leaks).Control}
    {prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control)}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace none) :
    ¬ TracePrefix prior trace := by
  intro isPrefix
  have length := isPrefix.length_le
  rw [trace_eq_start_of_none (timeouts := timeouts) trace] at length
  have positive : ∀ {state}
      (prefixTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state),
      state = some control → 0 < prefixTrace.length := by
    intro state prefixTrace initialized
    cases prefixTrace with
    | start => cases initialized
    | extend => simp [Trace.length]
  have := positive prior rfl
  simp [Trace.length] at length
  omega

omit [DecidableEq (CellTy Player L)] in
/-- **Forced images reach back along a history.** If the image under a hidden
swap of a history guarded at its end is forced for a player, so is the image of
each of its initialized prefixes. -/
theorem forcedState_image_of_tracePrefix (swap : HiddenSwap setup.informationGraph)
    {allowed : Set setup.informationGraph.Inputs}
    (initialClosed : ∀ state ∈ (initialDistribution setup).support, state.config.inputs ∈ allowed →
      state.swap swap ∈ (initialDistribution setup).support)
    (bounded : ∀ handle raw, raw ∈ bounds.values → swap.raw handle raw ∈ bounds.values)
    (failures : ∀ event, swap.values.ExpiryFixed event)
    (r : Player) {control : (application setup timeouts leaks).Control}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    {state} {trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state}
    (isPrefix : TracePrefix prior trace) (guarded : SwapGuardState setup timeouts swap allowed
      state)
    (forced : ForcedState setup timeouts leaks r (swap.protocolState state)) :
    ForcedState setup timeouts leaks r (some (swap.control control)) := by
  let symmetry := onePacketSwapSymmetry (timeouts := timeouts) bounds
    (initialDistribution setup) horizon
    scheduler swap
    initialClosed bounded failures
  induction isPrefix with
  | refl => exact forced
  | @extend source target before earlier joint legal realized ih =>
      cases source with
      | none => exact (not_tracePrefix_start (timeouts := timeouts) before earlier).elim
      | some previous =>
          have guardSource := symmetry.guard_source before legal realized guarded
          exact ih guardSource (forcedState_of_transition (timeouts := timeouts)
            (symmetry.mapTrace before guardSource) (symmetry.act (some previous) joint)
            (symmetry.realized before legal realized guarded) forced)

omit [DecidableEq (CellTy Player L)] in
/-- The swap guard reaches back along a history. -/
theorem swapGuardState_of_tracePrefix (swap : HiddenSwap setup.informationGraph)
    {allowed : Set setup.informationGraph.Inputs}
    (initialClosed : ∀ state ∈ (initialDistribution setup).support, state.config.inputs ∈ allowed →
      state.swap swap ∈ (initialDistribution setup).support)
    (bounded : ∀ handle raw, raw ∈ bounds.values → swap.raw handle raw ∈ bounds.values)
    (failures : ∀ event, swap.values.ExpiryFixed event)
    {first : (application setup timeouts leaks).ProtocolState}
    {prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace first}
    {state} {trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace state}
    (isPrefix : TracePrefix prior trace) (guarded : SwapGuardState setup timeouts swap allowed
      state) :
    SwapGuardState setup timeouts swap allowed first := by
  let symmetry := onePacketSwapSymmetry (timeouts := timeouts) bounds
    (initialDistribution setup) horizon
    scheduler swap
    initialClosed bounded failures
  induction isPrefix with
  | refl => exact guarded
  | @extend _ _ before earlier joint legal realized ih =>
      exact ih (symmetry.guard_source before legal realized guarded)

/-- **Responders along a history at a forced site are forced.** Take a history
ending at a state `current` with decoded point `p`, at which every ready reveal
belongs to `who`, and the end `w` of an intended history that `who` observes like
`p`, at which nobody owes a failure. Assume the commitments changed by the splice
that retains the responder's hidden cells are successful. Under either prior condition,
with bounds covering every binding field, every player
`r ≠ who` acting at a state along the history acts at an information state
forced for it. -/
theorem forcedAgent_of_splice (wellFormed : setup.WellFormed)
    (priors : SequentialPriorCondition setup timeouts leaks bounds horizon scheduler)
    (covered : BindingFieldsCovered bounds)
    {who : Player} {current : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some current))
    {p w : ProtocolState setup.program}
    (decodedP : decodedPoint setup current.execution.application.config = some p)
    {second : setup.intendedProtocol.History} (secondState : second.state = some w)
    (sameView : ProtocolState.observe who setup.program p =
      ProtocolState.observe who setup.program w)
    (staticW : ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) w)
    (readyOwn : ∀ event, current.execution.application.config.cut.Ready event →
      ∀ owner payload binding checks outputEq codeEq,
        nodeView setup.informationGraph event = .resolve owner payload binding checks outputEq
          codeEq →
          owner = who)
    {r : Player}
    (succeed : CommitmentCellsSucceed setup p (ProtocolState.splicePoint setup.program r p w))
    {control : (application setup timeouts leaks).Control}
    (prior : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    (isPrefix : TracePrefix prior trace) (different : r ≠ who) :
    forcedAgent (timeouts := timeouts) (bounds.onePacketMenu timeouts leaks)
      (initialDistribution setup)
      horizon scheduler
      r ((application setup timeouts leaks).observe r (some control)) := by
  have publicAgree := publicCellsAgree_of_observe sameView
  have shape := ProtocolState.sameShape_of_observe_eq who setup.program p w sameView
  let q := ProtocolState.splicePoint setup.program r p w
  have publicAgreeQ : PublicCellsAgree setup p q := publicCellsAgree_splicePoint publicAgree
  have succeedQ : CommitmentCellsSucceed setup p q := succeed
  let swap := HiddenSwap.ofPairs (betweenPairs publicAgreeQ succeedQ)
    (betweenHandlePairs setup p q current.execution.application.accepted)
  have failures : ∀ event, swap.values.ExpiryFixed event :=
    EventGraph.ValueSwap.ofPairs_expiryFixed (betweenPairs publicAgreeQ succeedQ)
  -- The swap toward the splice is guarded at the end of the history.
  have drawnP : ∃ initial ∈ setup.initialDistribution.support, InitialCellsAt initial p := by
    obtain ⟨initial, member, _, point, pointEq, found⟩ := decoded_initialCellsAt (timeouts :=
      timeouts) trace current rfl
    rw [decodedP, Option.some.injEq] at pointEq
    subst pointEq
    exact ⟨initial, member, found⟩
  have drawn : ∃ initial ∈ setup.initialDistribution.support, InitialCellsAt initial q := by
    cases priors with
    | independent _ independent observable =>
      exact drawn_splicePoint independent observable publicAgree drawnP
        (exists_initialCellsAt second.trace secondState)
    | singleOpportunity players _ =>
      obtain ⟨initial, member, cells⟩ := drawnP
      exact ⟨initial, member, initialCellsAt_splicePoint_of_two_players players different
        sameView cells⟩
  have staticP := decodedPoint_staticAt decodedP
  have guarded : SwapGuardState setup timeouts swap (swapAllowed swap) (some current) :=
    swapGuardState_of_agree (timeouts := timeouts) drawn trace decodedP
      (fun event active owner payload binding checks outputEq codeEq view =>
        cell?_splicePoint_eq_of_agree (bindingCellsAgree_of_decoded (timeouts := timeouts) (event :=
          event)
          (owner := owner) (payload := payload) (binding := binding) (checks := checks)
          (outputEq := outputEq) (codeEq := codeEq) wellFormed secondState who sameView trace
          decodedP staticW readyOwn active view)) rfl
  have bounded := bounded_betweenHandlePairs (p := p) (q := q)
    (betweenPairs publicAgreeQ succeedQ) current.execution.application.accepted covered
  have fixes : swap.Fixes r :=
    fixes_between_of_visible (fun name _ visible => cell?_splicePoint_of_visible publicAgree name
      visible) (fun _ _ accepted => accepted_owner_of_trace (timeouts := timeouts) trace accepted)
  -- The image of the end of the history is forced for `r`.
  have forcedEnd : ForcedState setup timeouts leaks r (some (swap.control
    current)) := by
    refine (forcedState_iff_decodedPoint (timeouts := timeouts) _).mpr ⟨_, ?_,
      forcedPoint_splice shape (by
        have status := congrArg (ProtocolView.defaulted who setup.program) sameView
        simpa only [ProtocolState.defaulted_observe] using status) staticP staticW
        (intended_of_history wellFormed second.trace w secondState) (Ne.symm different)⟩
    change decodedPoint setup (current.execution.application.config.swap
      (EventGraph.ValueSwap.ofPairs (betweenPairs publicAgreeQ succeedQ))) = _
    rw [decodedPoint_betweenPairs, decodedP, Option.map_some]
  -- So is the image of the prefix, which carries `r`'s information there.
  have guardedPrior := swapGuardState_of_tracePrefix (timeouts := timeouts) swap
    (initialClosed_swapAllowed swap) bounded failures
    isPrefix guarded
  have forcedPrior := forcedState_image_of_tracePrefix (timeouts := timeouts) swap
    (initialClosed_swapAllowed swap)
    bounded failures r prior isPrefix guarded forcedEnd
  let symmetry := onePacketSwapSymmetry (timeouts := timeouts) bounds
    (initialDistribution setup) horizon
    scheduler swap
    (initialClosed_swapAllowed swap) bounded failures
  refine ⟨⟨_, symmetry.mapTrace prior guardedPrior⟩, ?_, forcedPrior⟩
  change (onePacketInformation setup timeouts leaks bounds horizon scheduler).infoOf r
    (symmetry.mapTrace prior guardedPrior) = _
  rw [onePacket_infoOf]
  exact observe_swap_of_fixes (timeouts := timeouts) swap (initialClosed_swapAllowed swap) bounded
    failures fixes prior
    guardedPrior

end Native

end Vegas
