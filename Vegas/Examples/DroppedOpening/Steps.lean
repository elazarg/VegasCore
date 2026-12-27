module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.DroppedOpening.Program
public import Vegas.Examples.LateOpeningLedger.ReceiptAncestry
public import Vegas.Game.OnePacket.Delivery.Automatic
public import Vegas.Game.OnePacket.Delivery.Knowledge
public import Vegas.Game.OnePacket.Delivery.Lost

@[expose] public section

/-! # Steps of the ledger game

In the game in which every player sends at most one packet for every event, the scheduler's program
fixes who acts at which step (`Vegas.Examples.DroppedOpening.last_round`,
`Vegas.Examples.DroppedOpening.last_answer`). A history stands at a history of the program
(`Vegas.Examples.DroppedOpening.Placed`) as long as everybody has followed the rules. Scheduler
rounds and silence keep it there.
-/

noncomputable section

namespace Vegas.Examples.DroppedOpening

open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory GameTheory.Protocol
  GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability LateOpeningRuntimeSource
  LateOpeningLedger

/-- The game in which a player sends one packet for every event. -/
abbrev ledger (q : Chance) :=
  onePacketProtocol setup deadlines leaks bounds horizon (scheduler q)

/-- What the players know in this game. -/
abbrev ledgerInformation (q : Chance) :=
  onePacketInformation setup deadlines leaks bounds horizon (scheduler q)

variable {q : Chance} {h : (ledger q).History} {control : app.Control}

theorem budget (ends : Ends h control) :
    control.remaining + control.execution.environmentRecall.length = 26 :=
  command_budget q control ends.rawTrace

/-- At the start the scheduler has done nothing. -/
theorem prior_state_ne_none (ends : Ends h control)
    (begun : control.execution.environmentRecall ≠ []) : h.prior.state ≠ none := by
  obtain ⟨state, trace⟩ := h
  cases trace with
  | start => cases ends.current
  | @extend before _ prior joint legal reached =>
      rintro (rfl : before = none)
      obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
      cases Option.some.inj (same.trans ends.current)
      exact begun rfl

/-- **The last step** was a scheduler round, or the answer of a player that was activated. -/
theorem last_step (ends : Ends h control) (begun : h.prior.state ≠ none) :
    h ≠ (ledger q).initHistory ∧ ∃ before, Ends h.prior before ∧
      ((before.remaining = control.remaining + 1 ∧ before.actor = none ∧
          ∃ round ∈ (command q before.execution.environmentRecall.length
            (before.execution.observeEnvironment app)).support,
            control.execution ∈ (before.execution.environmentStep app round).support ∧
              control.actor = round.actor? app) ∨
        ∃ who, before.actor = some who ∧ ∃ action ∈ bounds.onePacketActions deadlines leaks who
          (before.execution.logs who) (before.execution.observe app who),
            control = answered setup deadlines leaks before who action) := by
  obtain ⟨state, trace⟩ := h
  cases trace with
  | start => cases ends.current
  | @extend before _ prior joint legal reached =>
      have moved := History.extend_ne_initHistory ⟨_, prior⟩ legal reached
      refine ⟨moved, ?_⟩
      cases before with
      | none => exact (begun rfl).elim
      | some before =>
          have there : Ends (⟨_, prior⟩ : (ledger q).History) before := ⟨rfl⟩
          refine ⟨before, there, ?_⟩
          rcases there.later_cases moved rfl with ⟨who, action, acting, member, state⟩ |
            ⟨remaining, execution, _, _, rfl, _, _⟩
          · exact .inr ⟨who, acting, action, member,
              Option.some.inj (ends.current.symm.trans state)⟩
          · obtain ⟨round, chosen, reached⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
            obtain ⟨next, stepped, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            cases Option.some.inj (same.trans ends.current)
            exact .inl ⟨rfl, rfl, round, chosen, stepped, rfl⟩

variable {n k : Nat} {actor : Option Player} {e : app.Execution}

/-- Outside the slots in which a player answers, the last step was a scheduler round. -/
theorem last_round (ends : Ends h ⟨n, actor, e⟩) (slot : e.environmentRecall.length = k + 1)
    (quiet : actor ≠ none ∨ k + 1 ∈ ({2, 3, 6, 7, 9, 10, 11} : Finset Nat)) :
    h ≠ (ledger q).initHistory ∧ ∃ before, Ends h.prior ⟨n + 1, none, before⟩ ∧
      before.environmentRecall.length = k ∧ ∃ round ∈ (command q k
        (before.observeEnvironment app)).support, e ∈ (before.environmentStep app round).support ∧
          actor = round.actor? app := by
  obtain ⟨moved, ⟨remaining, turn, before⟩, there, step⟩ := last_step ends
    (prior_state_ne_none ends (List.ne_nil_of_length_eq_add_one slot))
  refine ⟨moved, ?_⟩
  rcases step with ⟨rfl, rfl, round, chosen, stepped, acts⟩ | ⟨who, acting, action, _, same⟩
  · have length := congrArg List.length (environmentRecall_step before e round stepped)
    rw [List.length_append, slot] at length
    obtain rfl : before.environmentRecall.length = k := Nat.succ.inj length.symm
    exact ⟨before, there, rfl, round, chosen, stepped, acts⟩
  · obtain rfl : turn = some who := acting
    cases same
    have quiet := quiet.resolve_left (· rfl)
    have active := active_cursor q _ there.rawTrace who rfl
    change before.environmentRecall.length = k + 1 at slot
    simp only [Finset.mem_insert, Finset.mem_singleton] at quiet
    unfold DecisionSlot at active
    simp only [Finset.mem_insert, Finset.mem_singleton] at active
    omega

/-- In a slot in which a player answers, the last step was its answer. -/
theorem last_answer (ends : Ends h ⟨n, none, e⟩) (who : Player)
    (slot : (who = alice ∧ e.environmentRecall.length ∈ ({1, 4, 8} : Finset Nat)) ∨
      (who = bob ∧ e.environmentRecall.length = 5)) :
    h ≠ (ledger q).initHistory ∧ ∃ before, Ends h.prior ⟨n, some who, before⟩ ∧
      ∃ action ∈ bounds.onePacketActions deadlines leaks who (before.logs who)
        (before.observe app who), e = before.respond app who action := by
  obtain ⟨k, length⟩ : ∃ k, e.environmentRecall.length = k + 1 :=
    Nat.exists_eq_add_one.mpr (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at slot
      omega)
  obtain ⟨moved, ⟨remaining, turn, before⟩, there, step⟩ := last_step ends
    (prior_state_ne_none ends (List.ne_nil_of_length_eq_add_one length))
  refine ⟨moved, ?_⟩
  rcases step with ⟨rfl, rfl, round, chosen, stepped, acts⟩ | ⟨other, acting, action, member, same⟩
  · exfalso
    have length' := congrArg List.length (environmentRecall_step before e round stepped)
    rw [List.length_append, length] at length'
    have at_ : before.environmentRecall.length = k := Nat.succ.inj length'.symm
    change round ∈ (command q before.environmentRecall.length _).support at chosen
    rw [at_] at chosen
    simp only [Finset.mem_insert, Finset.mem_singleton] at slot
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 3 ∨ k = 7 ∨ k = 4 := by omega
    all_goals
      cases (PMF.mem_support_pure_iff _ _).mp chosen
      cases acts
  · obtain rfl : turn = some other := acting
    cases same
    have active := active_cursor q _ there.rawTrace other rfl
    unfold DecisionSlot at active
    replace slot : (who = alice ∧ before.environmentRecall.length ∈ ({1, 4, 8} : Finset Nat)) ∨
      (who = bob ∧ before.environmentRecall.length = 5) := slot
    simp only [Finset.mem_insert, Finset.mem_singleton] at active slot
    obtain rfl : other = who := by
      rcases active with ⟨rfl, at_⟩ | ⟨rfl, at_⟩ <;> rcases slot with ⟨rfl, at'⟩ | ⟨rfl, at'⟩ <;>
        first | rfl | (exfalso; omega)
    exact ⟨before, there, action, member, rfl⟩

theorem bounds_cover : bounds.CoversOutputValues := by
  have bits (b : Bool) : (⟨.bool, b⟩ : Raw simpleExpr) ∈ bounds.values :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨b, Finset.mem_univ _, rfl⟩))
  have answers (a : Answer) : (⟨.range 0 5, a⟩ : Raw simpleExpr) ∈ bounds.values :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨a.val.toNat, by
      have := a.property.1; have := a.property.2; omega⟩, Finset.mem_univ _, by
      congr 1
      exact Subtype.ext (by change (a.val.toNat : Int) = a.val; have := a.property.1; omega)⟩)
  intro event
  change Fin 3 at event
  fin_cases event
  · exact bits
  · exact answers
  · exact answers

/-! ## Where a history stands -/

/-- What matters of the program if players may leave. -/
abbrev leaving : ProgramOutline setup true :=
  .exits independentInputs finiteBindingTypes wellFormed

/-- The history stands at a history of the program: so far everybody has followed the rules. -/
def Placed (h : (ledger q).History) : Prop := ∃ x d, place leaving h = some (x, d)

/-- A scheduler round does not take a history off the program. -/
theorem placed_of_round (moved : h ≠ (ledger q).initHistory)
    (ends : Ends h.prior ⟨n + 1, none, e⟩) (before : Placed h.prior) : Placed h := by
  obtain ⟨y, d, placed⟩ := before
  obtain ⟨_, x, point, stands⟩ := place_eq_some ends.current placed
  have there := stands.place_later moved rfl
  rcases stands.later_cases moved rfl with ⟨_, _, acting, _⟩ | ⟨_, _, _, _, same, reached, state⟩
  · cases acting
  · cases same
    rw [state] at there
    cases found : place leaving h with
    | some place => exact ⟨place.1, place.2, found⟩
    | none => cases (stands.disqualified_of_lost reached (there.symm.trans found)).1

/-- Nor does silence. -/
theorem placed_of_silence {who : Player} (moved : h ≠ (ledger q).initHistory)
    (ends : Ends h.prior control)
    (state : h.state = some (answered setup deadlines leaks control who ⟨none⟩))
    (before : Placed h.prior) : Placed h := by
  obtain ⟨y, d, placed⟩ := before
  obtain ⟨_, x, point, stands⟩ := place_eq_some ends.current placed
  have there := stands.place_later moved rfl
  rw [state, stands.silent rfl] at there
  exact ⟨_, _, there⟩

/-- Before the first step a history stands at the start of the program. -/
private theorem placed_of_start (before : h.state = none) :
    place leaving h = some ((setup.offeredProtocol true).initHistory, ⟨none, none⟩) := by
  obtain ⟨_, trace⟩ := h
  cases trace with
  | start => exact stand_none
  | @extend source _ prior joint legal reached =>
      cases source with
      | none =>
          obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases same.trans before
      | some control =>
          have there : Ends (⟨_, prior⟩ : (ledger q).History) control := ⟨rfl⟩
          rcases there.later_cases (History.extend_ne_initHistory ⟨_, prior⟩ legal reached) rfl with
            ⟨_, _, _, _, state⟩ | ⟨_, _, _, _, _, _, state⟩ <;> cases before.symm.trans state

/-- **Before anybody has sent a packet, a history stands at a history of the program.** -/
theorem placed_of_empty (ends : Ends h control) (empty : control.execution.network.inputs = []) :
    Placed h := by
  induction long : h.trace.length generalizing h control with
  | zero =>
      obtain ⟨_, trace⟩ := h
      cases trace with
      | start => cases ends.current
      | extend => cases long
  | succ length ih =>
      obtain ⟨target, trace⟩ := h
      cases trace with
      | start => cases long
      | @extend before _ prior joint legal reached =>
          have moved := History.extend_ne_initHistory ⟨_, prior⟩ legal reached
          have shorter : prior.length = length := Nat.succ.inj long
          cases before with
          | none =>
              have still : joint = (ledger q).noop := funext fun who => by
                have idle := legal.2 who
                cases chosen : joint who with
                | none => rfl
                | some action =>
                    rw [chosen] at idle
                    cases idle.1
              subst still
              have law := follow_start (O := leaving) (h := (⟨none, prior⟩ : (ledger q).History))
                (placed_of_start rfl) rfl
              have member := (PMF.mem_support_map_iff (place leaving) _ _).mpr
                ⟨_, (History.mem_follow_support (h := (⟨none, prior⟩ : (ledger q).History))
                  legal).mpr ⟨target, reached, rfl⟩, rfl⟩
              obtain ⟨y, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp (law ▸ member)
              exact ⟨y, _, same.symm⟩
          | some before =>
              have there : Ends (⟨_, prior⟩ : (ledger q).History) before := ⟨rfl⟩
              rcases there.later_cases moved rfl with ⟨who, action, _, _, state⟩ |
                ⟨remaining, execution, _, _, rfl, stepped, state⟩
              · cases Option.some.inj (state.symm.trans ends.current)
                obtain ⟨_ | submission⟩ := action
                · exact placed_of_silence moved there state (ih there empty shorter)
                · exact absurd empty (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
              · cases Option.some.inj (state.symm.trans ends.current)
                exact placed_of_round moved there (ih there
                  ((app.environmentStep_inputs _ _ _ stepped).symm.trans empty) shorter)

/-! ## What the contract has played -/

/-- While nothing has happened, the contract is at Alice's decision. -/
theorem decoded_drawn (bit : Bool) (label : Fin 3) :
    decodedPoint setup (initialPhysical bit label).config = drawnState bit label := by
  rw [decodedPoint_eq_of_isPrefix (rank := 0) (EventOrder.Cut.empty_isPrefix _)]
  exact decodeSourcePrefix?_zero_of_agrees program
    (ContextRefs.initial setup.context (outputLayout setup.program)) (outputRef setup.program)
    (Config.initial (sourceInitial bit label)) (initialPhysical bit label).config.store (by
      intro name cell member
      cases member with
      | here => rfl
      | there member => cases member with
        | here => rfl
        | there member => cases member)

/-- After Alice's event, the contract is at Bob's bet. -/
theorem decoded_bet (bit : Bool) (label : Fin 3) (published : Bool) :
    decodedPoint setup (postLotteryState bit label published).config =
      betState bit label published := by
  rw [decodedPoint_eq_of_isPrefix (rank := 1) (by
    refine ⟨by decide, fun event => ?_⟩
    change event ∈ ({aliceEvent} : Finset nativeGraph.EventId) ↔ _
    revert event
    decide)]
  have agreed := decodeSourcePrefix?_zero_of_agrees _
    ((ContextRefs.initial setup.context (outputLayout setup.program)).cons
      (outputRef setup.program ⟨0, by decide⟩)) (fun tail => outputRef setup.program tail.succ)
    (afterAliceConfig bit label published) (postLotteryState bit label published).config.store (by
      intro name cell member
      cases member with
      | here => cases published <;> rfl
      | there member => cases member with
        | here => cases published <;> rfl
        | there member => cases member with
          | here => cases published <;> rfl
          | there member => cases member)
  have moved := congrArg (Option.map (Sum.inr (α := Config Player simpleExpr initialCtx))) agreed
  have history : decodeHistory setup.program (postLotteryState bit label published).config.history =
      (afterAliceConfig bit label published).history := by
    cases published
    · funext who
      fin_cases who <;> rfl
    · funext who
      fin_cases who <;> rfl
  have disqualifications : (postLotteryState bit label published).config.disqualifications =
      (afterAliceConfig bit label published).disqualifications := by
    cases published <;> rfl
  rw [← history, ← disqualifications] at moved
  refine Eq.trans ?_ moved
  rfl
end Vegas.Examples.DroppedOpening
