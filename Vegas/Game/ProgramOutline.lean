module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.IntendedPreservation
public import Vegas.Game.ProgramExits

@[expose] public section

/-! # What matters of a play of a program

If nobody may omit an action, then everything matters. If players may, then what a player kept
does not matter after it has left. The second case needs an initial state that is known, because
otherwise a player that leaves may take information with it that others have a part of. The type
`Vegas.ProgramOutline` has both cases, so that what follows can be proved for both at once.

A step of a program is one in which nobody leaves (`Vegas.ProgramOutline.Moves`), or the player who
acts omits its action and leaves (`Vegas.ProgramOutline.left`).
-/

noncomputable section

namespace Vegas

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Protocol.InformationModel
  GameTheory.Math.Probability SourceProgram

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)} {omits : Bool}

/-- A program with what matters of its plays, if players may omit actions or may not. -/
inductive ProgramOutline (setup : Setup (Player := Player) (L := L)) : Bool → Type
  | whole (wellFormed : setup.WellFormed) : ProgramOutline setup false
  | exits {initial : State L setup.context} (certain : setup.initialDistribution = PMF.pure initial)
      (finite : setup.program.FiniteBindingTypes) (wellFormed : setup.WellFormed) :
      ProgramOutline setup true

namespace ProgramOutline

def outline : ProgramOutline setup omits → Outline (setup.offeredModel omits)
  | .whole _ => .complete _
  | .exits certain finite wellFormed => (setup.exits certain finite wellFormed).outline

/-- The choice with which a player leaves, if the program offers one. -/
def omission : ProgramOutline setup omits → ∀ who (info : (setup.offeredModel omits).InfoState who),
    Option ((setup.offeredModel omits).Choice who info)
  | .whole _, _, _ => none
  | .exits .., who, info => some (Setup.omission who info)

open Classical in
/-- The history after the player who acts omits its action, and so leaves. -/
def left : ProgramOutline setup omits → (setup.offeredProtocol omits).History →
    (setup.offeredProtocol omits).History
  | .whole _, x => x
  | .exits certain finite wellFormed, x =>
      if acting : ∃ who, (setup.offeredProtocol true).active x.state who then
        (setup.exits certain finite wellFormed).left acting.choose x
      else x

variable (O : ProgramOutline setup omits)

include O in
theorem wellFormed : setup.WellFormed := by
  cases O <;> assumption

include O in
/-- **Every player that has not failed can open what it committed.** -/
theorem sound {x : (setup.offeredProtocol omits).History} {point : ProtocolState setup.program}
    (here : x.state = some point) : ProtocolState.Sound setup.program point := by
  obtain ⟨_, trace⟩ := x
  subst here
  cases O with
  | whole wellFormed =>
      exact fun who _ => ProtocolState.intendedFor_of_intended who _ _
        (setup.intended_of_history wellFormed trace point rfl)
  | exits _ _ wellFormed => exact Setup.sound_of_trace wellFormed trace

include O in
/-- If players may not omit actions, then nobody fails. -/
theorem defaulted_eq_empty (never : omits = false) {x : (setup.offeredProtocol omits).History}
    {point : ProtocolState setup.program} (here : x.state = some point) :
    ProtocolState.defaulted setup.program point = ∅ := by
  obtain ⟨_, trace⟩ := x
  subst here
  cases O with
  | exits => cases never
  | whole wellFormed =>
      exact Finset.eq_empty_of_forall_notMem fun who =>
        ProtocolState.not_excluded_of_intended who _ _
          (setup.intended_of_history wellFormed trace point rfl)

/-- The turns that do not matter are those of players who have failed. -/
theorem skips_iff {x : (setup.offeredProtocol omits).History} :
    O.outline.skips x ↔ Setup.Skips (setup.shown x.state) := by
  cases O with
  | exits => exact Iff.rfl
  | whole wellFormed =>
      refine iff_of_false id fun skips => ?_
      cases here : x.state with
      | none => rw [here] at skips; exact skips
      | some point =>
          rw [here] at skips
          obtain ⟨who, gone⟩ := PublicState.Skips.exists_failed skips
          rw [ProtocolState.defaulted_shown,
            (ProgramOutline.whole wellFormed).defaulted_eq_empty rfl here] at gone
          exact Finset.notMem_empty who gone

/-- As long as nobody has failed, every turn matters. -/
theorem rests_of_clear {x : (setup.offeredProtocol omits).History}
    {point : ProtocolState setup.program} (here : x.state = some point)
    (clear : ProtocolState.defaulted setup.program point = ∅) : ¬ O.outline.skips x := by
  rw [O.skips_iff, here]
  intro skips
  obtain ⟨who, gone⟩ := PublicState.Skips.exists_failed skips
  rw [ProtocolState.defaulted_shown, clear] at gone
  exact Finset.notMem_empty who gone

theorem shown_congr {x y : (setup.offeredProtocol omits).History}
    (same : O.outline.spot x = O.outline.spot y) : setup.shown x.state = setup.shown y.state := by
  cases O with
  | whole => exact congrArg (fun x : History _ => setup.shown x.state) same
  | exits => exact ((RecordForm.Exits.spot_eq_iff _).mp same).1

/-- If players may not omit actions, then everything matters. -/
theorem eq_of_spot (O : ProgramOutline setup false) {x y : setup.intendedProtocol.History}
    (same : O.outline.spot x = O.outline.spot y) : x = y := by
  cases O
  exact same

/-- **What matters of a play has its result.** -/
theorem parameterOutcome_congr {Parameter : Type} (parameter : State L setup.context → Parameter)
    {x y : (setup.offeredProtocol omits).History} (same : O.outline.spot x = O.outline.spot y) :
    (setup.protocolReadout x.state).map (setup.parameterOutcome parameter) =
      (setup.protocolReadout y.state).map (setup.parameterOutcome parameter) := by
  cases O with
  | whole => exact congrArg (fun x : setup.intendedProtocol.History =>
      (setup.protocolReadout x.state).map (setup.parameterOutcome parameter)) same
  | exits certain =>
      exact Setup.parameterOutcome_congr certain parameter
        ((RecordForm.Exits.spot_eq_iff _).mp same).1

/-- Whoever is still there cannot tell histories apart that differ only in what does not matter. -/
theorem observe_congr {x y : (setup.offeredProtocol omits).History}
    (same : O.outline.spot x = O.outline.spot y) {who : Player}
    (inside : who ∉ Setup.out (setup.shown x.state)) :
    setup.protocolObserve who x.state = setup.protocolObserve who y.state := by
  cases O with
  | whole => exact congrArg (fun x : History _ => setup.protocolObserve who x.state) same
  | exits certain finite wellFormed =>
      obtain ⟨shown, keeps⟩ := (RecordForm.Exits.spot_eq_iff _).mp same
      rw [← setup.offered_info who x.trace, ← setup.offered_info who y.trace]
      exact (setup.offeredForm certain finite).info_iff.mpr ⟨shown, keeps who inside⟩

include O in
/-- Only a player who omits its action fails. -/
theorem failed_step {x : (setup.offeredProtocol omits).History}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.offeredProtocol omits).Legal x.state joint) {target : setup.ProtocolState}
    (reached : target ∈ ((setup.offeredProtocol omits).step x.state ⟨joint, legal⟩).support)
    {who : Player} (gone : who ∈ Setup.out (setup.shown target)) :
    who ∈ Setup.out (setup.shown x.state) ∨
      ∃ action, joint who = some action ∧ action.sent = none := by
  cases O with
  | exits _ _ wellFormed => exact (Setup.failed_step wellFormed legal reached who).mp gone
  | whole wellFormed =>
      cases target with
      | none => exact gone.elim
      | some point =>
          rw [Setup.mem_out] at gone
          exact (ProtocolState.not_excluded_of_intended who _ point (setup.intended_of_history
            wellFormed (x.extend legal reached).trace point rfl) gone).elim

theorem out_settle (x : (setup.offeredProtocol omits).History) :
    Setup.out (setup.shown (O.outline.settle x).state) = Setup.out (setup.shown x.state) := by
  cases O with
  | whole =>
      exact congrArg (fun x : setup.intendedProtocol.History => Setup.out (setup.shown x.state))
        (Outline.complete_settle _ x)
  | exits certain finite wellFormed =>
      exact RecordForm.Exits.out_settle (setup.exits certain finite wellFormed) x

theorem rests_settle (x : (setup.offeredProtocol omits).History) :
    ¬ O.outline.skips (O.outline.settle x) :=
  Outline.rests_settle (setup.offered_bounded omits).wellFoundedHistories x

/-- After a step that matters, the next step matters. -/
theorem rests_of_onward {x y : (setup.offeredProtocol omits).History}
    (onward : O.outline.Onward x y) : ¬ O.outline.skips y := by
  obtain ⟨first, _, _, rfl⟩ := onward
  exact O.rests_settle first

/-- The program goes from `x` to `y` by one step that matters, and nobody leaves. -/
def Moves (x y : (setup.offeredProtocol omits).History) : Prop :=
  O.outline.Onward x y ∧ Setup.out (setup.shown y.state) ⊆ Setup.out (setup.shown x.state)

/-- Nobody leaves at a step in which nobody moves. -/
theorem moves_of_chance {x y : (setup.offeredProtocol omits).History}
    (idle : (setup.offeredProtocol omits).IsChance x.state) (onward : O.outline.Onward x y) :
    O.Moves x y := by
  refine ⟨onward, ?_⟩
  obtain ⟨first, moved, rfl, rfl⟩ := onward
  rw [O.out_settle]
  obtain ⟨joint, legal, target, reached, here⟩ := History.exists_extend moved rfl
  intro who gone
  rw [congrArg (fun y : (setup.offeredProtocol omits).History => setup.shown y.state) here] at gone
  refine (O.failed_step legal reached gone).resolve_right fun ⟨action, chosen, _⟩ => ?_
  cases chosen.symm.trans (((setup.offeredProtocol omits).legalOption_of_legal legal
    who).eq_none_of_inactive _ (idle.2 who))

open Classical in
/-- The history before the last step that matters, if nobody left in it. -/
def before (y : (setup.offeredProtocol omits).History) : (setup.offeredProtocol omits).History :=
  if moved : ∃ x, ¬ O.outline.skips x ∧ O.Moves x y then moved.choose else y

theorem before_eq {x y : (setup.offeredProtocol omits).History} (rests : ¬ O.outline.skips x)
    (moves : O.Moves x y) : O.before y = x := by
  have moved : ∃ x, ¬ O.outline.skips x ∧ O.Moves x y := ⟨x, rests, moves⟩
  unfold before
  rw [dite_eq_left moved]
  exact Outline.Onward.unique moved.choose_spec.1 rests moved.choose_spec.2.1 moves.1

/-- If players may not omit actions, then no choice is an omission. -/
theorem omission_eq_none (never : omits = false) (who : Player)
    (info : (setup.offeredModel omits).InfoState who) : O.omission who info = none := by
  cases O with
  | exits => cases never
  | whole => rfl

/-- At its turn, a player leaves with exactly the choices that do nothing. -/
theorem omission_iff {x : (setup.offeredProtocol omits).History} {who : Player}
    (acts : (setup.offeredProtocol omits).active x.state who)
    {info : (setup.offeredModel omits).InfoState who}
    (seen : (setup.offeredModel omits).infoOf who x.trace = info)
    (choice : (setup.offeredModel omits).Choice who info) :
    O.omission who info = some choice ↔ ∃ action, choice.1 = some action ∧ action.sent = none := by
  subst seen
  cases O with
  | whole wellFormed =>
      refine iff_of_false nofun ?_
      rintro ⟨action, chosen, fails⟩
      have offered := choice.2
      rw [chosen, setup.offered_info] at offered
      obtain ⟨state, trace⟩ := x
      cases state with
      | none => exact acts
      | some point => exact ProtocolView.sent_of_intendedAvailable _ _ offered.2 fails
  | exits certain finite wellFormed =>
      constructor
      · intro same
        obtain ⟨action, _, chosen⟩ := Setup.choice_of_active acts (Setup.omission who _)
        cases Option.some.inj same
        exact ⟨action, chosen, Setup.omission_sent chosen⟩
      · rintro ⟨action, chosen, fails⟩
        obtain ⟨y, law, legal, reached⟩ := Setup.follow_turn acts choice
        refine congrArg some (((setup.exits certain finite wellFormed).leaves_iff acts
          (law ▸ (PMF.mem_support_pure_iff y y).mpr rfl)).mp ?_).symm
        exact (Setup.failed_step wellFormed legal reached who).mpr (.inr ⟨action,
          ((setup.offeredProtocol true).singletonJoint_self who _).trans chosen, fails⟩)

theorem left_eq {initial : State L setup.context}
    {certain : setup.initialDistribution = PMF.pure initial}
    {finite : setup.program.FiniteBindingTypes} {wellFormed : setup.WellFormed}
    {x : (setup.offeredProtocol true).History} {who : Player}
    (acts : (setup.offeredProtocol true).active x.state who) :
    (ProgramOutline.exits certain finite wellFormed).left x =
      (setup.exits certain finite wellFormed).left who x := by
  have acting : ∃ who, (setup.offeredProtocol true).active x.state who := ⟨who, acts⟩
  exact (dite_eq_left acting).trans (congrArg (RecordForm.Exits.left _ · x)
    (setup.protocol_singleMover (.values setup.program) _ acting.choose_spec acts))

/-- If players may omit actions, then whoever acts can leave. -/
theorem left_spec (may : omits = true) {x : (setup.offeredProtocol omits).History} {who : Player}
    (acts : (setup.offeredProtocol omits).active x.state who) :
    ∃ choice, O.omission who ((setup.offeredModel omits).infoOf who x.trace) = some choice ∧
      (∃ action, choice.1 = some action ∧ action.sent = none) ∧
        O.outline.advance x ((setup.offeredProtocol omits).singletonJoint who choice.1) =
          PMF.pure (O.left x) := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      obtain ⟨action, _, chosen⟩ := Setup.choice_of_active acts (Setup.omission who _)
      refine ⟨_, rfl, ⟨action, chosen, Setup.omission_sent chosen⟩, ?_⟩
      rw [left_eq acts]
      exact RecordForm.Exits.advance_omission (X := setup.exits certain finite wellFormed) acts

theorem mem_out_left (may : omits = true) {x : (setup.offeredProtocol omits).History}
    {who : Player} (acts : (setup.offeredProtocol omits).active x.state who) :
    who ∈ Setup.out (setup.shown (O.left x).state) := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      rw [left_eq acts]
      exact RecordForm.Exits.mem_out_left (X := setup.exits certain finite wellFormed) acts

include O in
/-- Nobody comes back. -/
theorem out_of_reachesWithin {n : Nat} {x y : (setup.offeredProtocol omits).History}
    (reaches : (setup.offeredProtocol omits).ReachesWithin n x y) :
    Setup.out (setup.shown x.state) ⊆ Setup.out (setup.shown y.state) := by
  induction reaches with
  | refl => exact subset_rfl
  | @step _ start _ _ legal _ reached _ ih =>
      refine Set.Subset.trans ?_ ih
      cases O with
      | exits certain finite wellFormed =>
          exact (setup.exits certain finite wellFormed).out_prior (start.extend legal reached)
      | whole wellFormed =>
          intro who gone
          cases here : start.state with
          | none => rw [here] at gone; exact gone.elim
          | some point =>
              rw [here, Setup.mem_out,
                (ProgramOutline.whole wellFormed).defaulted_eq_empty rfl here] at gone
              exact (Finset.notMem_empty who gone).elim

/-- To leave is a step that matters. -/
theorem onward_left (may : omits = true) {x : (setup.offeredProtocol omits).History} {who : Player}
    (acts : (setup.offeredProtocol omits).active x.state who) : O.outline.Onward x (O.left x) := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      rw [left_eq acts]
      exact RecordForm.Exits.onward_left (X := setup.exits certain finite wellFormed) acts

/-- What matters after the player who acts left depends on what mattered before. This is so even if
it is known only for histories after another step, in which nobody left. -/
theorem spot_left (may : omits = true) {x y x' y' : (setup.offeredProtocol omits).History}
    {who : Player} (acts : (setup.offeredProtocol omits).active x.state who)
    (shows : setup.shown x.state = setup.shown y.state) (first : x' = x ∨ O.Moves x x')
    (second : y' = y ∨ O.Moves y y') (same : O.outline.spot x' = O.outline.spot y') :
    O.outline.spot (O.left x) = O.outline.spot (O.left y) := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      let X := setup.exits certain finite wellFormed
      have acts' := Setup.active_shown (admission := .values setup.program) shows acts
      rw [left_eq acts, left_eq acts']
      refine (RecordForm.Exits.spot_left_iff (X := X) shows acts).mpr fun i inside => ?_
      have other : i ≠ who := fun equal =>
        inside (equal.symm ▸ RecordForm.Exits.mem_out_left (X := X) acts)
      have before : i ∉ Setup.out (setup.shown x.state) := fun gone => inside <| by
        obtain ⟨first, _, prior, settles⟩ := RecordForm.Exits.onward_left (X := X) acts
        rw [← settles, X.out_settle]
        exact X.out_prior first (prior.symm ▸ gone)
      have keeps {a b : (setup.offeredProtocol true).History}
          (idle : ¬ (setup.offeredProtocol true).active a.state i)
          (moved : b = a ∨ (ProgramOutline.exits certain finite wellFormed).Moves a b) :
          setup.ownHistory i b.state = setup.ownHistory i a.state := by
        rcases moved with rfl | ⟨⟨first, _, rfl, rfl⟩, _⟩
        · rfl
        · exact (X.kept_settle i first).trans
            ((setup.offeredForm certain finite).kept_prior idle)
      have alone {state} (acts : (setup.offeredProtocol true).active state who) :
          ¬ (setup.offeredProtocol true).active state i := fun moves =>
        other (setup.protocol_singleMover (.values setup.program) _ moves acts)
      refine (keeps (alone acts) first).symm.trans (Eq.trans ?_ (keeps (alone acts') second))
      refine (X.spot_eq_iff.mp same).2 i fun gone => before ?_
      rcases first with rfl | ⟨_, stays⟩
      · exact gone
      · exact stays gone

/-- Whoever can stay can also stay where it knows the same. -/
theorem exists_moves (may : omits = true) {x y z : (setup.offeredProtocol omits).History}
    {who : Player} (acts : (setup.offeredProtocol omits).active x.state who)
    (same : setup.protocolObserve who z.state = setup.protocolObserve who x.state)
    (moves : O.Moves x y) : ∃ y', O.Moves z y' := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      have acts' : (setup.offeredProtocol true).active z.state who := by
        cases here : x.state with
        | none => rw [here] at acts; exact acts.elim
        | some p =>
            cases there : z.state with
            | none => rw [here, there] at same; cases same
            | some q =>
                rw [here] at acts same
                rw [there] at same
                exact (congrArg (ProtocolView.actor who setup.program)
                  (Option.some.inj same)).trans acts
      obtain ⟨⟨first, moved, rfl, settles⟩, stays⟩ := moves
      obtain ⟨joint, legal, target, reached, here⟩ := History.exists_extend moved rfl
      have info : (setup.offeredModel true).infoOf who z.trace =
          (setup.offeredModel true).infoOf who first.prior.trace :=
        (setup.offered_info who z.trace).trans
          (same.trans (setup.offered_info who first.prior.trace).symm)
      obtain ⟨y', law, legal', reached'⟩ := Setup.follow_turn acts' ⟨joint who, info ▸
        ((setup.offeredModel true).menu_adequate who _ _).mpr
          ((setup.offeredProtocol true).legalOption_of_legal legal who)⟩
      refine ⟨_, Outline.onward_of_mem_advance legal' ((PMF.mem_support_map_iff _ _ _).mpr
        ⟨y', law ▸ (PMF.mem_support_pure_iff y' y').mpr rfl, rfl⟩), fun i gone => ?_⟩
      rw [out_settle] at gone
      refine ((Setup.failed_step wellFormed legal' reached' i).mp gone).resolve_right ?_
      rintro ⟨action, chosen, fails⟩
      by_cases own : i = who
      · subst own
        rw [(setup.offeredProtocol true).singletonJoint_self] at chosen
        refine Setup.not_mem_out acts (stays ?_)
        rw [← settles, out_settle, here]
        exact (Setup.failed_step wellFormed legal reached i).mpr (.inr ⟨action, chosen, fails⟩)
      · rw [(setup.offeredProtocol true).singletonJoint_of_ne who _ own] at chosen
        cases chosen

/-- **If a history shows the same as one in which a player has just left**, then the player has just
left in it too, for all that matters, and may have known the same before. -/
theorem exists_left (may : omits = true) {x y : (setup.offeredProtocol omits).History}
    {who : Player} (acts : (setup.offeredProtocol omits).active x.state who)
    (same : setup.shown y.state = setup.shown (O.left x).state) :
    ∃ z, setup.shown z.state = setup.shown x.state ∧
      setup.protocolObserve who z.state = setup.protocolObserve who x.state ∧
        O.outline.spot (O.left z) = O.outline.spot y := by
  cases O with
  | whole => cases may
  | exits certain finite wellFormed =>
      let X := setup.exits certain finite wellFormed
      rw [left_eq acts] at same
      obtain ⟨_, shows, rfl⟩ := RecordForm.Exits.exists_left (X := X)
        (setup.offered_bounded true).wellFoundedHistories acts same
      obtain ⟨z, shows', keeps, spot⟩ := RecordForm.Exits.exists_exchange (X := X) acts shows
      refine ⟨z, shows', ?_, ?_⟩
      · rw [← setup.offered_info who z.trace, ← setup.offered_info who x.trace]
        exact (setup.offeredForm certain finite).info_iff.mpr ⟨shows', keeps⟩
      · rw [left_eq (Setup.active_shown (admission := .values setup.program) shows'.symm acts)]
        exact spot

end ProgramOutline

end Vegas
