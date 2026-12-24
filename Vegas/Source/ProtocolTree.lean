module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.SetupProtocolRecall
public import Vegas.Source.ProtocolTermination
public import GameTheory.Protocol.HistoryBackward
public import GameTheory.Protocol.HistoryPathMass

@[expose] public section

/-! # A state of the source protocol determines its history

A configuration keeps every cell, every player's own actions and the public
record of failures. The guards that are still to be checked and the published
cells depend on the program point only. The last step can therefore be read off
the state, and so can the whole history
(`Vegas.SourceProgram.Setup.protocol_state_injective`).
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The guards that are still to be checked and the published cells. -/
abbrev Standing (Γ : SourceCtx Player L) := Registry (Player := Player) (L := L) Γ × Revelations Γ

def Config.standing {Γ : SourceCtx Player L} (config : Config Player L Γ) : Standing Γ :=
  (config.registry, config.revelations)

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem Config.eq_of_standing {Γ : SourceCtx Player L} {first second : Config Player L Γ}
    (standing : first.standing = second.standing) (state : first.state = second.state)
    (history : first.history = second.history) (defaults : first.defaults = second.defaults) :
    first = second := by
  obtain ⟨state₁, registry₁, revelations₁, history₁, defaults₁⟩ := first
  obtain ⟨state₂, registry₂, revelations₂, history₂, defaults₂⟩ := second
  have registry : registry₁ = registry₂ := congrArg Prod.fst standing
  have revelations : @revelations₁ = @revelations₂ := congrArg Prod.snd standing
  change state₁ = state₂ at state
  change history₁ = history₂ at history
  change defaults₁ = defaults₂ at defaults
  subst registry revelations state history defaults
  rfl

section Successors

variable {Γ : SourceCtx Player L} {name : VarId} {payload : L.Ty} {owner : Player}

omit [DecidableEq Player] [IExpr.ResultTypes L] in
private theorem tail_eq {cell : CellTy Player L} {first second : State L Γ}
    {value value' : CellVal L cell}
    (same : (Env.cons value first : State L ((name, cell) :: Γ)) = Env.cons value' second) :
    first = second := by
  funext _ _ member
  exact congrArg (fun state : State L ((name, cell) :: Γ) => state.get (.there member)) same

omit [IExpr.ResultTypes L] [DecidableEq Player] in
private theorem sampleSuccessor_injective {first second : Config Player L Γ}
    {value value' : L.Val payload} (standing : first.standing = second.standing)
    (same : sampleSuccessor name first value = sampleSuccessor name second value') :
    first = second :=
  Config.eq_of_standing standing (tail_eq (congrArg Config.state same))
    (congrArg (fun config => config.history) same)
    (congrArg (fun config => config.defaults.back) same)

omit [IExpr.ResultTypes L] in
private theorem history_eq {defaulted : Finset Player} {first second : History Player L}
    {action action' : OwnAction Player L}
    (same : (if owner ∈ defaulted then first else
        Function.update first owner (first owner ++ [action])) =
      if owner ∈ defaulted then second else
        Function.update second owner (second owner ++ [action'])) :
    first = second ∧ (owner ∉ defaulted → action = action') := by
  by_cases inactive : owner ∈ defaulted
  · rw [ite_eq_left inactive, ite_eq_left inactive] at same
    exact ⟨same, fun active => absurd inactive active⟩
  · rw [ite_eq_right inactive, ite_eq_right inactive] at same
    have own := congrFun same owner
    rw [Function.update_self, Function.update_self] at own
    obtain ⟨before, last⟩ := List.append_inj' own rfl
    refine ⟨funext fun who => ?_, fun _ => List.singleton_inj.mp last⟩
    by_cases acts : who = owner
    · exact acts ▸ before
    · simpa only [Function.update_of_ne acts] using congrFun same who

omit [IExpr.ResultTypes L] in
private theorem commitSuccessor_injective {guard : SourceGuard L Γ owner name payload}
    {first second : Config Player L Γ} {choice choice' : Option (PublicationResult (L.Val payload))}
    (standing : first.standing = second.standing)
    (same : commitSuccessor name guard first choice = commitSuccessor name guard second choice') :
    first = second ∧ (owner ∉ first.defaulted → choice = choice') := by
  have defaults : first.defaults = second.defaults :=
    congrArg (fun config => config.defaults.back) same
  have defaulted : first.defaulted = second.defaulted := congrArg DefaultHistory.defaulted defaults
  have histories := congrArg Config.history same
  simp only [commitSuccessor, ← defaulted] at histories
  obtain ⟨history, action⟩ := history_eq histories
  refine ⟨Config.eq_of_standing standing (tail_eq (congrArg Config.state same)) history defaults,
    fun active => ?_⟩
  have equal := action active
  simp only [OwnAction.commit.injEq, heq_eq_eq, true_and] at equal
  simpa only [ite_eq_right active] using equal

omit [IExpr.ResultTypes L] in
private theorem revealSuccessor_injective {published : VarId}
    {source : HasVar Γ name (.commitment owner payload)} {first second : Config Player L Γ}
    {disclose disclose' : Bool} (standing : first.standing = second.standing)
    (same : revealSuccessor published source first disclose =
      revealSuccessor published source second disclose') :
    first = second ∧ (owner ∉ first.defaulted → disclose = disclose') := by
  have defaults : first.defaults = second.defaults :=
    congrArg (fun config => config.defaults.back) same
  have defaulted : first.defaulted = second.defaulted := congrArg DefaultHistory.defaulted defaults
  have histories := congrArg Config.history same
  simp only [revealSuccessor, ← defaulted] at histories
  obtain ⟨history, action⟩ := history_eq histories
  refine ⟨Config.eq_of_standing standing (tail_eq (congrArg Config.state same)) history defaults,
    fun active => ?_⟩
  have equal := action active
  simp only [OwnAction.reveal.injEq, true_and] at equal
  simpa only [ite_eq_right active] using equal

end Successors

namespace ProtocolState

/-- The registered guards and the published cells are those of the program
point. -/
def Placed : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → Standing Γ → ProtocolState program → Prop
  | _, _, .ret _, standing => fun config => config.standing = standing
  | _, _, .sample _ _ _ next, standing =>
      Sum.elim (fun config => config.standing = standing)
        (Placed next (standing.1.weaken, Revelations.weaken standing.2))
  | _, _, .commit _ _ _ guard next, standing =>
      Sum.elim (fun config => config.standing = standing)
        (Placed next (guard.obligations ++ standing.1.weaken, Revelations.weaken standing.2))
  | _, _, .reveal _ _ _ _ source _ next, standing =>
      Sum.elim (fun config => config.standing = standing)
        (Placed next (standing.1.weaken, Revelations.reveal standing.2 source))

theorem placed_entry {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ) :
    Placed program config.standing (entry program config) := by
  cases program <;> rfl

theorem placed_step : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (standing : Standing Γ) →
    (before after : ProtocolState program) →
    (joint : Player → Option (OwnAction Player L)) → Placed program standing before →
    after ∈ (step program before joint).support → Placed program standing after
  | _, _, .ret _, _, _, _, _, placed, reached =>
      (PMF.mem_support_pure_iff _ _).mp reached ▸ placed
  | _, _, .sample _ _ _ next, _, before, after, joint, placed, reached => by
      cases before with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image] at reached
          obtain ⟨value, _, rfl⟩ := reached
          cases (placed : config.standing = _)
          exact placed_entry next (sampleSuccessor _ config value)
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact placed_step next _ rest target joint placed supported
  | _, _, .commit _ _ _ _ next, _, before, after, joint, placed, reached => by
      cases before with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _] at reached
          subst after
          cases (placed : config.standing = _)
          exact placed_entry next (commitSuccessor _ _ config _)
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact placed_step next _ rest target joint placed supported
  | _, _, .reveal _ _ _ _ _ _ next, _, before, after, joint, placed, reached => by
      cases before with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _] at reached
          subst after
          cases (placed : config.standing = _)
          exact placed_entry next (revealSuccessor _ _ config _)
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          exact placed_step next _ rest target joint placed supported

theorem remaining_le : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (state : ProtocolState program) →
    remaining program state ≤ instructionCount program
  | _, _, .ret _, _ => le_rfl
  | _, _, .sample _ _ _ next, state => by
      cases state with
      | inl config => exact le_rfl
      | inr rest => exact (remaining_le next rest).trans (Nat.le_succ _)
  | _, _, .commit _ _ _ _ next, state => by
      cases state with
      | inl config => exact le_rfl
      | inr rest => exact (remaining_le next rest).trans (Nat.le_succ _)
  | _, _, .reveal _ _ _ _ _ _ next, state => by
      cases state with
      | inl config => exact le_rfl
      | inr rest => exact (remaining_le next rest).trans (Nat.le_succ _)

/-- An entry is not the result of a step in the same program. -/
private theorem entry_not_reached {Γ : SourceCtx Player L} {O : Finset VarId}
    (program : SourceProgram Player L Γ O) (config : Config Player L Γ)
    (before : ProtocolState program) (joint : Player → Option (OwnAction Player L))
    (running : ¬ terminal program before) :
    entry program config ∉ (step program before joint).support := fun reached => by
  have consumed := remaining_step program before _ joint running reached
  have bound := remaining_le program before
  rw [remaining_entry] at consumed
  omega

/-- A legal step can be read off the state that it leads to. -/
theorem step_injective : {Γ : SourceCtx Player L} → {O : Finset VarId} →
    (program : SourceProgram Player L Γ O) → (admission : CommitmentInterface program) →
    (standing : Standing Γ) → (first second after : ProtocolState program) →
    (joint joint' : Player → Option (OwnAction Player L)) →
    Placed program standing first → Placed program standing second →
    ¬ terminal program first → ¬ terminal program second →
    (∀ who, ProtocolView.menu who program admission (observe who program first) (joint who)) →
    (∀ who, ProtocolView.menu who program admission (observe who program second) (joint' who)) →
    after ∈ (step program first joint).support → after ∈ (step program second joint').support →
    first = second ∧ joint = joint'
  | _, _, .ret _, _, _, _, _, _, _, _, _, _, running, _, _, _, _, _ => absurd trivial running
  | _, _, .sample _ _ _ next, admission, _, first, second, after, joint, joint', placed,
      placed', running, running', legal, legal', reached, reached' => by
      cases first with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image] at reached
          obtain ⟨value, _, rfl⟩ := reached
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image, Sum.inr.injEq]
                at reached'
              obtain ⟨value', _, same⟩ := reached'
              obtain rfl := sampleSuccessor_injective (placed'.trans placed.symm)
                (entry_injective next same)
              refine ⟨rfl, funext fun who => ?_⟩
              rw [ProtocolView.eq_none_of_actor_ne who (legal who) nofun,
                ProtocolView.eq_none_of_actor_ne who (legal' who) nofun]
          | inr rest =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              exact absurd reached' (entry_not_reached next _ rest joint' running')
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.support_map, Set.mem_image, Sum.inr.injEq]
                at reached'
              obtain ⟨value', _, rfl⟩ := reached'
              exact absurd supported (entry_not_reached next _ rest joint running)
          | inr rest' =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              obtain ⟨rfl, rfl⟩ := step_injective next admission _ rest rest' target joint joint'
                placed placed' running running' legal legal' supported reached'
              exact ⟨rfl, rfl⟩
  | _, _, .commit (payload := payload) name owner fresh guard next, admission, _, first, second,
      after, joint, joint', placed, placed', running, running', legal, legal', reached,
      reached' => by
      cases first with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _] at reached
          subst after
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _, Sum.inr.injEq]
                at reached'
              obtain ⟨rfl, action⟩ := commitSuccessor_injective (placed.trans placed'.symm)
                (entry_injective next reached')
              refine ⟨rfl, funext fun who => ?_⟩
              by_cases acts : owner ∉ config.defaulted ∧ owner = who
              · obtain ⟨active, rfl⟩ := acts
                have equal := action active
                have own := legal owner
                have own' := legal' owner
                cases chosen : joint owner with
                | none =>
                    rw [chosen] at own
                    exact absurd (ite_eq_right active) own
                | some first =>
                    cases chosen' : joint' owner with
                    | none =>
                        rw [chosen'] at own'
                        exact absurd (ite_eq_right active) own'
                    | some second =>
                        rw [chosen] at own equal
                        rw [chosen'] at own' equal
                        obtain ⟨-, choice, -, rfl⟩ := own
                        obtain ⟨-, choice', -, rfl⟩ := own'
                        rw [OwnAction.binding_commit, OwnAction.binding_commit] at equal
                        rw [equal]
              · have idle : (if owner ∈ config.defaulted then none else some owner) ≠ some who := by
                  intro same
                  split at same
                  · cases same
                  · exact acts ⟨‹_›, Option.some.inj same⟩
                rw [ProtocolView.eq_none_of_actor_ne who (legal who) idle,
                  ProtocolView.eq_none_of_actor_ne who (legal' who) idle]
          | inr rest =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              exact absurd reached' (entry_not_reached next _ rest joint' running')
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _, Sum.inr.injEq]
                at reached'
              subst reached'
              exact absurd supported (entry_not_reached next _ rest joint running)
          | inr rest' =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              obtain ⟨rfl, rfl⟩ := step_injective next (fun site => admission (some site)) _
                rest rest' target joint joint' placed placed' running running' legal legal'
                supported reached'
              exact ⟨rfl, rfl⟩
  | _, _, .reveal published owner name fresh source unresolved next, admission, _, first,
      second, after, joint, joint', placed, placed', running, running', legal, legal', reached,
      reached' => by
      cases first with
      | inl config =>
          simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _] at reached
          subst after
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _, Sum.inr.injEq]
                at reached'
              obtain ⟨rfl, action⟩ := revealSuccessor_injective (placed.trans placed'.symm)
                (entry_injective next reached')
              refine ⟨rfl, funext fun who => ?_⟩
              by_cases acts : owner ∉ config.defaulted ∧ owner = who
              · obtain ⟨active, rfl⟩ := acts
                have equal := action active
                have own := legal owner
                have own' := legal' owner
                cases chosen : joint owner with
                | none =>
                    rw [chosen] at own
                    exact absurd (ite_eq_right active) own
                | some first =>
                    cases chosen' : joint' owner with
                    | none =>
                        rw [chosen'] at own'
                        exact absurd (ite_eq_right active) own'
                    | some second =>
                        rw [chosen] at own equal
                        rw [chosen'] at own' equal
                        obtain ⟨-, disclose, rfl⟩ := own
                        obtain ⟨-, disclose', rfl⟩ := own'
                        obtain rfl : disclose = disclose' := equal
                        rfl
              · have idle : (if owner ∈ config.defaulted then none else some owner) ≠ some who := by
                  intro same
                  split at same
                  · cases same
                  · exact acts ⟨‹_›, Option.some.inj same⟩
                rw [ProtocolView.eq_none_of_actor_ne who (legal who) idle,
                  ProtocolView.eq_none_of_actor_ne who (legal' who) idle]
          | inr rest =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              exact absurd reached' (entry_not_reached next _ rest joint' running')
      | inr rest =>
          simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image] at reached
          obtain ⟨target, supported, rfl⟩ := reached
          cases second with
          | inl config' =>
              simp only [step, Sum.elim_inl, PMF.mem_support_pure_iff _ _, Sum.inr.injEq]
                at reached'
              subst reached'
              exact absurd supported (entry_not_reached next _ rest joint running)
          | inr rest' =>
              simp only [step, Sum.elim_inr, PMF.support_map, Set.mem_image, Sum.inr.injEq,
                exists_eq_right] at reached'
              obtain ⟨rfl, rfl⟩ := step_injective next admission _ rest rest' target joint
                joint' placed placed' running running' legal legal' supported reached'
              exact ⟨rfl, rfl⟩

end ProtocolState

namespace Setup

variable (setup : Setup (Player := Player) (L := L)) (admission : CommitmentInterface setup.program)

private theorem protocol_menu {state : SourceProgram.ProtocolState setup.program}
    {joint : Player → Option (OwnAction Player L)}
    (legal : (setup.executionProtocol admission).Legal (some state) joint) (who : Player) :
    ProtocolView.menu who setup.program admission
      (ProtocolState.observe who setup.program state) (joint who) := by
  have allowed := (setup.executionProtocol admission).legalOption_of_legal legal who
  cases chosen : joint who <;> rw [chosen] at allowed <;> exact allowed

theorem protocol_placed : ∀ {state : setup.ProtocolState}
    (_ : (setup.executionProtocol admission).Trace state) (position : _), state = some position →
      ProtocolState.Placed setup.program ([], Revelations.initial setup.context) position
  | _, .start, _, impossible => nomatch impossible
  | _, .extend (source := before) prior joint legal reached, position, same => by
      subst same
      have earlier := protocol_placed prior
      cases before with
      | none =>
          obtain ⟨initial, _, equal⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases equal
          exact ProtocolState.placed_entry _ (Config.initial initial)
      | some before =>
          obtain ⟨target, moved, equal⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases equal
          exact ProtocolState.placed_step _ _ _ _ _ (earlier before rfl) moved

private theorem trace_unique : ∀ {state other : setup.ProtocolState}
    (first : (setup.executionProtocol admission).Trace state)
    (second : (setup.executionProtocol admission).Trace other), state = other → HEq first second
  | _, _, .start, .start, _ => HEq.rfl
  | _, _, .start, .extend (source := before) _ _ legal reached, equal => by
      subst equal
      cases before <;> obtain ⟨_, _, impossible⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
        cases impossible
  | _, _, .extend (source := before) _ _ legal reached, .start, equal => by
      subst equal
      cases before <;> obtain ⟨_, _, impossible⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
        cases impossible
  | _, _, .extend (source := before) prior joint legal reached,
      .extend (source := before') prior' joint' legal' reached', equal => by
      subst equal
      suffices same : before = before' ∧ joint = joint' by
        obtain ⟨rfl, rfl⟩ := same
        obtain rfl := eq_of_heq (trace_unique prior prior' rfl)
        rfl
      cases before with
      | none =>
          obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases before' with
          | none =>
              refine ⟨rfl, ?_⟩
              exact ((setup.executionProtocol admission).eq_noop_of_legal_of_inactive legal
                fun _ => id).trans ((setup.executionProtocol admission).eq_noop_of_legal_of_inactive
                  legal' fun _ => id).symm
          | some before' =>
              obtain ⟨target, moved, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
              cases same
              exact absurd moved (ProtocolState.entry_not_reached _ _ before' joint' legal'.1)
      | some before =>
          obtain ⟨target, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases before' with
          | none =>
              obtain ⟨initial, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
              cases same
              exact absurd moved (ProtocolState.entry_not_reached _ _ before joint legal.1)
          | some before' =>
              obtain ⟨target', moved', same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
              cases same
              obtain ⟨rfl, rfl⟩ := ProtocolState.step_injective setup.program admission _ before
                before' target joint joint' (setup.protocol_placed admission prior before rfl)
                (setup.protocol_placed admission prior' before' rfl) legal.1 legal'.1
                (setup.protocol_menu admission legal) (setup.protocol_menu admission legal')
                moved moved'
              exact ⟨rfl, rfl⟩

theorem protocol_treeShaped : (setup.executionProtocol admission).IsTreeShaped := fun _ =>
  ⟨fun first second => eq_of_heq (setup.trace_unique admission first second rfl)⟩

/-- **A state of the source protocol determines its history.** -/
theorem protocol_state_injective :
    Function.Injective fun history : (setup.executionProtocol admission).History =>
      history.state := by
  rintro ⟨state, first⟩ ⟨other, second⟩ same
  change state = other at same
  subst same
  rw [(setup.protocol_treeShaped admission state).allEq first second]

/-! ## A certain initial state -/

variable {initial : State L setup.context}

/-- The history after the draw of the only possible initial state. -/
def entered (certain : setup.initialDistribution = PMF.pure initial) :
    (setup.executionProtocol admission).History :=
  ⟨some (ProtocolState.entry setup.program (Config.initial initial)),
    .extend .start (fun _ => none) ⟨id, fun _ impossible => impossible⟩ (by
      change _ ∈ (setup.initialDistribution.map _).support
      rw [certain, PMF.pure_map]
      exact (PMF.mem_support_pure_iff _ _).mpr rfl)⟩

private theorem entered_step (certain : setup.initialDistribution = PMF.pure initial)
    {target : setup.ProtocolState} {joint : Player → Option (OwnAction Player L)}
    (reached : target ∈ (setup.protocolStep none joint).support) :
    target = (setup.entered admission certain).state := by
  change _ ∈ (setup.initialDistribution.map _).support at reached
  rw [certain, PMF.pure_map] at reached
  exact (PMF.mem_support_pure_iff _ _).mp reached

/-- Every later history passes through it. -/
theorem entered_first (certain : setup.initialDistribution = PMF.pure initial) :
    ∀ {state} (trace : (setup.executionProtocol admission).Trace state), state ≠ none →
      (setup.executionProtocol admission).HistoryReaches (setup.entered admission certain)
        ⟨state, trace⟩
  | _, .start, later => absurd rfl later
  | _, .extend (source := source) (target := target) prior joint legal reached, _ => by
      by_cases start : source = none
      · have moved : target ∈ (setup.protocolStep source joint).support := reached
        rw [start] at moved
        have same : setup.entered admission certain = ⟨target, prior.extend joint legal reached⟩ :=
          setup.protocol_state_injective admission (setup.entered_step admission certain moved).symm
        rw [← same]
        exact HistoryReaches.refl _ _
      · obtain ⟨fuel, earlier⟩ := entered_first certain prior start
        exact ⟨fuel + 1, earlier.trans (.step joint legal reached (.refl 0 _))⟩

/-- Every play starts with it. -/
theorem entered_certain [(setup.executionProtocol admission).FiniteMovers]
    (certain : setup.initialDistribution = PMF.pure initial)
    (profile : ∀ who, (setup.informationModel admission).BehavioralPolicy who) :
    (setup.informationModel admission).historyReachWeight profile
      (setup.entered admission certain) = 1 := by
  refine (PMF.apply_eq_one_iff _ _).mpr (Set.eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨PMF.support_nonempty _, fun target supported => ?_⟩)
  have length := ExecutionProtocol.runRandomizedFor_terminal_or_length _ _ _ _ supported
  have short := (ExecutionProtocol.runRandomizedFor_reachesWithin _ _ _ _
    supported).trace_length_le_add
  obtain ⟨state, trace⟩ := target
  cases trace with
  | start =>
      exact absurd (length.resolve_left id) (Nat.not_succ_le_zero 0)
  | @extend source _ prior joint legal reached =>
      have first : prior.length = 0 := by
        change prior.length + 1 ≤ 0 + 1 at short
        omega
      refine setup.protocol_state_injective admission
        (setup.entered_step admission certain (joint := joint) ?_)
      cases prior with
      | start => exact reached
      | extend _ _ _ _ => exact absurd first (Nat.succ_ne_zero _)

end Setup

end Vegas.SourceProgram
