module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RecordGame.Basic

@[expose] public section

/-! # Record games as protocols

The protocol of a record game has the states of the game. A player observes the
public node and its own record. Each state has at most one history, and every
player has perfect recall.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Math.Probability

namespace RecordGame

variable (G : RecordGame)

/-- The player who has a move at a node. -/
def Acts (who : G.Player) (node : G.Node) : Prop := ¬ G.Leaf node ∧ G.mover node = who

instance (who : G.Player) (node : G.Node) : Decidable (G.Acts who node) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The execution protocol. -/
@[reducible] def arena : ExecutionProtocol G.Player where
  State := G.State
  Action _ := G.Action
  init := (G.root, G.start)
  active state who := G.Acts who state.1
  available state who := G.menu state.1 (state.2 who)
  terminal state := G.Leaf state.1
  step state joint := (G.move state.1 (state.2 (G.mover state.1))
    ((joint.1 (G.mover state.1)).getD default)).map (G.next state)
  progress state _ := by
    classical
    refine ⟨fun who => if G.Acts who state.1 then
      some (G.menu_nonempty state.1 (state.2 who)).some else none, fun who => ?_⟩
    by_cases acts : G.Acts who state.1
    · simpa [acts] using (G.menu_nonempty state.1 (state.2 who)).some_mem
    · simp [acts]

/-- What a player sees at a state. -/
def view (who : G.Player) (state : G.State) : G.Node × G.Record := (state.1, state.2 who)

/-- Players see the node and their own record. -/
@[reducible] def signals : InfoSignals G.arena where
  PublicSignal := Unit
  PrivateSignal _ := G.Node × G.Record
  initialPublic := ()
  initialPrivate who := G.view who (G.root, G.start)
  publicSignal _ := ()
  privateSignal who event := G.view who event.target
  InfoState _ := G.Node × G.Record
  initInfo _ signal _ := signal
  pushInfo _ _ _ signal _ := signal

theorem infoOf_eq (who : G.Player) : ∀ {state : G.State} (trace : G.arena.Trace state),
    G.signals.infoOf who trace = G.view who state
  | _, .start => rfl
  | _, .extend _ _ _ _ => rfl

/-- The information model. -/
@[reducible] def model : InformationModel G.arena where
  toInfoSignals := G.signals
  menu who info := {choice | match choice with
    | some action => G.Acts who info.1 ∧ action ∈ G.menu info.1 info.2
    | none => ¬ G.Acts who info.1}
  menu_adequate who state trace choice := by
    rw [infoOf_eq]
    cases choice <;> exact Iff.rfl

variable {G}

/-- The action of a choice. -/
def act {who : G.Player} {info : G.Node × G.Record} (choice : G.model.Choice who info) : G.Action :=
  choice.1.getD default

/-! ## The tree of play -/

/-- A transition is a move of the mover, and nobody else acts. -/
theorem exists_move {source target : G.State} {joint : G.Player → Option G.Action}
    (legal : G.arena.Legal source joint)
    (reached : target ∈ (G.arena.step source ⟨joint, legal⟩).support) :
    ∃ action child, action ∈ G.menu source.1 (source.2 (G.mover source.1)) ∧
      child ∈ (G.move source.1 (source.2 (G.mover source.1)) action).support ∧
      target = G.next source child ∧
      joint = fun who => if G.mover source.1 = who then some action else none := by
  have running : ¬ G.Leaf source.1 := legal.1
  have option := G.arena.legalOption_of_legal legal
  obtain ⟨action, chosen⟩ := LegalOption.exists_eq_some_of_active
    (E := G.arena) (joint (G.mover source.1)) (option _) ⟨running, rfl⟩
  have offered : action ∈ G.menu source.1 (source.2 (G.mover source.1)) := by
    have allowed := option (G.mover source.1)
    rw [chosen] at allowed
    exact allowed.2
  obtain ⟨child, support, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
  refine ⟨action, child, offered, by simpa [chosen] using support, rfl, ?_⟩
  funext who
  by_cases acts : G.mover source.1 = who
  · subst acts
    simp [chosen]
  · rw [ite_eq_right acts]
    exact LegalOption.eq_none_of_inactive (E := G.arena) (joint who) (option who) fun active =>
      acts active.2

theorem next_injective {first second : G.State} {child other : G.Node × G.Record}
    {action action' : G.Action} (firstRunning : ¬ G.Leaf first.1)
    (secondRunning : ¬ G.Leaf second.1)
    (firstHeld : first.2 (G.mover first.1) ∈ G.held first.1 (G.mover first.1))
    (secondHeld : second.2 (G.mover second.1) ∈ G.held second.1 (G.mover second.1))
    (firstOffered : action ∈ G.menu first.1 (first.2 (G.mover first.1)))
    (secondOffered : action' ∈ G.menu second.1 (second.2 (G.mover second.1)))
    (firstReached : child ∈ (G.move first.1 (first.2 (G.mover first.1)) action).support)
    (secondReached : other ∈ (G.move second.1 (second.2 (G.mover second.1)) action').support)
    (same : G.next first child = G.next second other) :
    first = second ∧ child = other ∧ action = action' := by
  obtain ⟨node, records⟩ := first
  obtain ⟨node', records'⟩ := second
  have nodes : child.1 = other.1 := congrArg (fun state : G.State => state.1) same
  have parent : G.parent child.1 = node :=
    (G.enters (running_iff.mp firstRunning) firstOffered firstReached).2
  have parent' : G.parent other.1 = node' :=
    (G.enters (running_iff.mp secondRunning) secondOffered secondReached).2
  obtain rfl : node = node' := by rw [← parent, ← parent', nodes]
  have updated := congrArg Prod.snd same
  simp only [next] at updated
  have record : child.2 = other.2 := by
    simpa using congrFun updated (G.mover node)
  obtain rfl : child = other := Prod.ext nodes record
  obtain ⟨own, action⟩ := G.remembers (running_iff.mp firstRunning) firstHeld secondHeld
    firstOffered secondOffered firstReached secondReached
  refine ⟨Prod.ext rfl ?_, rfl, action⟩
  funext who
  by_cases acts : who = G.mover node
  · exact acts ▸ own
  · simpa [Function.update_of_ne acts] using congrFun updated who

theorem trace_held : ∀ {state : G.State} (_ : G.arena.Trace state) (who : G.Player),
    state.2 who ∈ G.held state.1 who
  | _, .start, who => G.held_start who
  | _, .extend (source := source) prior _ legal reached, who => by
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move legal reached
      have running := running_iff.mp legal.1
      by_cases acts : who = G.mover source.1
      · subst acts
        simpa [next] using G.held_own running (trace_held prior _) offered support
      · obtain ⟨entered, parent⟩ := G.enters running offered support
        have kept := G.held_other entered (who := who) (by rwa [parent])
        rw [parent] at kept
        simpa [next, Function.update_of_ne acts] using kept (trace_held prior who)

private theorem trace_unique : ∀ {state other : G.State} (first : G.arena.Trace state)
    (second : G.arena.Trace other), state = other → HEq first second
  | _, _, .start, .start, _ => HEq.rfl
  | _, _, .start, .extend _ _ legal reached, equal => by
      obtain ⟨action, child, offered, support, same, -⟩ := exists_move legal reached
      exact absurd (congrArg Prod.fst (equal.trans same)).symm
        (G.enters (running_iff.mp legal.1) offered support).1
  | _, _, .extend _ _ legal reached, .start, equal => by
      obtain ⟨action, child, offered, support, same, -⟩ := exists_move legal reached
      exact absurd (congrArg Prod.fst (equal.symm.trans same)).symm
        (G.enters (running_iff.mp legal.1) offered support).1
  | _, _, .extend prior _ legal reached, .extend prior' _ legal' reached', equal => by
      obtain ⟨action, child, offered, support, same, shape⟩ := exists_move legal reached
      obtain ⟨action', child', offered', support', same', shape'⟩ := exists_move legal' reached'
      obtain ⟨rfl, rfl, rfl⟩ := next_injective legal.1 legal'.1 (trace_held prior _)
        (trace_held prior' _) offered offered' support support'
        (same.symm.trans (equal.trans same'))
      obtain rfl := shape.trans shape'.symm
      subst equal
      obtain rfl := eq_of_heq (trace_unique prior prior' rfl)
      rfl

variable (G) in
theorem treeShaped : G.arena.IsTreeShaped := fun _ =>
  ⟨fun first second => eq_of_heq (trace_unique first second rfl)⟩

variable (G) in
theorem state_injective : Function.Injective fun history : G.arena.History => history.state := by
  rintro ⟨state, first⟩ ⟨other, second⟩ same
  change state = other at same
  subst same
  rw [(G.treeShaped state).allEq first second]

instance : Finite G.arena.History := Finite.of_injective _ G.state_injective

theorem trace_length : ∀ {state : G.State} (trace : G.arena.Trace state),
    trace.length = G.rank state.1
  | _, .start => G.rank_root.symm
  | _, .extend prior _ legal reached => by
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move legal reached
      rw [ExecutionProtocol.Trace.length, trace_length prior]
      exact (rank_child legal.1 offered support).symm

variable (G) in
theorem bounded : G.arena.BoundedHorizon G.bound := fun _ trace enough =>
  leaf_of_rank (enough.trans_eq (trace_length trace))

variable (G) in
/-- Every play stops. -/
theorem terminates : G.arena.WellFoundedHistories := G.bounded.wellFoundedHistories

/-! ## Recall -/

/-- What a player has done is a function of the node and its record. -/
theorem ownPlay_eq (who : G.Player) : ∀ {first second : G.State}
    (trace : G.arena.Trace first) (trace' : G.arena.Trace second),
    G.view who first = G.view who second →
      G.signals.ownPlay who trace = G.signals.ownPlay who trace'
  | _, _, .start, .start, _ => rfl
  | _, _, .start, .extend prior joint legal reached, same => by
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move legal reached
      exact ((G.enters (running_iff.mp legal.1) offered support).1
        (congrArg Prod.fst same).symm).elim
  | _, _, .extend prior joint legal reached, .start, same => by
      obtain ⟨action, child, offered, support, rfl, -⟩ := exists_move legal reached
      exact ((G.enters (running_iff.mp legal.1) offered support).1 (congrArg Prod.fst same)).elim
  | _, _, .extend (source := source) prior joint legal reached,
      .extend (source := source') prior' joint' legal' reached', same => by
      obtain ⟨action, child, offered, support, rfl, rfl⟩ := exists_move legal reached
      obtain ⟨action', child', offered', support', rfl, rfl⟩ := exists_move legal' reached'
      have nodes : child.1 = child'.1 := by
        have seen := congrArg Prod.fst same
        exact seen
      have parent := (G.enters (running_iff.mp legal.1) offered support).2
      have parent' := (G.enters (running_iff.mp legal'.1) offered' support').2
      have source_eq : source.1 = source'.1 := by rw [← parent, ← parent', nodes]
      have records := congrArg Prod.snd same
      simp only [view, next] at records
      rw [InfoSignals.ownPlay_extend, InfoSignals.ownPlay_extend, infoOf_eq, infoOf_eq]
      by_cases acts : G.mover source.1 = who
      · have acts' : G.mover source'.1 = who := source_eq ▸ acts
        rw [ite_eq_left acts, ite_eq_left acts']
        subst acts
        rw [Function.update_self, ← acts', Function.update_self] at records
        obtain rfl : child = child' := Prod.ext nodes records
        have shared : source.2 (G.mover source.1) = source'.2 (G.mover source.1) ∧
            action = action' := by
          rw [← source_eq] at offered' support'
          have holds' := trace_held prior' (G.mover source'.1)
          rw [← source_eq] at holds'
          exact G.remembers (running_iff.mp legal.1) (trace_held prior _) holds' offered offered'
            support support'
        have seen : G.view (G.mover source.1) source = G.view (G.mover source.1) source' :=
          Prod.ext source_eq shared.1
        simp only [seen, shared.2, ownPlay_eq _ prior prior' seen]
      · have acts' : G.mover source'.1 ≠ who := source_eq ▸ acts
        rw [ite_eq_right acts, ite_eq_right acts']
        rw [Function.update_of_ne (Ne.symm acts), Function.update_of_ne (Ne.symm acts')] at records
        exact ownPlay_eq who prior prior' (Prod.ext source_eq records)

variable (G) in
theorem perfectRecall : G.model.PerfectRecall := fun who _ _ first second same => by
  rw [infoOf_eq, infoOf_eq] at same
  exact ownPlay_eq who first second same

variable (G) in
theorem decisionRecall : G.model.DecisionRecall :=
  G.model.decisionRecall_of_perfectRecall G.perfectRecall

variable (G) in
theorem antichain : G.model.DecisionInformationAntichain :=
  G.decisionRecall.decisionInformationAntichain

theorem view_of_member {who : G.Player} {info : G.Node × G.Record}
    (history : G.model.InformationHistory who info) : G.view who history.1.state = info :=
  (G.infoOf_eq who history.1.trace).symm.trans history.2

/-! ## Reached states and information sets -/

variable (G) in
/-- Some history ends in this state. -/
def Reached (state : G.State) : Prop := ∃ history : G.arena.History, history.state = state

variable (G) in
theorem reached_root : G.Reached (G.root, G.start) := ⟨G.arena.initHistory, rfl⟩

theorem Reached.step {source : G.State} (reached : G.Reached source) (running : ¬ G.Leaf source.1)
    {action : G.Action} (offered : action ∈ G.menu source.1 (source.2 (G.mover source.1)))
    {child : G.Node × G.Record}
    (possible : child ∈ (G.move source.1 (source.2 (G.mover source.1)) action).support) :
    G.Reached (G.next source child) := by
  obtain ⟨history, rfl⟩ := reached
  let joint : G.Player → Option G.Action := fun who =>
    if G.Acts who history.state.1 then some action else none
  have legal : G.arena.Legal history.state joint := by
    refine ⟨running, fun who => ?_⟩
    by_cases acts : G.Acts who history.state.1
    · obtain ⟨_, rfl⟩ := acts
      simp [joint, Acts, running, offered]
    · simp [joint, acts]
  refine ⟨history.extend legal (target := G.next history.state child) ?_, rfl⟩
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨child, ?_, rfl⟩
  simpa [joint, Acts, running] using possible

/-- The information set of a reached state. -/
def siteAt {state : G.State} (reached : G.Reached state) (running : ¬ G.Leaf state.1) :
    G.model.InformationSite (G.mover state.1) :=
  ⟨G.view (G.mover state.1) state, by
    obtain ⟨history, same⟩ := reached
    refine ⟨⟨history, by rw [G.infoOf_eq, same]⟩, ?_, _, ⟨running, rfl⟩,
      (G.menu_nonempty _ _).some_mem⟩
    rwa [same]⟩

/-- An information set belongs to the mover at its node. -/
theorem site_acts {who : G.Player} (site : G.model.InformationSite who) : G.Acts who site.1.1 := by
  obtain ⟨_, _, _, offered⟩ := site.2
  exact offered.1

end RecordGame

end Vegas
