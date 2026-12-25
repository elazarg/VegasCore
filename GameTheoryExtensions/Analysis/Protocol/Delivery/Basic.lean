module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.Sequential
public import GameTheoryExtensions.Protocol.SingleStep

@[expose] public section

/-! # A game played through a delivery process

A *program* is a game in which a player's choice takes effect at once. In the
*delivered* game the same choice has to be delivered: the player picks a way to act,
which may send the choice or keep waiting, and automatic steps move the delivery
along or let it fail.

As long as everyone follows the rules, a history of the delivered game stands for a
pair: a history of the program and a delivery record
(`GameTheory.Protocol.InformationModel.Delivery.place`). The data of
`GameTheory.Protocol.InformationModel.Delivery` say how a record moves, and
`GameTheory.Protocol.InformationModel.Delivery.Laws` says, one step at a time, that
the delivered game moves this way. The law of an automatic step depends on the
record only. A way to act has the same effect on the record whatever choice of the
program it carries. A player who does anything else leaves the regular histories for
good.

If the players choose their ways by lotteries that depend only on what the record
shows them, and their choices as in the program, then one step of the delivered game
is a step of the record together with a step of the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.step`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability

variable {ι : Type*} {T E : ExecutionProtocol ι}

/-- What one step does to a delivery. It fails, leaves the program where it is, or
moves the program by one step. The next record may depend on the history the program
is then at, because the program may show something new. -/
inductive Passage (T : ExecutionProtocol ι) (Record : Type) where
  | fails
  | stays (next : T.History → Record)
  | moves (next : T.History → Record)

namespace Passage

variable {Record : Type}

/-- The passage can take the program from `x` to `y`, with record `d` there. -/
def Leads : Passage T Record → T.History → T.History → Record → Prop
  | .fails, _, _, _ => False
  | .stays next, x, y, d => y = x ∧ d = next y
  | .moves next, x, y, d => y ≠ T.initHistory ∧ y.prior = x ∧ d = next y

theorem Leads.source_unique {p : Passage T Record} {x x' y : T.History} {d d' : Record}
    (first : p.Leads x y d) (second : p.Leads x' y d') : x = x' := by
  cases p with
  | fails => exact first.elim
  | stays next => exact first.1.symm.trans second.1
  | moves next => exact first.2.1.symm.trans second.2.1

/-- One of two things: the second if the passage moves the program, and the first if
it does not. -/
def pick {α : Type*} (here after : α) : Passage T Record → α
  | .moves _ => after
  | _ => here

/-- The place after a passage from `x`, if the program moves by the given law. -/
def arrive (x : T.History) (law : PMF T.History) :
    Passage T Record → PMF (Option (T.History × Record))
  | .fails => PMF.pure none
  | .stays next => PMF.pure (some (x, next x))
  | .moves next => law.map fun y => some (y, next y)

/-- Averaging the program's step over a choice averages the place. -/
theorem arrive_bind {α : Type*} (x : T.History) (choices : PMF α) (law : α → PMF T.History)
    (p : Passage T Record) :
    (choices.bind fun choice => p.arrive x (law choice)) = p.arrive x (choices.bind law) := by
  cases p with
  | fails => exact PMF.bind_const _ _
  | stays next => exact PMF.bind_const _ _
  | moves next => exact (PMF.map_bind _ _ _).symm

/-- Where a passage arrives is where it leads. -/
theorem leads_of_mem_arrive {x y : T.History} {law : PMF T.History} {d : Record}
    {p : Passage T Record} (extends' : ∀ next, p = .moves next →
      ∀ y ∈ law.support, y ≠ T.initHistory ∧ y.prior = x)
    (arrived : some (y, d) ∈ (p.arrive x law).support) : p.Leads x y d := by
  cases p with
  | fails => simp [arrive] at arrived
  | stays next =>
      have same := (PMF.mem_support_pure_iff _ _).mp arrived
      cases same
      exact ⟨rfl, rfl⟩
  | moves next =>
      obtain ⟨z, member, same⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
      cases same
      exact ⟨(extends' next rfl _ member).1, (extends' next rfl _ member).2, rfl⟩

end Passage

/-- A game `N` that plays the program `M` through a delivery process. -/
structure Delivery (M : InformationModel T) (N : InformationModel E) where
  /-- Everything about the delivery, without the hidden values of the program. -/
  Record : Type
  /-- What a player at its turn knows about the delivery. -/
  Key : Type
  /-- The ways to act at a turn. -/
  Way : Type
  /-- The history of the program and the record, unless somebody failed or broke the
  rules. -/
  place : E.History → Option (T.History × Record)
  /-- The record agrees with what the program shows. -/
  Fits : T.History → Record → Prop
  /-- The player who can act for the program now. -/
  turn : Record → Option ι
  /-- The player whose delivery is late, and may fail. -/
  late : Record → Option ι
  /-- An automatic step. -/
  passage : Record → PMF (Passage T Record)
  /-- The effect of a way to act. -/
  act : Record → Way → Passage T Record
  keyOf : Record → Key
  /-- The way to act at a first opportunity; `none` at a later one. -/
  prompt : Key → Option Way
  key : ∀ i, N.InfoState i → Key
  view : ∀ i, N.InfoState i → M.InfoState i
  /-- The choice that acts in a way and carries a choice of the program. -/
  play : ∀ i (info : N.InfoState i), Way → M.Choice i (view i info) → N.Choice i info

namespace Delivery

variable {M : InformationModel T} {N : InformationModel E} (D : Delivery M N)

/-- It is `i`'s turn to act for the program. -/
def Acting (i : ι) (h : E.History) (x : T.History) (d : D.Record) : Prop :=
  D.place h = some (x, d) ∧ D.turn d = some i

/-- An information state at which a player can act for the program. -/
def Own (i : ι) (info : N.InfoState i) : Prop :=
  ∃ h x d, D.Acting i h x d ∧ N.infoOf i h.trace = info

/-- The choice neither sends nor waits in any of the ways. -/
def Stray (i : ι) (info : N.InfoState i) (choice : N.Choice i info) : Prop :=
  ∀ way carried, D.play i info way carried ≠ choice

/-- The passage can happen at the place `(x, d)`. -/
def Possible (x : T.History) (d : D.Record) (p : Passage T D.Record) : Prop :=
  (∃ h, D.place h = some (x, d) ∧ ¬ E.terminal h.state) ∧
    ((D.turn d = none ∧ p ∈ (D.passage d).support) ∨
      ∃ i way, D.turn d = some i ∧ p = D.act d way)

/-- **The laws of a delivered game.** -/
structure Laws [DecidableEq ι] [E.FiniteMovers] : Prop where
  /-- At most one player moves in the program. -/
  alone : ∀ {state i j}, T.active state i → T.active state j → i = j
  /-- At most one player moves in the delivered game. -/
  alone' : ∀ {state i j}, E.active state i → E.active state j → i = j
  /-- Both games start together, with nothing late. -/
  start : ∃ d, D.place E.initHistory = some (T.initHistory, d) ∧ D.late d = none ∧
    ∀ x, D.Fits x d → x = T.initHistory
  fits : ∀ {h x d}, D.place h = some (x, d) → D.Fits x d
  /-- A record keeps what it knew about the program: if a passage leads to a record,
  then every history that fits the new record comes from one that fits the old one by
  the same passage. -/
  recalls : ∀ {x d p y y' d'}, D.Possible x d p → p.Leads x y d' → D.Fits y' d' →
    ∃ x', D.Fits x' d ∧ p.Leads x' y' d'
  /-- Who has left the regular histories does not return. -/
  closed : ∀ {h}, D.place h.prior = none → D.place h = none
  /-- The record shows whether the game is over. -/
  over : ∀ {h h' x x' d}, D.place h = some (x, d) → D.place h' = some (x', d) →
    E.terminal h.state → E.terminal h'.state
  /-- When the game is over, so is the program, and nothing is late. -/
  finished : ∀ {h x d}, D.place h = some (x, d) → E.terminal h.state →
    T.terminal x.state ∧ D.late d = none
  /-- An automatic step moves the record by its own law. -/
  passes : ∀ {h x d}, D.place h = some (x, d) → ¬ E.terminal h.state → D.turn d = none →
    ∀ profile, (N.runBehavioralFrom profile 1 h).map D.place =
      (D.passage d).bind fun p => p.arrive x (x.follow T.noop)
  /-- An automatic step moves the program only where the program moves by itself. -/
  chance : ∀ {x d next}, D.turn d = none → D.Possible x d (.moves next) → T.IsChance x.state
  /-- At a turn the player moves in both games. -/
  acting : ∀ {i h x d}, D.Acting i h x d →
    ¬ E.terminal h.state ∧ E.active h.state i ∧ ¬ T.terminal x.state ∧ T.active x.state i
  view_eq : ∀ {i h x d}, D.Acting i h x d → D.view i (N.infoOf i h.trace) = M.infoOf i x.trace
  key_eq : ∀ {i h x d}, D.Acting i h x d → D.key i (N.infoOf i h.trace) = D.keyOf d
  /-- Everyone sees a failure: no history after it looks like a turn. -/
  visible : ∀ {h x d later final n i}, D.place h = some (x, d) → D.turn d = none →
    later.prior = h → D.place later = none → E.ReachesWithin n later final →
      ¬ D.Own i (N.infoOf i final.trace)
  /-- A player knows when it has a turn. -/
  aware : ∀ {i h x d h' x' d'}, D.Acting i h x d → D.place h' = some (x', d') →
    N.infoOf i h'.trace = N.infoOf i h.trace → D.turn d' = some i
  /-- At a turn a player knows what it knows in the program, and its key. -/
  tells : ∀ {i h x d h' x' d'}, D.Acting i h x d → D.Acting i h' x' d' →
    M.infoOf i x'.trace = M.infoOf i x.trace → D.keyOf d' = D.keyOf d →
      N.infoOf i h'.trace = N.infoOf i h.trace
  /-- The key names the player. -/
  owner : ∀ {i j h x d h' x' d'}, D.Acting i h x d → D.Acting j h' x' d' →
    D.keyOf d' = D.keyOf d → j = i
  /-- The key says nothing about the program that the player does not know from the
  program. -/
  knows : ∀ {i h x d h' x' d' y}, D.Acting i h x d → D.Acting i h' x' d' →
    D.keyOf d' = D.keyOf d → M.infoOf i y.trace = M.infoOf i x.trace → D.Fits y d'
  /-- A way to act has its effect on the record, and carries the choice. -/
  plays : ∀ {i h x d}, D.Acting i h x d → ∀ way choice,
    (h.follow (E.singletonJoint i (D.play i (N.infoOf i h.trace) way choice).1)).map D.place =
      (D.act d way).arrive x (x.follow (T.singletonJoint i choice.1))
  /-- Anything else leaves the regular histories. -/
  strays : ∀ {i h x d}, D.Acting i h x d → ∀ choice, D.Stray i (N.infoOf i h.trace) choice →
      ∀ later ∈ (h.follow (E.singletonJoint i choice.1)).support, D.place later = none
  /-- Only a late delivery can fail, and it does so in an automatic step. -/
  fails : ∀ {x d}, D.Possible x d .fails → D.turn d = none ∧ ∃ i, D.late d = some i
  /-- Only the player whose turn it is can make a delivery late. -/
  punctual : ∀ {x d p y d' i}, D.Possible x d p → p.Leads x y d' → D.late d' = some i →
    D.late d = some i ∨ D.turn d = some i
  /-- While a delivery is late, nobody else has a turn. -/
  waits : ∀ {d i j}, D.late d = some i → D.turn d = some j → i = j
  /-- Where a passage leads does not depend on the history of the program, as long as
  something is late. -/
  steady : ∀ {x x' d p y y' r r'}, D.Possible x d p → D.Possible x' d p → p.Leads x y r →
    p.Leads x' y' r' → r = r' ∨ (D.late r = none ∧ D.late r' = none)
  /-- What is sent at a first opportunity arrives. -/
  arrives : ∀ {x d way y r}, D.Possible x d (D.act d way) → D.turn d ≠ none →
    D.prompt (D.keyOf d) = some way →
      (∃ next, D.act d way = .moves next) ∧ ((D.act d way).Leads x y r → D.late r = none)
  /-- After its first opportunity a delivery is late. -/
  overdue : ∀ {i h x d}, D.Acting i h x d → D.prompt (D.keyOf d) = none → D.late d = some i

/-- Whatever happens after the history, the player ends with the payoff `floor`. -/
def Lost (payoff : E.History → ℝ) (floor : ℝ) (h : E.History) : Prop :=
  ∀ n later, E.ReachesWithin n h later → E.terminal later.state → payoff later = floor

/-- The payoffs of a delivered game: regular play pays what the program pays, and a
player who fails or breaks the rules gets a fixed payoff that is not above any payoff
of the program. -/
structure Stakes (D : Delivery M N) (source : ι → T.History → ℝ) (target : ι → E.History → ℝ)
    (floor : ι → ℝ) : Prop where
  pays : ∀ {i h x d}, D.place h = some (x, d) → E.terminal h.state → target i h = source i x
  below : ∀ {i x}, T.terminal x.state → floor i ≤ source i x
  forfeits : ∀ {i h x d later}, D.place h = some (x, d) → later ≠ E.initHistory →
    later.prior = h → D.place later = none →
      (D.turn d = some i ∨ (D.turn d = none ∧ D.late d = some i)) →
        Lost (target i) (floor i) later

variable {D}

/-- Act by a lottery over ways that depends on the key, and carry a choice made as in
the program. -/
def carry (D : Delivery M N) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF D.Way) (i : ι) (info : N.InfoState i) : PMF (N.Choice i info) :=
  (lottery (D.key i info)).bind fun way =>
    (program i (D.view i info)).map (D.play i info way)

/-- The profile acts for the program by lotteries over ways, wherever a player can. -/
def Plays (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i)
    (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF D.Way) : Prop :=
  ∀ i info, D.Own i info → profile i info = D.carry program lottery i info

/-- The law of the next passage of a record, given the lotteries over ways. -/
def moves (D : Delivery M N) (lottery : D.Key → PMF D.Way) (d : D.Record) :
    PMF (Passage T D.Record) :=
  if D.turn d = none then D.passage d else (lottery (D.keyOf d)).map (D.act d)

theorem moves_of_turn {lottery : D.Key → PMF D.Way} {d : D.Record} {i : ι}
    (turn : D.turn d = some i) : D.moves lottery d = (lottery (D.keyOf d)).map (D.act d) :=
  ite_eq_right (by simp [turn])

theorem moves_of_idle {lottery : D.Key → PMF D.Way} {d : D.Record}
    (idle : D.turn d = none) : D.moves lottery d = D.passage d :=
  ite_eq_left idle

theorem Acting.own {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) : D.Own i (N.infoOf i h.trace) :=
  ⟨h, x, d, acts, rfl⟩

theorem possible_of_mem {lottery : D.Key → PMF D.Way} {h : E.History} {x : T.History}
    {d : D.Record} (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    {p : Passage T D.Record} (member : p ∈ (D.moves lottery d).support) : D.Possible x d p := by
  refine ⟨⟨h, placed, running⟩, ?_⟩
  cases turn : D.turn d with
  | none =>
      rw [moves_of_idle turn] at member
      exact Or.inl ⟨rfl, member⟩
  | some i =>
      rw [moves_of_turn turn] at member
      obtain ⟨way, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp member
      exact Or.inr ⟨i, way, rfl, same.symm⟩

variable [DecidableEq ι] [E.FiniteMovers]

/-- The program is still running where a passage can move it. -/
theorem Laws.going (laws : D.Laws) {x : T.History} {d : D.Record} {next : T.History → D.Record}
    (possible : D.Possible x d (.moves next)) : ¬ T.terminal x.state := by
  cases turn : D.turn d with
  | none => exact (laws.chance turn possible).1
  | some i =>
      obtain ⟨⟨h, placed, _⟩, _⟩ := possible
      exact (laws.acting ⟨placed, turn⟩).2.2.1

variable [T.FiniteMovers]

/-- What a player's turn does to the place if it carries a choice of the program. -/
theorem Laws.carries (laws : D.Laws) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF D.Way) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) :
    ((D.carry program lottery i (N.infoOf i h.trace)).bind fun choice =>
        (h.follow (E.singletonJoint i choice.1)).map D.place) =
      (D.moves lottery d).bind fun p => p.arrive x (M.runBehavioralFrom program 1 x) := by
  obtain ⟨_, _, going, active⟩ := laws.acting acts
  rw [M.runBehavioralFrom_one_of_active program going fun _ other => laws.alone other active,
    moves_of_turn acts.2, carry, laws.key_eq acts, PMF.bind_bind, PMF.bind_map]
  congr 1
  funext way
  rw [PMF.bind_map]
  calc _ = (program i (D.view i (N.infoOf i h.trace))).bind fun choice =>
        (D.act d way).arrive x (x.follow (T.singletonJoint i choice.1)) := by
        congr 1
        funext choice
        exact laws.plays acts way choice
    _ = (D.act d way).arrive x ((program i (D.view i (N.infoOf i h.trace))).bind fun choice =>
          x.follow (T.singletonJoint i choice.1)) := Passage.arrive_bind x _ _ _
    _ = _ := by rw [laws.view_eq acts]; rfl

omit [T.FiniteMovers] in
/-- One step at a player's turn, whatever the profile. -/
theorem Laws.step_of_turn (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i) {i : ι}
    {h : E.History} {x : T.History} {d : D.Record} (acts : D.Acting i h x d) :
    N.runBehavioralFrom profile 1 h = (profile i (N.infoOf i h.trace)).bind fun choice =>
      h.follow (E.singletonJoint i choice.1) :=
  N.runBehavioralFrom_one_of_active profile (laws.acting acts).1
    fun _ other => laws.alone' other (laws.acting acts).2.1

/-- **One step of the delivered game.** The record makes a passage by a law that
depends on the record only, and the program makes a step of its own play if the
passage carries one. -/
theorem Laws.step (laws : D.Laws) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF D.Way}
    (plays : D.Plays profile program lottery) {h : E.History} {x : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state) :
    (N.runBehavioralFrom profile 1 h).map D.place =
      (D.moves lottery d).bind fun p => p.arrive x (M.runBehavioralFrom program 1 x) := by
  cases turn : D.turn d with
  | none =>
      rw [laws.passes placed running turn, moves_of_idle turn]
      refine bind_congr_on_support _ fun p member => ?_
      cases p with
      | fails => rfl
      | stays next => rfl
      | moves next =>
          have still := laws.chance turn ⟨⟨h, placed, running⟩, Or.inl ⟨turn, member⟩⟩
          rw [M.runBehavioralFrom_one_of_idle program still.1 still.2]
  | some i =>
      have acts : D.Acting i h x d := ⟨placed, turn⟩
      rw [laws.step_of_turn profile acts, plays i _ acts.own, PMF.map_bind]
      exact laws.carries program lottery acts

end Delivery

end GameTheory.Protocol.InformationModel
