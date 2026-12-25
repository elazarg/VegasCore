module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Analysis.Protocol.Sequential
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Decision
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Outline

@[expose] public section

/-! # A game played through a delivery process

A *program* is a game in which a player's choice takes effect at once. In the
*delivered* game the same choice has to be delivered: at each of its chances the player sends
the choice in some way or keeps silent, and automatic steps move the delivery along or let
it fail. The program may offer an *omission*. A player that omits its choice sends nothing.

As long as everyone follows the rules, a history of the delivered game stands for a
pair: a history of the program and a delivery record
(`GameTheory.Protocol.InformationModel.Delivery.place`). The data of
`GameTheory.Protocol.InformationModel.Delivery` say how a record moves, and
`GameTheory.Protocol.InformationModel.Delivery.Laws` says, one step at a time, that
the delivered game moves this way. The law of an automatic step depends on the
record only. A player who does anything else leaves the regular histories for good.

If a delivery fails, there are two cases. If the program offers an omission, then it goes on as
if the player had omitted its choice (`GameTheory.Protocol.InformationModel.Passage.drops`).
Otherwise play leaves the regular histories.

If the players choose when and how to send by lotteries that depend only on what the record
shows them, and their choices as in the program, then one step of the delivered game
is a step of the record together with a step of the program
(`GameTheory.Protocol.InformationModel.Delivery.Laws.step`).
-/

noncomputable section

namespace GameTheory.Protocol.InformationModel

open ExecutionProtocol Math.Probability
open scoped ENNReal

variable {ι : Type*} {T E : ExecutionProtocol ι}

/-- What one step does to a delivery. It fails, leaves the program where it is, moves the
program by one step, or drops the delivery, and then the program goes on from another history.
The next record may depend on the history the program is then at, because the program may
show something new. -/
inductive Passage (T : ExecutionProtocol ι) (Record : Type) where
  | fails
  | stays (next : T.History → Record)
  | moves (next : T.History → Record)
  | drops (back : T.History → T.History) (next : T.History → Record)

namespace Passage

variable {Record : Type}

/-- The passage can take the program from `x` to `y`, with record `d` there. -/
def Leads : Passage T Record → T.History → T.History → Record → Prop
  | .fails, _, _, _ => False
  | .stays next, x, y, d => y = x ∧ d = next y
  | .moves next, x, y, d => y ≠ T.initHistory ∧ y.prior = x ∧ d = next y
  | .drops back next, x, y, d => y = back x ∧ d = next y

/-- The place after a passage from `x`, if the program moves by the given law. -/
def arrive (x : T.History) (law : PMF T.History) :
    Passage T Record → PMF (Option (T.History × Record))
  | .fails => PMF.pure none
  | .stays next => PMF.pure (some (x, next x))
  | .moves next => law.map fun y => some (y, next y)
  | .drops back next => PMF.pure (some (back x, next (back x)))

/-- What the passage tells the record, and where a dropped delivery leads, depends only on the
outline of the history. -/
def Even {Spot : Type} (spot : T.History → Spot) (fits : T.History → Prop) :
    Passage T Record → Prop
  | .fails => True
  | .stays next | .moves next => ∀ {x y}, spot x = spot y → next x = next y
  | .drops back next => ∀ {x y}, fits x → fits y → spot x = spot y →
      spot (back x) = spot (back y) ∧ next (back x) = next (back y)

/-- Where a passage arrives is where it leads. -/
theorem leads_of_mem_arrive {x y : T.History} {law : PMF T.History} {d : Record}
    {p : Passage T Record} (extends' : ∀ next, p = .moves next →
      ∀ y ∈ law.support, y ≠ T.initHistory ∧ y.prior = x)
    (arrived : some (y, d) ∈ (p.arrive x law).support) : p.Leads x y d := by
  cases p with
  | fails => simp [arrive] at arrived
  | stays next | drops _ next =>
      have same := (PMF.mem_support_pure_iff _ _).mp arrived
      cases same
      exact ⟨rfl, rfl⟩
  | moves next =>
      obtain ⟨z, member, same⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
      cases same
      exact ⟨(extends' next rfl _ member).1, (extends' next rfl _ member).2, rfl⟩

theorem eq_fails_of_none_mem_arrive {x : T.History} {law : PMF T.History}
    {p : Passage T Record} (arrived : none ∈ (p.arrive x law).support) : p = .fails := by
  cases p with
  | fails => rfl
  | _ => simp [arrive] at arrived

end Passage

/-- A game `N` that plays the program `M` through a delivery process. The outline says what
still matters of a history of the program. -/
structure Delivery [DecidableEq ι] (M : InformationModel T) (N : InformationModel E) extends
    Outline M where
  /-- Everything about the delivery, without the hidden values of the program. -/
  Record : Type
  /-- What a player at its turn knows about the delivery. -/
  Key : Type
  /-- The ways to send a choice. -/
  Way : Type
  /-- The history of the program and the record, unless a delivery failed for good or somebody
  broke the rules. -/
  place : E.History → Option (T.History × Record)
  /-- The record agrees with what the program shows. -/
  Fits : T.History → Record → Prop
  /-- The player who can act for the program now. -/
  turn : Record → Option ι
  /-- The player whose delivery is late, and may fail. -/
  late : Record → Option ι
  /-- A player who is asked to act although it is out of the program. -/
  bystander : Record → Option ι
  /-- The chances at which the player who is to act has kept silent, newest first. -/
  waited : Record → List Key
  /-- An automatic step. -/
  passage : Record → PMF (Passage T Record)
  /-- The record after the player kept silent. -/
  kept : Record → T.History → Record
  /-- The record after the player sent a choice. -/
  sent : Record → Way → T.History → Record
  keyOf : Record → Key
  /-- The earlier chances of the same turn. -/
  before : Key → List Key
  /-- The way to send at a first chance; `none` at a later one. -/
  prompt : Key → Option Way
  key : ∀ i, N.InfoState i → Key
  view : ∀ i, N.InfoState i → M.InfoState i
  /-- The choice of the program that sends nothing, if there is one. -/
  omission : ∀ i (info : M.InfoState i), Option (M.Choice i info)
  /-- The choice that sends a choice of the program in a way. -/
  play : ∀ i (info : N.InfoState i), Way → M.Choice i (view i info) → N.Choice i info
  silence : ∀ i (info : N.InfoState i), N.Choice i info

namespace Delivery

variable [DecidableEq ι] {M : InformationModel T} {N : InformationModel E} (D : Delivery M N)

/-- It is `i`'s turn to act for the program. -/
def Acting (i : ι) (h : E.History) (x : T.History) (d : D.Record) : Prop :=
  D.place h = some (x, d) ∧ D.turn d = some i

/-- An information state at which a player can act for the program. -/
def Own (i : ι) (info : N.InfoState i) : Prop :=
  ∃ h x d, D.Acting i h x d ∧ N.infoOf i h.trace = info

/-- The player is asked although it is out of the program. -/
def Aside (i : ι) (h : E.History) (x : T.History) (d : D.Record) : Prop :=
  D.place h = some (x, d) ∧ D.bystander d = some i

/-- An information state at which a player is asked although it is out. -/
def Out (i : ι) (info : N.InfoState i) : Prop :=
  ∃ h x d, D.Aside i h x d ∧ N.infoOf i h.trace = info

/-- The choice is not silence, and it does not send a choice of the program. -/
def Stray (i : ι) (info : N.InfoState i) (choice : N.Choice i info) : Prop :=
  choice ≠ D.silence i info ∧ (D.Own i info → ∀ way carried,
    D.omission i (D.view i info) ≠ some carried → D.play i info way carried ≠ choice)

/-- The passage can happen at the place `(x, d)`. -/
def Possible (x : T.History) (d : D.Record) (p : Passage T D.Record) : Prop :=
  (∃ h, D.place h = some (x, d) ∧ ¬ E.terminal h.state) ∧
    ((D.turn d = none ∧ p ∈ (D.passage d).support) ∨
      (∃ i, D.turn d = some i) ∧ (p = .stays (D.kept d) ∨ ∃ way, p = .moves (D.sent d way)))

/-- The probability that a program omits the choice that is late, at a history of the program. -/
def omitted (program : (i : ι) → M.BehavioralPolicy i) (x : T.History) (d : D.Record) : ℝ≥0∞ :=
  (D.late d).elim 0 fun i =>
    omits (D.omission i (M.infoOf i x.trace)) (program i (M.infoOf i x.trace))

/-- The reach weight of all histories with the same outline. -/
def reach [T.FiniteMovers] (program : (i : ι) → M.BehavioralPolicy i) (s : D.Spot) : ℝ≥0∞ :=
  ∑' x, {x | D.spot x = s}.indicator (M.historyReachWeight program) x

open Classical in
/-- The law of the program and the record after a player sent its choice. The omission is
left out. -/
def sending (program : (i : ι) → M.BehavioralPolicy i) (i : ι) (x : T.History)
    (next : T.History → D.Record) (place : D.Spot × D.Record) : ℝ≥0∞ :=
  ∑' choice, if D.omission i (M.infoOf i x.trace) = some choice then 0 else
    program i (M.infoOf i x.trace) choice *
      (x.follow (T.singletonJoint i choice.1)).map (fun y => (D.spot y, next y)) place

open Classical in
/-- How much of the weight of a history a passage brings to a place, if a share `rest` of what
is late is still unsent. -/
def flow (program : (i : ι) → M.BehavioralPolicy i) (rest : ℝ≥0∞) (d : D.Record) (x : T.History)
    (place : D.Spot × D.Record) : Passage T D.Record → ℝ≥0∞
  | .fails | .stays _ => 0
  | .moves next => (D.turn d).elim
      ((x.follow T.noop).map (fun y => (D.spot y, next y)) place) fun i =>
        D.sending program i x next place
  | .drops back next => if (D.spot (back x), next (back x)) = place then
      unsent rest (D.omitted program x d) else 0

/-- **The laws of a delivered game.** -/
structure Laws [T.FiniteMovers] [E.FiniteMovers] : Prop where
  /-- At most one player moves in the program. -/
  alone : ∀ {state i j}, T.active state i → T.active state j → i = j
  /-- At most one player moves in the delivered game. -/
  alone' : ∀ {state i j}, E.active state i → E.active state j → i = j
  /-- Both games start together, with nothing late. -/
  start : ∃ d, D.place E.initHistory = some (T.initHistory, d) ∧ D.late d = none ∧
    D.waited d = [] ∧ ∀ x, D.Fits x d → x = T.initHistory
  fits : ∀ {h x d}, D.place h = some (x, d) → D.Fits x d
  fits_spot : ∀ {x y d}, D.spot x = D.spot y → D.Fits x d → D.Fits y d
  /-- A record keeps what it knew about the program: if a passage leads to a record,
  then every history that fits the new record comes from one that fits the old one by
  the same passage. -/
  recalls : ∀ {x d p y y' d'}, D.Possible x d p → p.Leads x y d' → D.Fits y' d' →
    ∃ x' z, D.Fits x' d ∧ p.Leads x' z d' ∧ D.spot z = D.spot y'
  /-- A record learns only what matters. -/
  even : ∀ {x d p}, D.Possible x d p → p.Even D.spot fun x => D.Fits x d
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
    D.bystander d = none → ∀ profile, (N.runBehavioralFrom profile 1 h).map D.place =
      (D.passage d).bind fun p => p.arrive x (x.follow T.noop)
  /-- An automatic step moves the program only where the program moves by itself. -/
  chance : ∀ {x d next}, D.turn d = none → D.Possible x d (.moves next) → T.IsChance x.state
  /-- At a turn the player moves in both games. -/
  acting : ∀ {i h x d}, D.Acting i h x d →
    ¬ E.terminal h.state ∧ E.active h.state i ∧ ¬ T.terminal x.state ∧ T.active x.state i
  /-- A player that is out moves in the delivered game only. -/
  aside : ∀ {i h x d}, D.Aside i h x d →
    ¬ E.terminal h.state ∧ E.active h.state i ∧ D.turn d = none
  view_eq : ∀ {i h x d}, D.Acting i h x d → D.view i (N.infoOf i h.trace) = M.infoOf i x.trace
  key_eq : ∀ {i h x d}, D.Acting i h x d → D.key i (N.infoOf i h.trace) = D.keyOf d
  /-- Everyone sees a delivery that failed for good: no history after it looks as if the rules
  said what to do. -/
  visible : ∀ {h x d later final n i}, D.place h = some (x, d) → D.turn d = none →
    D.bystander d = none → later.prior = h → D.place later = none →
      E.ReachesWithin n later final →
        ¬ D.Own i (N.infoOf i final.trace) ∧ ¬ D.Out i (N.infoOf i final.trace)
  /-- A player knows when it has a turn. -/
  aware : ∀ {i h x d h' x' d'}, D.Acting i h x d → D.place h' = some (x', d') →
    N.infoOf i h'.trace = N.infoOf i h.trace → D.turn d' = some i
  /-- A player knows when it is out. -/
  aware_aside : ∀ {i h x d h' x' d'}, D.Aside i h x d → D.place h' = some (x', d') →
    N.infoOf i h'.trace = N.infoOf i h.trace → D.bystander d' = some i
  /-- At a turn a player knows what it knows in the program, and its key. -/
  tells : ∀ {i h x d h' x' d'}, D.Acting i h x d → D.Acting i h' x' d' →
    M.infoOf i x'.trace = M.infoOf i x.trace → D.keyOf d' = D.keyOf d →
      N.infoOf i h'.trace = N.infoOf i h.trace
  /-- A player that is out sees the same at every history with the same place. -/
  tells_aside : ∀ {i h x d h'}, D.Aside i h x d → D.place h' = some (x, d) →
    N.infoOf i h'.trace = N.infoOf i h.trace
  /-- The key names the player. -/
  owner : ∀ {i j h x d h' x' d'}, D.Acting i h x d → D.Acting j h' x' d' →
    D.keyOf d' = D.keyOf d → j = i
  /-- The key says nothing about the program that the player does not know from the
  program. -/
  knows : ∀ {i h x d h' x' d' y}, D.Acting i h x d → D.Acting i h' x' d' →
    D.keyOf d' = D.keyOf d → M.infoOf i y.trace = M.infoOf i x.trace → D.Fits y d'
  /-- Sending a choice makes it in the program. -/
  plays : ∀ {i h x d}, D.Acting i h x d → ∀ way choice,
    D.omission i (D.view i (N.infoOf i h.trace)) ≠ some choice →
      (h.follow (E.singletonJoint i (D.play i (N.infoOf i h.trace) way choice).1)).map D.place =
        (x.follow (T.singletonJoint i choice.1)).map fun y => some (y, D.sent d way y)
  /-- Silence leaves the program where it is. -/
  silent : ∀ {i h x d}, D.Acting i h x d →
    (h.follow (E.singletonJoint i (D.silence i (N.infoOf i h.trace)).1)).map D.place =
      PMF.pure (some (x, D.kept d x))
  /-- If a player that is out keeps silent, this is an automatic step. -/
  silent_aside : ∀ {i h x d}, D.Aside i h x d →
    (h.follow (E.singletonJoint i (D.silence i (N.infoOf i h.trace)).1)).map D.place =
      (D.passage d).bind fun p => p.arrive x (x.follow T.noop)
  /-- Anything else leaves the regular histories. -/
  strays : ∀ {i h x d}, D.Acting i h x d ∨ D.Aside i h x d → ∀ choice,
    D.Stray i (N.infoOf i h.trace) choice →
      ∀ later ∈ (h.follow (E.singletonJoint i choice.1)).support, D.place later = none
  /-- Only a late delivery can fail, and it does so in an automatic step. It fails for good only
  if the program offers no omission. -/
  fails : ∀ {x d}, D.Possible x d .fails → D.turn d = none ∧ D.bystander d = none ∧
    (∃ i, D.late d = some i) ∧ ∀ i info, D.omission i info = none
  /-- Only a late delivery is dropped, and then nothing is late. -/
  drops : ∀ {x d back next}, D.Possible x d (.drops back next) →
    D.turn d = none ∧ (∃ i, D.late d = some i) ∧ D.late (next (back x)) = none
  /-- Only the player whose turn it is can make a delivery late. -/
  punctual : ∀ {x d p y d' i}, D.Possible x d p → p.Leads x y d' → D.late d' = some i →
    D.late d = some i ∨ D.turn d = some i
  /-- While a delivery is late, nobody else has a turn. -/
  waits : ∀ {d i j}, D.late d = some i → D.turn d = some j → i = j
  /-- Where a passage leads does not depend on the history of the program, as long as
  something is late. -/
  steady : ∀ {x x' d p y y' r r'}, D.Possible x d p → D.Possible x' d p → p.Leads x y r →
    p.Leads x' y' r' → r = r' ∨ (D.late r = none ∧ D.late r' = none)
  /-- What is sent at a first chance arrives. -/
  arrives : ∀ {i h x d way y}, D.Acting i h x d → D.prompt (D.keyOf d) = some way →
    y ≠ T.initHistory → y.prior = x → D.late (D.sent d way y) = none
  /-- After its first chance a delivery is late. -/
  overdue : ∀ {i h x d}, D.Acting i h x d → D.prompt (D.keyOf d) = none → D.late d = some i
  /-- A player remembers its earlier chances. -/
  before_eq : ∀ {i h x d}, D.Acting i h x d → D.before (D.keyOf d) = D.waited d
  first : ∀ {i h x d way}, D.Acting i h x d → D.prompt (D.keyOf d) = some way → D.waited d = []
  /-- The turn began with a first chance. -/
  began : ∀ {i h x d}, D.Acting i h x d → D.prompt (D.keyOf d) = none →
    ∃ key ∈ D.waited d, (D.prompt key).isSome
  waited_kept : ∀ {i h x d}, D.Acting i h x d → D.waited (D.kept d x) = D.keyOf d :: D.waited d
  waited_stays : ∀ {x d next}, D.turn d = none → D.Possible x d (.stays next) →
    D.waited (next x) = D.waited d
  waited_moves : ∀ {x d next y}, D.Possible x d (.moves next) → y ≠ T.initHistory →
    y.prior = x → D.waited (next y) = []
  waited_drops : ∀ {x d back next}, D.Possible x d (.drops back next) →
    D.waited (next (back x)) = []
  /-- Until it sends something, the player who kept silent is the one who acts in the program. -/
  waiting : ∀ {h x d}, D.place h = some (x, d) → D.waited d ≠ [] →
    ∃ i, D.late d = some i ∧ ¬ T.terminal x.state ∧ T.active x.state i
  /-- If the player sent nothing, then dropping the delivery means that it omits its choice. -/
  dropped : ∀ {i x d back next}, D.Possible x d (.drops back next) → D.waited d ≠ [] →
    T.active x.state i → ∃ choice, D.omission i (M.infoOf i x.trace) = some choice ∧
      x.follow (T.singletonJoint i choice.1) = PMF.pure (back x)
  /-- A passage that forgets something about the program forgets only data that are independent
  of what it keeps. So the histories of the program keep their proportions, if they all occur with
  the record. -/
  mixes : ∀ {program : (i : ι) → M.BehavioralPolicy i},
    (∀ i (site : M.InformationSite i), FullSupport (program i site.1)) →
      ∀ {x d p}, D.Possible x d p → (∀ x, D.Fits x d → ∃ h y, D.place h = some (y, d) ∧
        D.spot y = D.spot x) → (∀ next, p ≠ .stays next) → ∀ rest ≤ 1, ∀ d', ∃ share,
        ∀ y, D.Fits y d' → ∑' x, {x | D.Fits x d}.indicator (fun x =>
          M.historyReachWeight program x * D.flow program rest d x (D.spot y, d') p) x =
            D.reach program (D.spot y) * share

/-- Whatever happens after the history, the player ends with the payoff `floor`. -/
def Lost {S : ExecutionProtocol ι} (payoff : S.History → ℝ) (floor : ℝ) (h : S.History) : Prop :=
  ∀ n later, S.ReachesWithin n h later → S.terminal later.state → payoff later = floor

/-- The payoffs of a delivered game: regular play pays what the program pays, and a
player who fails or breaks the rules gets a fixed payoff. Either the program offers an omission
that pays the same, or it always pays at least as much. -/
structure Stakes (D : Delivery M N) (source : ι → T.History → ℝ) (target : ι → E.History → ℝ)
    (floor : ι → ℝ) : Prop where
  pays : ∀ {i h x d}, D.place h = some (x, d) → E.terminal h.state → target i h = source i x
  spot : ∀ {i x y}, D.spot x = D.spot y → T.terminal x.state → source i x = source i y
  below : (∃ i info, D.omission i info = none) → ∀ {i x}, T.terminal x.state →
    floor i ≤ source i x
  omits : ∀ {i} {x : T.History} {choice}, T.active x.state i →
    D.omission i (M.infoOf i x.trace) = some choice →
      ∀ y ∈ (x.follow (T.singletonJoint i choice.1)).support, Lost (source i) (floor i) y
  drops : ∀ {i x d back next}, D.Possible x d (.drops back next) → D.late d = some i →
    Lost (source i) (floor i) (back x)
  aside : ∀ {i h x d}, D.Aside i h x d → Lost (target i) (floor i) h
  forfeits : ∀ {i h x d later}, D.place h = some (x, d) → later ≠ E.initHistory →
    later.prior = h → D.place later = none →
      (D.turn d = some i ∨ D.bystander d = some i ∨ (D.turn d = none ∧ D.late d = some i)) →
        Lost (target i) (floor i) later

variable {D}

/-- The share of what is to be sent that is still unsent after silence at the given chances. -/
def rest (lottery : D.Key → PMF (Option D.Way)) (keys : List D.Key) : ℝ≥0∞ :=
  (keys.map fun key => lottery key none).prod

theorem rest_le_one (lottery : D.Key → PMF (Option D.Way)) (keys : List D.Key) :
    rest lottery keys ≤ 1 := by
  induction keys with
  | nil => exact le_rfl
  | cons key keys ih => exact mul_le_one (PMF.coe_le_one _ _) ih

variable (D) in
/-- What a player does at a chance, if it plays the program and picks when and how to send by a
lottery that depends on the key. -/
def decide (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF (Option D.Way))
    (key : D.Key) (i : ι) (info : M.InfoState i) : PMF (Option (D.Way × M.Choice i info)) :=
  decision (rest lottery (D.before key)) (lottery key) (D.omission i info) (program i info)

variable (D) in
/-- The choice for a decision. -/
def respond (i : ι) (info : N.InfoState i) :
    Option (D.Way × M.Choice i (D.view i info)) → N.Choice i info
  | none => D.silence i info
  | some (way, choice) => D.play i info way choice

variable (D) in
open Classical in
/-- **What the rules say**: act for the program at a turn, and keep silent otherwise. -/
def carry (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF (Option D.Way))
    (i : ι) (info : N.InfoState i) : PMF (N.Choice i info) :=
  if D.Own i info then
    (D.decide program lottery (D.key i info) i (D.view i info)).map (D.respond i info)
  else PMF.pure (D.silence i info)

theorem carry_of_own {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} {i : ι} {info : N.InfoState i} (own : D.Own i info) :
    D.carry program lottery i info =
      (D.decide program lottery (D.key i info) i (D.view i info)).map (D.respond i info) :=
  ite_eq_left own

/-- A player that surely sends now, and omits nothing, sends the choice of the program. -/
theorem carry_of_sure {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} {i : ι} {info : N.InfoState i} (own : D.Own i info)
    (never : omits (D.omission i (D.view i info)) (program i (D.view i info)) = 0) {way : D.Way}
    (sure : lottery (D.key i info) = PMF.pure (some way)) :
    D.carry program lottery i info = (program i (D.view i info)).map (D.play i info way) := by
  rw [carry_of_own own, decide, decision_of_never never, sure, PMF.pure_bind, Option.elim_some,
    PMF.map_comp]
  rfl

variable (D) in
/-- The rules say what to do. -/
def Ruled (i : ι) (info : N.InfoState i) : Prop := D.Own i info ∨ D.Out i info

/-- The profile follows the rules. -/
def Plays (D : Delivery M N) (profile : (i : ι) → N.BehavioralPolicy i)
    (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF (Option D.Way)) : Prop :=
  ∀ i info, D.Ruled i info → profile i info = D.carry program lottery i info

variable (D) in
/-- The passage that a decision to keep silent or to send makes. -/
def act (d : D.Record) : Option D.Way → Passage T D.Record
  | none => .stays (D.kept d)
  | some way => .moves (D.sent d way)

variable (D) in
/-- The place after a decision at the place `(x, d)`. -/
def after (x : T.History) (d : D.Record) (i : ι) :
    Option (D.Way × M.Choice i (M.infoOf i x.trace)) → PMF (Option (T.History × D.Record))
  | none => PMF.pure (some (x, D.kept d x))
  | some (way, choice) =>
      (x.follow (T.singletonJoint i choice.1)).map fun y => some (y, D.sent d way y)

variable (D) in
/-- One step of the place, if everyone follows the rules. -/
def move (program : (i : ι) → M.BehavioralPolicy i) (lottery : D.Key → PMF (Option D.Way))
    (x : T.History) (d : D.Record) : PMF (Option (T.History × D.Record)) :=
  (D.turn d).elim ((D.passage d).bind fun p => p.arrive x (x.follow T.noop)) fun i =>
    (D.decide program lottery (D.keyOf d) i (M.infoOf i x.trace)).bind (D.after x d i)

theorem move_of_turn {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} {x : T.History} {d : D.Record} {i : ι}
    (turn : D.turn d = some i) : D.move program lottery x d =
      (D.decide program lottery (D.keyOf d) i (M.infoOf i x.trace)).bind (D.after x d i) := by
  rw [move, turn, Option.elim_some]

theorem move_of_idle {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} {x : T.History} {d : D.Record}
    (idle : D.turn d = none) : D.move program lottery x d =
      (D.passage d).bind fun p => p.arrive x (x.follow T.noop) := by
  rw [move, idle, Option.elim_none]

theorem Acting.own {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) : D.Own i (N.infoOf i h.trace) :=
  ⟨h, x, d, acts, rfl⟩

theorem Aside.out {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (asks : D.Aside i h x d) : D.Out i (N.infoOf i h.trace) :=
  ⟨h, x, d, asks, rfl⟩

variable [T.FiniteMovers] [E.FiniteMovers]

theorem Laws.possible_act (laws : D.Laws) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) (o : Option D.Way) : D.Possible x d (D.act d o) := by
  refine ⟨⟨h, acts.1, (laws.acting acts).1⟩, .inr ⟨⟨i, acts.2⟩, ?_⟩⟩
  cases o with
  | none => exact .inl rfl
  | some way => exact .inr ⟨way, rfl⟩

/-- The program is still running where a passage can move it. -/
theorem Laws.going (laws : D.Laws) {x : T.History} {d : D.Record} {next : T.History → D.Record}
    (possible : D.Possible x d (.moves next)) : ¬ T.terminal x.state := by
  cases turn : D.turn d with
  | none => exact (laws.chance turn possible).1
  | some i =>
      obtain ⟨⟨h, placed, _⟩, _⟩ := possible
      exact (laws.acting ⟨placed, turn⟩).2.2.1

/-- A choice of the program extends the program's history. -/
theorem Laws.prior_of_mem_follow (laws : D.Laws) {i : ι} {x y : T.History}
    (going : ¬ T.terminal x.state) (active : T.active x.state i)
    (choice : M.Choice i (M.infoOf i x.trace))
    (member : y ∈ (x.follow (T.singletonJoint i choice.1)).support) :
    y ≠ T.initHistory ∧ y.prior = x :=
  History.prior_of_mem_follow
    (M.legal_singletonJoint going (fun _ other => laws.alone other active) choice) member

/-- What one step of the place can be. -/
theorem Laws.exists_passage_of_mem (laws : D.Laws) {program : (i : ι) → M.BehavioralPolicy i}
    {lottery : D.Key → PMF (Option D.Way)} {h : E.History} {x : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state)
    {place : Option (T.History × D.Record)}
    (member : place ∈ (D.move program lottery x d).support) :
    ∃ p, D.Possible x d p ∧ (place = none ∧ p = .fails ∨
      ∃ y r, place = some (y, r) ∧ p.Leads x y r) := by
  cases turn : D.turn d with
  | none =>
      rw [move_of_idle turn, PMF.mem_support_bind_iff] at member
      obtain ⟨p, chosen, arrived⟩ := member
      have possible : D.Possible x d p := ⟨⟨h, placed, running⟩, .inl ⟨turn, chosen⟩⟩
      refine ⟨p, possible, ?_⟩
      cases place with
      | none => exact .inl ⟨rfl, Passage.eq_fails_of_none_mem_arrive arrived⟩
      | some place =>
          refine .inr ⟨place.1, place.2, rfl, Passage.leads_of_mem_arrive ?_ arrived⟩
          rintro next rfl y reached
          exact History.prior_of_mem_follow
            (T.noop_isLegal (laws.chance turn possible).1 (laws.chance turn possible).2) reached
  | some i =>
      have acts : D.Acting i h x d := ⟨placed, turn⟩
      rw [move_of_turn turn, PMF.mem_support_bind_iff] at member
      obtain ⟨_ | ⟨way, choice⟩, _, arrived⟩ := member
      · cases (PMF.mem_support_pure_iff _ _).mp arrived
        exact ⟨_, laws.possible_act acts none, .inr ⟨x, _, rfl, rfl, rfl⟩⟩
      · obtain ⟨y, reached, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp arrived
        obtain ⟨_, _, going, active⟩ := laws.acting acts
        have later := laws.prior_of_mem_follow going active choice reached
        exact ⟨_, laws.possible_act acts (some way), .inr ⟨y, _, rfl, later.1, later.2, rfl⟩⟩

/-- What the rules do to the place at a player's turn. -/
theorem Laws.carries (laws : D.Laws) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (acts : D.Acting i h x d) :
    ((D.carry program lottery i (N.infoOf i h.trace)).bind fun choice =>
        (h.follow (E.singletonJoint i choice.1)).map D.place) = D.move program lottery x d := by
  rw [carry_of_own acts.own, move_of_turn acts.2, laws.key_eq acts, PMF.bind_map]
  have moved : ∀ {info : M.InfoState i} (same : D.view i (N.infoOf i h.trace) = info),
      (D.decide program lottery (D.keyOf d) i (D.view i (N.infoOf i h.trace))).bind
          (fun decided => (h.follow (E.singletonJoint i
            (D.respond i (N.infoOf i h.trace) decided).1)).map D.place) =
        (D.decide program lottery (D.keyOf d) i info).bind fun decided =>
          decided.elim (PMF.pure (some (x, D.kept d x))) fun p =>
            (x.follow (T.singletonJoint i p.2.1)).map fun y => some (y, D.sent d p.1 y) := by
    rintro _ rfl
    refine bind_congr_on_support _ fun decided member => ?_
    rcases decided with _ | ⟨way, choice⟩
    · exact laws.silent acts
    · exact laws.plays acts way choice (mem_decision member).1
  refine (moved (laws.view_eq acts)).trans (congrArg _ (funext fun decided => ?_))
  rcases decided with _ | ⟨way, choice⟩ <;> rfl

/-- One step at a player's turn, whatever the profile. -/
theorem Laws.step_of_turn (laws : D.Laws) (profile : (i : ι) → N.BehavioralPolicy i) {i : ι}
    {h : E.History} {x : T.History} {d : D.Record}
    (asked : D.Acting i h x d ∨ D.Aside i h x d) :
    N.runBehavioralFrom profile 1 h = (profile i (N.infoOf i h.trace)).bind fun choice =>
      h.follow (E.singletonJoint i choice.1) := by
  obtain ⟨running, active⟩ : ¬ E.terminal h.state ∧ E.active h.state i :=
    asked.elim (fun acts => ⟨(laws.acting acts).1, (laws.acting acts).2.1⟩)
      fun asks => ⟨(laws.aside asks).1, (laws.aside asks).2.1⟩
  exact N.runBehavioralFrom_one_of_active profile running fun _ other => laws.alone' other active

/-- A player that is out has no turn. -/
theorem Laws.not_own_of_out (laws : D.Laws) {i : ι} {info : N.InfoState i} (out : D.Out i info) :
    ¬ D.Own i info := by
  rintro ⟨h, x, d, acts, here⟩
  obtain ⟨h', x', d', asks, here'⟩ := out
  have turn := laws.aware acts asks.1 (here'.trans here.symm)
  rw [(laws.aside asks).2.2] at turn
  cases turn

/-- What the rules do to the place, if somebody is asked. -/
theorem Laws.carries_of_asked (laws : D.Laws) (program : (i : ι) → M.BehavioralPolicy i)
    (lottery : D.Key → PMF (Option D.Way)) {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (asked : D.Acting i h x d ∨ D.Aside i h x d) :
    ((D.carry program lottery i (N.infoOf i h.trace)).bind fun choice =>
        (h.follow (E.singletonJoint i choice.1)).map D.place) = D.move program lottery x d := by
  rcases asked with acts | asks
  · exact laws.carries program lottery acts
  · rw [carry, ite_eq_right (laws.not_own_of_out asks.out), PMF.pure_bind,
      laws.silent_aside asks, move_of_idle (laws.aside asks).2.2]

omit [T.FiniteMovers] [E.FiniteMovers] in
theorem ruled_of_asked {i : ι} {h : E.History} {x : T.History} {d : D.Record}
    (asked : D.Acting i h x d ∨ D.Aside i h x d) : D.Ruled i (N.infoOf i h.trace) :=
  asked.imp Acting.own Aside.out

omit [T.FiniteMovers] [E.FiniteMovers] in
/-- Somebody is asked, or the step is automatic. -/
theorem asked_or_automatic {h : E.History} {x : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) : (∃ i, D.Acting i h x d ∨ D.Aside i h x d) ∨
      D.turn d = none ∧ D.bystander d = none := by
  cases turn : D.turn d with
  | some i => exact .inl ⟨i, .inl ⟨placed, turn⟩⟩
  | none =>
      cases asked : D.bystander d with
      | some i => exact .inl ⟨i, .inr ⟨placed, asked⟩⟩
      | none => exact .inr ⟨rfl, rfl⟩

/-- **One step of the delivered game**, if everyone follows the rules. -/
theorem Laws.step (laws : D.Laws) {profile : (i : ι) → N.BehavioralPolicy i}
    {program : (i : ι) → M.BehavioralPolicy i} {lottery : D.Key → PMF (Option D.Way)}
    (plays : D.Plays profile program lottery) {h : E.History} {x : T.History} {d : D.Record}
    (placed : D.place h = some (x, d)) (running : ¬ E.terminal h.state) :
    (N.runBehavioralFrom profile 1 h).map D.place = D.move program lottery x d := by
  rcases asked_or_automatic placed with ⟨i, asked⟩ | ⟨idle, nobody⟩
  · rw [laws.step_of_turn profile asked, plays i _ (ruled_of_asked asked), PMF.map_bind]
    exact laws.carries_of_asked program lottery asked
  · rw [laws.passes placed running idle nobody, move_of_idle idle]

end Delivery

end GameTheory.Protocol.InformationModel
