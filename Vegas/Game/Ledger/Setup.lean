module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Equilibrium.RestrictedContinuation
public import Interaction.Menu.Evaluation
public import Vegas.Game.Program.Continuation
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Ledger.Menu.BoundedValues
public import Vegas.Ledger.Menu.Compiled
public import Vegas.Source.Choice.AttemptBehavioral
public import Vegas.Ledger.Builder.Timely

@[expose] public section

/-! # The ledger of a program

A `Vegas.LedgerSetup` fixes everything about the ledger game of a program except the utilities
and the audit: the program with its initial law, a deadline for every event, the rule for what
leaks from the pool, bounds on messages, and a builder with a horizon. The builder keeps the
timeliness conditions of `Vegas.Ledger.Builder.Timely`, with reaction bounds `delay` and inclusion
bounds `bound` that leave room before every deadline.

Concrete builders, with the proof that they are timely on every history, belong to the instances.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

/-- The ledger of a program: the
program setup, the configured deadlines of its program-order graph,
passive leak rule and message bounds, with the compiler's side
conditions on them, and a timely builder up to
a fixed horizon, with bounds that fit every configured deadline. -/
structure LedgerSetup (Player : Type) [DecidableEq Player] (L : IExpr)
    [IExpr.ResultTypes L] where
  setup : Setup (Player := Player) (L := L)
  /-- The configured deadline duration of each event, counted by the ledger
  from the clock at which the event became ready. -/
  duration : setup.programOrderGraph.EventId → Nat
  leaks : MessageNetwork.LeakRule Player (EnvelopeContent setup.programOrderGraph)
  bounds : MessageBounds setup.programOrderGraph
  /-- Every binding value the source can choose has a ledger message form. -/
  values : bounds.CoversBindingValues
  /-- Every supported initial binding table fits the candidate catalogue. -/
  initialValues : ∀ state ∈ (initialDistribution setup).support,
    bounds.CandidateValues state
  /-- The candidate catalogue has a slot for every event. -/
  capacity : setup.programOrderGraph.order.eventCount ≤ bounds.candidateCount
  /-- The number of builder rounds. -/
  horizon : Nat
  /-- The public scheduler: activations, inclusions, clock, sampling and expiry. -/
  builder : (application setup ⟨duration⟩ leaks).Builder
  /-- Per-event reaction bound: slots before the owner's first activation. -/
  delay : setup.programOrderGraph.EventId → Nat
  /-- Per-event inclusion bound for an owner's sole packet. -/
  bound : setup.programOrderGraph.EventId → Nat
  timely : TimelyBuilder ⟨duration⟩ leaks
    (initialDistribution setup)
    horizon builder delay bound
  /-- Every owned event's reaction and inclusion fit before its configured
  deadline. -/
  meets : MeetsDeadlines ⟨duration⟩ delay bound
  /-- The prior over initial states is finitely supported. -/
  initialFinite : setup.FiniteInitialSupport
  /-- The leak rule branches finitely. -/
  leaksFinite : leaks.FiniteSupport
  /-- The builder branches finitely. -/
  schedulerFinite : ∀ past view, (builder past view).support.Finite

attribute [instance] LedgerSetup.initialFinite LedgerSetup.leaksFinite

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace LedgerSetup

variable (ledger : LedgerSetup Player L)

/-- The ledger with the deadlines and the leaks of the setup. -/
abbrev app := application ledger.setup ⟨ledger.duration⟩ ledger.leaks

/-- All of the ledger's nature branches finitely: the prior, the leak rule and
the builder. -/
instance finiteNature :
    ledger.app.FiniteNature (initialDistribution ledger.setup) ledger.builder where
  initial_finite := ledgerInitialDistribution_support_finite ledger.setup
    ledger.setup.programOrderDependencies
  builder_finite := ledger.schedulerFinite

/-- The bounded raw response menu: every ledger response within the ledger's
message bounds. -/
abbrev rawMenu [Fintype Player] : ledger.app.ResponseMenu :=
  ledger.bounds.rawMenu ⟨ledger.duration⟩ ledger.leaks

/-- The complete control and traffic at settlement, with arbitrary ledger policies. -/
def unrestrictedGame : GameForm Player where
  sig := { Strategy := fun _ => ledger.app.Policy, Outcome := ledger.app.ProtocolState }
  play profile := (ledger.app.roundsFrom (initialDistribution ledger.setup) ledger.builder profile
    ledger.horizon).map ledger.app.finished

/-- The complete behavioral game in a supplied response menu. -/
abbrev gameForm [Finite Player] (menu : ledger.app.ResponseMenu) :=
  menu.gameForm (initialDistribution ledger.setup) ledger.horizon ledger.builder

/-- Complete ledger history law under the ledger's builder and round horizon. -/
def run [Finite Player] (menu : ledger.app.ResponseMenu)
    (profile : Profile (ledger.gameForm menu).sig) :=
  menu.run (initialDistribution ledger.setup) ledger.horizon ledger.builder profile

/-- Ledger policies as strategies of a response menu. Where the menu does not admit what a
policy sends, the player sends something else. -/
abbrev restrict (menu : ledger.app.ResponseMenu) (players : Profile ledger.unrestrictedGame.sig) :
    Profile (menu.information (initialDistribution ledger.setup) ledger.horizon
      ledger.builder).behavioralSignature := fun who =>
  menu.restrictPolicy (initialDistribution ledger.setup) ledger.horizon ledger.builder who
    (players who)

/-- The menu admits everything that these policies send, as long as a player has followed its
own. -/
abbrev Admits (menu : ledger.app.ResponseMenu) (players : Profile ledger.unrestrictedGame.sig) :
    Prop :=
  ∀ who, menu.AdmitsPlay (initialDistribution ledger.setup) ledger.horizon ledger.builder who
    (players who)

/-- In a menu that admits them, policies reach the same final states as without a menu. -/
theorem run_restrict [Finite Player] (menu : ledger.app.ResponseMenu)
    (players : Profile ledger.unrestrictedGame.sig) (covered : ledger.Admits menu players) :
    (ledger.run menu (ledger.restrict menu players)).map ExecutionProtocol.History.state =
      ledger.unrestrictedGame.play players :=
  menu.run_restrict_eq_roundsFrom _ _ _ _ covered

variable (admission : AdmissionRules ledger.setup.program)

/-- The game with disqualification of the ledger's program, under the supplied admission rule. -/
abbrev disqualificationModel := ledger.setup.disqualificationModel admission

/-- **The turn-counted clients** of a source profile: each player follows the turn-counted
policy of its attempt-normalized source policy (`Vegas.compiledClient`). -/
abbrev clients {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    Profile ledger.unrestrictedGame.sig :=
  compiledClient ledger.setup ledger.setup.programOrderDependencies ledger.duration
    ledger.leaks ledger.bound turns timing
    (normalizeAttemptProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission source))

/-- The clients that act at their first turn. -/
def unrestrictedClients (turns : Nat)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    Profile ledger.unrestrictedGame.sig :=
  ledger.clients admission (firstTurnTiming (turns := turns)) source

/-- The clients as strategies of a response menu. -/
def clientProfile (menu : ledger.app.ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) :
    Profile (menu.information (initialDistribution ledger.setup) ledger.horizon
      ledger.builder).behavioralSignature :=
  ledger.restrict menu (ledger.clients admission timing source)

/-- The menu admits what the clients send, for every source profile. -/
abbrev AdmitsClients (menu : ledger.app.ResponseMenu) {turns : Nat}
    (timing : TurnTiming ledger.setup.programOrderGraph turns) : Prop :=
  ∀ source, ledger.Admits menu (ledger.clients admission timing source)

/-- Each player's client depends only on its own source policy. -/
theorem clients_congr {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    {source other : Profile (ledger.disqualificationModel admission).behavioralSignature}
    {who : Player} (same : source who = other who) :
    ledger.clients admission timing source who = ledger.clients admission timing other who := by
  unfold clients compiledClient Ledger.turnPolicy Ledger.turnFamily
    Ledger.referenceTurn Ledger.referencePolicy compileEventProfile
  simp only [normalizeAttemptProfile, normalizeAttemptProfileFrom,
    Setup.decodeBehavioralProfile, same]

/-- The clients of a unilateral source deviation are a unilateral deviation of the clients. -/
theorem clients_update {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player)
    (alternative : (ledger.disqualificationModel admission).BehavioralPolicy who) :
    Profile.update (ledger.clients admission timing source) who
        (ledger.clients admission timing (Profile.update source who alternative) who) =
      ledger.clients admission timing (Profile.update source who alternative) := by
  funext other
  by_cases same : other = who
  · subst other
    exact Profile.update_same ..
  · rw [Profile.update_of_ne _ _ same]
    exact ledger.clients_congr admission timing (Profile.update_of_ne _ _ same).symm

/-- The same for the clients as strategies of a menu. -/
theorem clientProfile_update (menu : ledger.app.ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.programOrderGraph turns)
    (source : Profile (ledger.disqualificationModel admission).behavioralSignature) (who : Player)
    (alternative : (ledger.disqualificationModel admission).BehavioralPolicy who) :
    Profile.update (ledger.clientProfile admission menu timing source) who
        (ledger.clientProfile admission menu timing (Profile.update source who alternative) who) =
      ledger.clientProfile admission menu timing (Profile.update source who alternative) := by
  funext other
  by_cases same : other = who
  · subst other
    exact Profile.update_same ..
  · rw [Profile.update_of_ne _ _ same]
    exact congrArg (menu.restrictPolicy _ _ _ other)
      (ledger.clients_congr admission timing (Profile.update_of_ne _ _ same).symm)

end LedgerSetup

end Vegas
