module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveResponseEvaluation
public import Vegas.Game.Program.Continuation
public import Vegas.Game.Ledger.TurnPolicy
public import Vegas.Ledger.Menu.BoundedValues
public import Vegas.Ledger.Menu.Compiled
public import Vegas.Source.DisclosureBehavioral
public import Vegas.Ledger.Builder.Timely

@[expose] public section

/-! # The ledger of a program

A `Vegas.LedgerSetup` fixes everything about the ledger game of a program except the utilities
and the audit: the program with its initial law, a deadline for every event, the rule for what
leaks from the pool, bounds on messages, and a builder with a horizon. The builder keeps the
timeliness contract of `Vegas.Ledger.Builder.Timely`, with reaction bounds `delay` and inclusion
bounds `bound` that leave room before every deadline.

Concrete builders, with the proof that they are timely on every history, belong to the instances.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol Interaction Ledger

/-- The ledger of a program: the
program setup, the configured deadlines of its source information graph,
passive observation rule and message bounds, with the compiler's side
conditions on them, and a timely builder up to
a fixed horizon, with bounds that fit every configured deadline. -/
structure LedgerSetup (Player : Type) [DecidableEq Player] (L : IExpr)
    [IExpr.ResultTypes L] where
  setup : Setup (Player := Player) (L := L)
  /-- The configured deadline duration of each event, counted by the ledger
  from the clock at which the event became ready. -/
  duration : setup.informationGraph.EventId → Nat
  leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)
  bounds : MessageBounds setup.informationGraph
  /-- Every binding value the source can choose has a ledger message form. -/
  values : bounds.CoversBindingValues
  /-- Every supported initial binding table fits the candidate catalogue. -/
  initialValues : ∀ state ∈ (initialDistribution setup).support,
    bounds.CandidateValues state
  /-- The candidate catalogue has a slot for every event. -/
  capacity : setup.informationGraph.order.eventCount ≤ bounds.candidateCount
  /-- The number of builder rounds. -/
  horizon : Nat
  /-- The public scheduler: activations, inclusions, clock, sampling and expiry. -/
  builder : (application setup ⟨duration⟩ leaks).Builder
  /-- Per-event reaction bound: slots before the owner's first activation. -/
  delay : setup.informationGraph.EventId → Nat
  /-- Per-event inclusion bound for an owner's sole packet. -/
  bound : setup.informationGraph.EventId → Nat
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

/-- All of the ledger's nature branches finitely: the prior, the leak rule and
the builder. -/
instance finiteNature :
    (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).FiniteNature
      (initialDistribution ledger.setup) ledger.builder where
  initial_finite := ledgerInitialDistribution_support_finite ledger.setup
    ledger.setup.informationDependencies
  builder_finite := ledger.schedulerFinite

/-- The bounded raw response menu: every ledger response within the ledger's
message bounds. -/
abbrev rawMenu [Fintype Player] :
    (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu :=
  ledger.bounds.rawMenu ⟨ledger.duration⟩ ledger.leaks

/-- The complete behavioral game in a supplied response menu. -/
abbrev gameForm [Finite Player]
    (menu : (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu) :=
  menu.gameForm (initialDistribution ledger.setup) ledger.horizon ledger.builder

/-- Complete ledger history law under the ledger's builder and round horizon. -/
def run [Finite Player]
    (menu : (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu)
    (profile : Profile (ledger.gameForm menu).sig) :=
  menu.run (initialDistribution ledger.setup) ledger.horizon ledger.builder profile

variable (admission : CommitmentInterface ledger.setup.program)

/-- The source information model of the ledger's program, at its supplied commitment
admission interface. -/
abbrev sourceModel := ledger.setup.informationModel admission

/-- **The turn-counted clients** of a source profile in a response menu: each
player follows the turn-counted policy of its disclosure-normalized source
policy, completed by silence after its own off-policy responses
(`Vegas.compiledClient`). -/
def clientProfile
    (menu : (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) :
    Profile (menu.information (initialDistribution ledger.setup) ledger.horizon
      ledger.builder).behavioralSignature := fun who =>
  menu.restrictPolicy (initialDistribution ledger.setup) ledger.horizon
    ledger.builder who
    (compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks ledger.bound turns timing
      (normalizeDisclosureProfile ledger.setup.program
        (ledger.setup.decodeBehavioralProfile admission
          source)) who)

/-- A ledger client depends only on its owner’s source strategy. -/
theorem clientPolicy_congr {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (profile other : BehavioralProfile ledger.setup.program) (who : Player)
    (same : profile who = other who) :
    compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
      ledger.leaks ledger.bound turns timing profile who =
      compiledClient ledger.setup ledger.setup.informationDependencies ledger.duration
        ledger.leaks ledger.bound turns timing other
        who := by
  unfold compiledClient Ledger.clientPolicy Ledger.turnPolicy
    Ledger.turnFamily Ledger.referenceOpportunity
    Ledger.referencePolicy
      compileEventProfile
  rw [same]

/-- Each player's client depends only on its own source policy. -/
theorem clientProfile_congr
    (menu : (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (source other : Profile (ledger.sourceModel admission).behavioralSignature) (who : Player)
    (same : source who = other who) :
    ledger.clientProfile admission menu timing source who = ledger.clientProfile admission menu
      timing other who := by
  have decoded : normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission
        source) who =
    normalizeDisclosureProfile ledger.setup.program
      (ledger.setup.decodeBehavioralProfile admission
        other) who := by
    simp only [normalizeDisclosureProfile, normalizeDisclosureProfileFrom,
      Setup.decodeBehavioralProfile, same]
  exact congrArg (menu.restrictPolicy (initialDistribution ledger.setup) ledger.horizon
    ledger.builder who) (clientPolicy_congr ledger timing _ _ who decoded)

/-- The clients of a unilateral source deviation are a unilateral deviation of
the clients. -/
theorem clientProfile_update
    (menu : (application ledger.setup ⟨ledger.duration⟩ ledger.leaks).ResponseMenu)
    {turns : Nat} (timing : TurnTiming ledger.setup.informationGraph turns)
    (source : Profile (ledger.sourceModel admission).behavioralSignature) (who : Player)
    (alternative : (ledger.sourceModel admission).BehavioralPolicy who) :
    Profile.update (ledger.clientProfile admission menu timing source) who
        (ledger.clientProfile admission menu timing (Profile.update source who alternative) who) =
      ledger.clientProfile admission menu timing (Profile.update source who alternative) := by
  funext other
  by_cases same : other = who
  · subst other
    simp only [Profile.update, Function.update_self]
  · simp only [Profile.update, Function.update_of_ne same]
    exact ledger.clientProfile_congr admission menu timing _ _ other (by
      simp only [Function.update_of_ne same])

end LedgerSetup

end Vegas
