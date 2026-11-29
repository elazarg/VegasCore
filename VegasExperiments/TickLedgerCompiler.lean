module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerGame
public import Vegas.Game.GraphForfeit
public import Vegas.Game.RevealService
public import Vegas.Pending.ReactiveCanonicalDecision
public import Vegas.Compile.PrescribedProfile
public import Vegas.Pending.EffectiveOpening
public import Vegas.Game.IntendedSourceProfile

@[expose] public section

/-! # Typed event graph contracts and clients on the tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Interaction
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : EventGraph Player L}

local notation "App" => EventGraphRuntime.State graph
local notation "Call" => WitnessedSubmission graph
local notation "Packet" => WitnessedPacket graph

abbrev eventApplication (timeouts : EventTimeouts graph) :=
  reactiveApplication timeouts (fun _ _ => PMF.pure ∅)

/-- A watcher may relay authenticated copies. This compiler uses on-chain
forfeiture and does not give watchers the right to author player calls. -/
abbrev WireBody (graph : EventGraph Player L) := Option (WitnessedPacket graph)

def playerMessage {Watcher : Type}
    (envelope : TickLedger.Envelope Player Watcher (WireBody graph)) :
    Option (Message Player Packet) :=
  match envelope.sender with
  | .inr _ => none
  | .inl player => envelope.payload.body.map fun packet => ⟨(player, envelope.id.2), packet⟩

/-- Ideal commitment registration is private to the sender. Only the
authenticated call, issued credential and available evidence enter gossip. -/
def encode {Watcher : Type} (timeouts : EventTimeouts graph) :
    TickLedger.AdmissionCodec Player Watcher Call (WireBody graph) App :=
  fun app author known call => match author with
  | .inr _ => (app, none)
  | .inl who =>
      let registered := (eventApplication timeouts).submit app who call
      (registered, some ((eventApplication timeouts).packet registered who
        (known.filterMap playerMessage) call))

theorem encode_player_public {Watcher : Type} (timeouts : EventTimeouts graph)
    (app : App) (who : Player) (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (call : Call) :
    (encode timeouts app (.inl who) known call).1.publicView = app.publicView :=
  reactiveApplication_submit_publicView timeouts (fun _ _ => PMF.pure ∅) app who call

theorem encode_player_other {Watcher : Type} (timeouts : EventTimeouts graph)
    (app : App) (who observer : Player) (different : observer ≠ who)
    (known : List (TickLedger.Envelope Player Watcher (WireBody graph))) (call : Call) :
    (encode timeouts app (.inl who) known call).1.playerView observer =
      app.playerView observer := by
  change (submitStep (call.call.register app who) who call.call.packet).playerView observer = _
  rw [submitStep_playerView_other _ _ _ different, call.call.register_other _ _ _ different]

/-- An admitted player call carries the readiness token available before
transport, even when it is canonically published several slots later. -/
theorem encode_player_token {Watcher : Type} (timeouts : EventTimeouts graph)
    (app : App) (who : Player) (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (call : Call) :
    ((encode timeouts app (.inl who) known call).2.bind WitnessedPacket.token) =
      app.publicView.tokenFor call.call.packet :=
  reactiveApplication_packet_token timeouts (fun _ _ => PMF.pure ∅) app who
    (known.filterMap playerMessage) call

/-- A private opening value does not enter a commitment's wire body. Any
certificate exposed with a call has to come from its evidence request. -/
theorem encode_without_evidence {Watcher : Type} (timeouts : EventTimeouts graph)
    (app : App) (who : Player) (known : List (TickLedger.Envelope Player Watcher (WireBody graph)))
    (call : Submission graph) :
    (encode timeouts app (.inl who) known ⟨call, .none⟩).2 =
      some ⟨call.packet, none, app.publicView.tokenFor call.packet⟩ :=
  congrArg some (reactiveApplication_packet_none timeouts (fun _ _ => PMF.pure ∅)
    app who (known.filterMap playerMessage) call)

def accept {Watcher : Type} (timeouts : EventTimeouts graph) (_slot : Nat) (app : App)
    (envelope : TickLedger.Envelope Player Watcher (WireBody graph)) : Option App :=
  (playerMessage envelope).bind
    ((eventApplication timeouts).handle app)

theorem accept_no_token {Watcher : Type} (timeouts : EventTimeouts graph) (slot : Nat)
    (app : App) (envelope : TickLedger.Envelope Player Watcher (WireBody graph))
    (unissued : (envelope.payload.body.bind WitnessedPacket.token).isNone = true) :
    accept timeouts slot app envelope = none := by
  rcases envelope with ⟨⟨author, serial⟩, ⟨fee, body⟩⟩
  cases author with
  | inr watcher => rfl
  | inl who =>
      cases body with
      | none => rfl
      | some packet =>
          change packet.token.isNone = true at unissued
          have absent : packet.token = none := Option.isNone_iff_eq_none.mp unissued
          change ((eventApplication timeouts).handle app ⟨(who, serial), packet⟩) = none
          rw [reactiveApplication_handle_of_not_tokenValid]
          simp [WitnessedPacket.tokenValid, absent]

def serviceEvent (timeouts : EventTimeouts graph) (event : graph.EventId) (app : App) : PMF App :=
  let command := if (graph.actor? event).isSome then
    EnvironmentCommand.expire event else .executeSample event
  (eventApplication timeouts).environment app command

def advance (timeouts : EventTimeouts graph) (slot : Nat) (app : App) : PMF App :=
  (List.finRange graph.order.eventCount).foldl
    (fun law event => law.bind (serviceEvent timeouts event)) (PMF.pure {app with clock := slot})

def contract {Watcher : Type} (initial : PMF App) (timeouts : EventTimeouts graph) :
    TickLedger.Contract Player Watcher Call (WireBody graph) App where
  initial := initial
  encode := encode timeouts
  accept := accept timeouts
  advance := advance timeouts

variable {Builder Watcher : Type} [DecidableEq Builder] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher]

abbrev Ledger (graph : EventGraph Player L) :=
  TickLedger.Service Player Builder Watcher (WitnessedSubmission graph) (WireBody graph)

variable (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

def compiledContract :=
  contract (Watcher := Watcher) (serviceInitialDistribution setup setup.informationDependencies)
    timeouts

abbrev game :=
  TickLedger.information service (compiledContract (Watcher := Watcher) setup timeouts)
    EventGraphRuntime.State.publicView EventGraphRuntime.State.playerView

/-- Off the intended menu clients disclose any available opening and use
the source graph's total binding policy. -/
def sourceClients (intended : Profile setup.intendedModel.behavioralSignature) :
    setup.informationGraph.BehavioralProfile :=
  let admission := CommitmentInterface.forfeiture setup.program
  let extended := setup.intendedSourceProfile admission intended
  effectiveOpening (compilePrescribedProfile setup.program setup.informationDependencies
    (setup.decodeBehavioralProfile admission extended))

local notation "Graph" => setup.informationGraph
local notation "LocalView" => TickLedger.PlayerView Player Builder Watcher (WireBody Graph)
  (PublicView Graph) (PlayerView Graph)
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission Graph)

/-- Only a canonical submission made at the ready event stores a choice for
retry. A prior wait, relay or invalid call leaves the choice open. -/
def retrySubmission (who : Player) (event : (Graph).EventId)
    (entry : Option LocalView × Option Move) :
    Option (Nat × WitnessedSubmission Graph) := by
  classical
  exact match entry with
  | (some view, some (.send price call)) =>
      if view.publicState.ownTurn? who = some event ∧
          ∃ action : (Graph).Action event,
            (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
              who event action view.privateState).transmission = some call then
        some (price, call)
      else none
  | _ => none

/-- Draw a source move at the first ready observation with no recorded
canonical submission. Retries reuse the first recorded canonical choice. -/
def request (reference : (Graph).BehavioralProfile)
    (fee : Player → Nat) (who : Player)
    (info : (game setup timeouts service).InfoState who) : PMF Move := by
  classical
  let wait : PMF Move := PMF.pure .wait
  exact match info.1 with
  | none => wait
  | some view =>
      let playerView := view.privateState
      match view.publicState.ownTurn? who with
      | none => wait
      | some event =>
          if same : playerView.who = who then
            if owner : (Graph).actor? event = some who then
              let observed := same ▸ playerView.observation
              if active : who ∉ observed.defaulted then
                match info.2.findSome? (retrySubmission setup timeouts who event) with
                | some (price, call) => PMF.pure (.send price call)
                | none =>
                    (reference who event owner observed active).map fun choice =>
                      let call := canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
                        who event choice playerView
                      call.transmission.elim .wait (.send (fee who))
              else wait
            else wait
          else wait

/-- A retry retains its private submission and fee. -/
theorem request_of_recorded_submission (reference : (Graph).BehavioralProfile)
    (fee : Player → Nat) (who : Player) (info : (game setup timeouts service).InfoState who)
    (view : LocalView) (event : (Graph).EventId)
    (price : Nat) (call : WitnessedSubmission Graph)
    (observes : info.1 = some view) (ready : view.publicState.ownTurn? who = some event)
    (owned : (Graph).actor? event = some who) (identity : view.privateState.who = who)
    (active : who ∉ (identity ▸ view.privateState.observation :
      (Graph).PlayerObservation who).defaulted)
    (recorded : info.2.findSome? (retrySubmission setup timeouts who event) = some (price, call)) :
    request setup timeouts service reference fee who info = PMF.pure (.send price call) := by
  simp only [request, observes, ready, dite_eq_left identity, dite_eq_left owned,
    dite_eq_left active, recorded]

/-- Compile to a policy on the tick game's actual unrestricted menu. -/
def compile (intended : Profile setup.intendedModel.behavioralSignature)
    (fee : Player → Nat) : Profile (game setup timeouts service).behavioralSignature := by
  intro who info
  by_cases active : info.1.any (fun view => view.clock < service.settle) = true
  · exact (request setup timeouts service (sourceClients setup intended)
      fee who info).map (fun move => ⟨some move, active.symm⟩)
  · exact PMF.pure ⟨none, (Bool.eq_false_of_not_eq_true active).symm⟩

abbrev History := (TickLedger.protocol service
  (compiledContract (Watcher := Watcher) setup timeouts)).History

def readConfig (app : Option (EventGraphRuntime.State setup.informationGraph)) :
    Option (Config Player L setup.program.terminalCtx) :=
  app.bind fun state =>
    if done : state.config.cut.Terminal then
      some (setup.graphReadout setup.informationDependencies ⟨state.config, done⟩)
    else none

def readout (history : History setup timeouts service) :
    Option (Config Player L setup.program.terminalCtx) :=
  readConfig setup (history.state.map TickLedger.State.app)

variable {Parameter : Type} (parameter : State L setup.context → Parameter)
  (utility : Parameter × PublicOutcome setup.program → Player → ℝ) (forfeit : ℝ)

def settledPayoff (outcome : Option (Config Player L setup.program.terminalCtx))
    (who : Player) : ℝ :=
  outcome.elim 0 fun terminal => forfeitUtility setup.program forfeit utility
    (setup.parameterOutcome parameter terminal) who

theorem settledPayoff_readout (history : History setup timeouts service) (who : Player) :
    settledPayoff setup parameter utility forfeit (readout setup timeouts service history) who =
      history.state.elim 0 (fun world => setup.graphForfeitConfigPayoff
        setup.informationDependencies parameter utility forfeit world.app.config who) := by
  cases reached : history.state with
  | none => simp [readout, reached, readConfig, settledPayoff]
  | some world =>
      simp only [readout, reached, Option.map_some, readConfig, Option.bind_some,
        Option.elim_some, SourceProgram.Setup.graphForfeitConfigPayoff]
      split <;> rfl

end VegasExperiments.TickLedgerCompiler
