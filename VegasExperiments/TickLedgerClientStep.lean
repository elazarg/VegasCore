module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerCompiler

@[expose] public section

/-! # The raw request law of the compiled behavioral profile -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L)) (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

local notation "Graph" => setup.informationGraph
local notation "World" => TickLedger.State Player Builder Watcher (WireBody Graph)
  (EventGraphRuntime.State Graph)
local notation "contract" => compiledContract (Watcher := Watcher) setup timeouts
local notation "protocol" => TickLedger.protocol service (contract)
local notation "model" => game setup timeouts service

variable (intended : Profile setup.intendedModel.behavioralSignature) (fee : Player → Nat)

/-- At a slot where the application assigns no turn to a player, that
compiled local policy waits regardless of observed network traffic. -/
theorem compiled_request_wait
    (state : World) (trace : (protocol).Trace (some state)) (who : Player)
    (idle : state.app.publicView.ownTurn? who = none) :
    request setup timeouts service (sourceClients setup intended) fee who
      ((model).infoOf who trace) = PMF.pure TickLedger.Request.wait := by
  have view : ((model).infoOf who trace).1 =
      TickLedger.localView service (contract) State.publicView State.playerView who (some state) :=
    TickLedger.current_view service (contract) State.publicView State.playerView who trace
  simp only [request, view, TickLedger.localView, Option.map_some, idle]

/-- At a running initialized slot, execution uses the joint law of the
compiled clients' actual raw requests. The dependent menu carries only a
legality proof and does not alter the request law. -/
theorem compiled_step_bind
    (state : World) (trace : (protocol).Trace (some state))
    (running : state.clock < service.settle)
    {Outcome : Type} (read : (protocol).State → PMF Outcome) :
    (((model).runBehavioralFrom (compile setup timeouts service intended fee) 1
      ⟨some state, trace⟩).bind (fun history => read history.state)) =
      (independentProduct fun who => request setup timeouts service
        (sourceClients setup intended) fee who ((model).infoOf who trace)).bind
          (fun joint => (TickLedger.tick service (contract) state joint).bind
            (fun next => read (some next))) := by
  let profile := compile setup timeouts service intended fee
  have openSlot : ¬ (protocol).terminal (some state) := Nat.not_le_of_lt running
  let requestLaw (who : Player) := request setup timeouts service
    (sourceClients setup intended) fee who ((model).infoOf who trace)
  let choices (who : Player) := profile who ((model).infoOf who trace)
  let unpack (who : Player) (choice : (model).Choice who ((model).infoOf who trace)) :=
    choice.1.getD TickLedger.Request.wait
  have choicesLaw (who : Player) : (choices who).map (unpack who) = requestLaw who := by
    have current := TickLedger.current_view service (contract) State.publicView
      State.playerView who trace
    have acts : (((model).infoOf who trace).1.any
        (fun view => view.clock < service.settle)) = true := by
      rw [show ((model).infoOf who trace).1 =
        TickLedger.localView service (contract) State.publicView State.playerView who
          (some state) from current]
      exact decide_eq_true running
    change (compile setup timeouts service intended fee who ((model).infoOf who trace)).map
      (unpack who) = _
    rw [compile, dite_eq_left acts, PMF.map_comp]
    exact PMF.map_id _
  have draft :
      ((model).runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
          (fun history => read history.state) =
        (independentProduct choices).bind fun drawn =>
          (TickLedger.tick service (contract) state (fun who => unpack who (drawn who))).bind
            (fun next => read (some next)) := by
    rw [(model).runBehavioralFrom_succ_of_not_terminal profile 0 openSlot,
      PMF.bind_bind, (model).behavioralJoint_eq_independentProduct profile trace openSlot,
      PMF.bind_map]
    apply bind_congr_on_support _
    intro drawn _
    simp only [Function.comp_apply]
    rw [bindOnSupport_bind]
    calc
      _ = ((protocol).step (some state)
          ((model).legalJointOfChoices trace openSlot drawn)).bind read := by
        apply bindOnSupport_eq_bind_of_eq_on_support
        intro reached supported
        rw [InformationModel.runBehavioralFrom, ExecutionProtocol.runRandomizedFor_zero,
          PMF.pure_bind]
        rfl
      _ = _ := by
        change ((TickLedger.tick service (contract) state
          (fun who => unpack who (drawn who))).map some).bind read = _
        rw [PMF.bind_map]
        rfl
  change ((model).runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
    (fun history => read history.state) = _
  rw [draft]
  calc
    _ = ((independentProduct choices).map (fun drawn who => unpack who (drawn who))).bind
        (fun joint => (TickLedger.tick service (contract) state joint).bind
          (fun next => read (some next))) := by rw [PMF.bind_map]; rfl
    _ = _ := by rw [independentProduct_map choices unpack]; simp_rw [choicesLaw]; rfl

end VegasExperiments.TickLedgerCompiler
