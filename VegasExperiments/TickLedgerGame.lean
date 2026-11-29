module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedger
public import GameTheory.Protocol.DecisionRecall

@[expose] public section

/-! # The tick ledger as an extensive game -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)

local notation "World" => State Player Builder Watcher Body App
local notation "ClientMove" => Request Player Watcher Input

/-- Every player can send, relay, or wait at every tick through settlement.
Initialization is a chance step. The contract can reject a published call
even though submitting it was a legal action. -/
def protocol : ExecutionProtocol Player where
  State := Option World
  Action _ := ClientMove
  init := none
  active state _ := state.elim False fun world => world.clock < service.settle
  available _ _ := Set.univ
  terminal state := state.elim False fun world => service.settle ≤ world.clock
  step state joint := match state with
    | none => contract.initial.map (fun app => some (State.start app))
    | some world => (tick service contract world (fun who => (joint.1 who).getD .wait)).map some
  progress state running := by
    cases state with
    | none => exact ⟨fun _ => none, fun _ => not_false⟩
    | some world => exact ⟨fun _ => some .wait, fun _ => ⟨Nat.lt_of_not_ge running, trivial⟩⟩

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player]
    [Fintype Watcher] in
/-- Views at a decision contain only published and recipient-local data. -/
structure PlayerView (Player Builder Watcher Body Public Private : Type) where
  clock : Nat
  chain : List (Block Player Builder Watcher Body)
  known : List (Envelope Player Watcher Body)
  received : List (Nat × Id Player Watcher)
  archive : Option (List (Admission Player Watcher Body))
  publicState : Public
  privateState : Private

variable {Public Private : Type} (publicState : App → Public)
  (privateState : App → Player → Private)

local notation "View" => PlayerView Player Builder Watcher Body Public Private

def localView (who : Player) (state : (protocol service contract).State) : Option View :=
  state.map fun world => ⟨world.clock, world.chain, world.known (.inl who),
    world.received (.player who), world.archiveAt service.close service.archiveRelease,
    publicState world.app,
    privateState world.app who⟩

/-- The view changes at slot boundaries. The history retains each former
view and the player's own action, including waits and relays. -/
def signals : InfoSignals (protocol service contract) where
  PublicSignal := Unit
  PrivateSignal _ := Option View
  initialPublic := ()
  initialPrivate _ := none
  publicSignal _ := ()
  privateSignal who event := localView service contract publicState privateState who event.target
  InfoState _ := Option View × List (Option View × Option ClientMove)
  initInfo _ view _ := (view, [])
  pushInfo := fun _ (view, past) action now _ =>
    (now, past ++ [(view, (show Option ClientMove from action))])

theorem current_view (who : Player) {state : (protocol service contract).State}
    (trace : (protocol service contract).Trace state) :
    ((signals service contract publicState privateState).infoOf who trace).1 =
      localView service contract publicState privateState who state := by
  cases trace <;> rfl

def information : InformationModel (protocol service contract) where
  toInfoSignals := signals service contract publicState privateState
  menu _ visible := {choice | choice.isSome =
    visible.1.any (fun view => view.clock < service.settle)}
  menu_adequate := by
    intro who state trace choice
    rw [Set.mem_ofPred_eq, current_view]
    cases state with
    | none => cases choice <;> simp [protocol, LegalOption, localView]
    | some world =>
        cases choice <;> simp [protocol, LegalOption, localView]

/-- At an initialized running slot the actual behavioral joint law is the
independent product of information-local raw request laws. -/
theorem behavioral_tick_bind
    (profile : Profile (information service contract publicState privateState).behavioralSignature)
    (state : World) (trace : (protocol service contract).Trace (some state))
    (running : state.clock < service.settle)
    {Outcome : Type} (read : (protocol service contract).State → PMF Outcome) :
    let model := information service contract publicState privateState
    ((model.runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
      (fun history => read history.state)) =
    (independentProduct fun who =>
      (profile who (model.infoOf who trace)).map (fun choice => choice.1.getD .wait)).bind
        (fun joint => (tick service contract state joint).bind (fun next => read (some next))) := by
  let model := information service contract publicState privateState
  let machine := protocol service contract
  have openSlot : ¬ machine.terminal (some state) := Nat.not_le_of_lt running
  let choices (who : Player) := profile who (model.infoOf who trace)
  let unpack (who : Player) (choice : model.Choice who (model.infoOf who trace)) :=
    choice.1.getD TickLedger.Request.wait
  have draft :
      ((model).runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
          (fun history => read history.state) =
        (independentProduct choices).bind fun drawn =>
          (tick service (contract) state (fun who => unpack who (drawn who))).bind
            (fun next => read (some next)) := by
    rw [(model).runBehavioralFrom_succ_of_not_terminal profile 0 openSlot,
      PMF.bind_bind, (model).behavioralJoint_eq_independentProduct profile trace openSlot,
      PMF.bind_map]
    apply bind_congr_on_support _
    intro drawn _
    simp only [Function.comp_apply]
    rw [bindOnSupport_bind]
    calc
      _ = (machine.step (some state)
          ((model).legalJointOfChoices trace openSlot drawn)).bind read := by
        apply bindOnSupport_eq_bind_of_eq_on_support
        intro reached supported
        rw [InformationModel.runBehavioralFrom, ExecutionProtocol.runRandomizedFor_zero,
          PMF.pure_bind]
        rfl
      _ = _ := by
        change ((tick service (contract) state
          (fun who => unpack who (drawn who))).map some).bind read = _
        rw [PMF.bind_map]
        rfl
  change (model.runBehavioralFrom profile 1 ⟨some state, trace⟩).bind
    (fun history => read history.state) =
    (independentProduct fun who => (choices who).map (unpack who)).bind _
  rw [draft, ← independentProduct_map choices unpack, PMF.bind_map]
  rfl

/-- At initialization the projected behavioral step is the application's
initial draw. No player request can change the draw. -/
theorem behavioral_initialize_bind
    (profile : Profile (information service contract publicState privateState).behavioralSignature)
    (history : (protocol service contract).History) (before : history.state = none)
    {Outcome : Type} (read : (protocol service contract).State → PMF Outcome) :
    let model := information service contract publicState privateState
    ((model.runBehavioralFrom profile 1 history).bind (fun next => read next.state)) =
      contract.initial.bind (fun app => read (some (State.start app))) := by
  let model := information service contract publicState privateState
  let machine := protocol service contract
  have running : ¬ machine.terminal history.state := by
    rw [before]
    exact not_false
  change ((model.runBehavioralFrom profile 1 history).bind (fun next => read next.state)) = _
  rw [model.runBehavioralFrom_succ_of_not_terminal profile 0 running, PMF.bind_bind]
  calc
    _ = (model.behavioralJoint profile history.trace running).bind
        (fun _ => contract.initial.bind (fun app => read (some (State.start app)))) := by
      apply bind_congr_on_support _
      intro draw _
      rw [bindOnSupport_bind]
      have init (state : machine.State) (choice : {joint // machine.Legal state joint})
          (empty : state = none) :
          machine.step state choice = contract.initial.map (fun app => some (State.start app)) := by
        cases empty
        rfl
      calc
        _ = (machine.step history.state draw).bind read := by
          apply bindOnSupport_eq_bind_of_eq_on_support
          intro reached supported
          rw [InformationModel.runBehavioralFrom, ExecutionProtocol.runRandomizedFor_zero,
            PMF.pure_bind]
          rfl
        _ = _ := by rw [init history.state draw before, PMF.bind_map]; rfl
    _ = _ := PMF.bind_const _ _

local notation "Past" => List (Option View × Option ClientMove)
local notation "OwnPlay" => List ((Option View × Past) × ClientMove)

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player]
  [Fintype Watcher] in
def replayOwnPlay (memory : Past) : Past × OwnPlay :=
  memory.foldl (fun (earlier, played) (view, action) =>
    (earlier ++ [(view, action)],
      action.elim played (fun move => ((view, earlier), move) :: played)))
    ([], [])

omit [DecidableEq Player] [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player]
  [Fintype Watcher] in
private theorem replayOwnPlay_past (memory : Past) : (replayOwnPlay memory).1 = memory := by
  induction memory using List.reverseRecOn with
  | nil => rfl
  | append_singleton past last ih =>
      simpa only [replayOwnPlay, List.foldl_append, List.foldl_cons, List.foldl_nil] using
        congrArg (· ++ [last]) ih

private theorem replayOwnPlay_trace (who : Player) {state : (protocol service contract).State}
    (trace : (protocol service contract).Trace state) :
    (replayOwnPlay ((signals service contract publicState privateState).infoOf who trace).2).2 =
      (signals service contract publicState privateState).ownPlay who trace := by
  induction trace with
  | start => rfl
  | @extend before after prior joint legal realized ih =>
      let model := signals service contract publicState privateState
      let previous := model.infoOf who prior
      let chosen : Option ClientMove := joint who
      change (replayOwnPlay (previous.2 ++ [(previous.1, chosen)])).2 = _
      have recorded : replayOwnPlay previous.2 = ⟨previous.2, model.ownPlay who prior⟩ :=
        Prod.ext (replayOwnPlay_past _) ih
      have appended : replayOwnPlay (previous.2 ++ [(previous.1, chosen)]) =
          (previous.2 ++ [(previous.1, chosen)], chosen.elim
            (model.ownPlay who prior)
            (fun move => (previous, move) :: model.ownPlay who prior)) := by
        unfold replayOwnPlay
        rw [List.foldl_append]
        change List.foldl _ (replayOwnPlay previous.2) [_] = _
        rw [recorded]
        rfl
      rw [appended, InfoSignals.ownPlay_extend]
      cases recordedAction : joint who <;> simp [chosen, recordedAction, model, previous]

theorem decisionRecall : (information service contract publicState privateState).DecisionRecall :=
  (information service contract publicState privateState).decisionRecall_of_perfectRecall (by
    intro who _ _ first second same
    let model := signals service contract publicState privateState
    change model.infoOf who first = model.infoOf who second at same
    change model.ownPlay who first = model.ownPlay who second
    rw [← replayOwnPlay_trace service contract publicState privateState who first,
      ← replayOwnPlay_trace service contract publicState privateState who second]
    exact congrArg (fun observed => (replayOwnPlay observed.2).2) same)

theorem trace_clock {state : (protocol service contract).State}
    (trace : (protocol service contract).Trace state) :
    trace.length = state.elim 0 (fun world => world.clock + 1) := by
  induction trace with
  | start => rfl
  | @extend before after prior joint legal reached ih =>
      cases before with
      | none =>
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          simp only [Trace.length, Option.elim, State.start, ih]
      | some world =>
          obtain ⟨next, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          have advanced := tick_clock service contract world next _ possible
          simp only [Trace.length, ih, Option.elim, advanced]

theorem bounded : (protocol service contract).BoundedHorizon (service.settle + 1) := by
  intro state trace enough
  rw [trace_clock service contract trace] at enough
  cases state with
  | none => simp at enough
  | some world => exact Nat.le_of_succ_le_succ enough

end VegasExperiments.TickLedger
