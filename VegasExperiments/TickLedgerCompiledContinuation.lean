module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerClientStep
public import VegasExperiments.TickLedgerOwnedContinuation
public import VegasExperiments.TickLedgerIntendedReadout

@[expose] public section

/-! # The canonical readout after a compiled behavioral tick -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

private theorem independentProduct_of_waiting_others {Player Move : Type}
    [DecidableEq Player] [Fintype Player]
    (laws : Player → PMF Move) (who : Player) (wait : Move)
    (idle : ∀ other, other ≠ who → laws other = PMF.pure wait) :
    independentProduct laws = (laws who).map (Function.update (fun _ => wait) who) := by
  let product := independentProduct laws
  calc
    _ = product.map id := (PMF.map_id _).symm
    _ = product.map (fun draw => Function.update (fun _ => wait) who (draw who)) := by
      apply map_congr_on_support _
      intro draw chosen
      funext other
      by_cases same : other = who
      · subst other
        simp only [id_eq, Function.update_self]
      · have drawn : draw other ∈ (laws other).support := by
          rw [← independentProduct_map_eval laws other]
          exact (PMF.mem_support_map_iff _ _ _).mpr ⟨draw, chosen, rfl⟩
        rw [idle other same, PMF.mem_support_pure_iff] at drawn
        simpa only [id_eq, Function.update_of_ne same] using drawn
    _ = _ := by
      change (independentProduct laws).map
        (Function.update (fun _ => wait) who ∘ fun draw => draw who) = _
      rw [← PMF.map_comp, independentProduct_map_eval]

variable {Player Watcher : Type} [DecidableEq Player] [DecidableEq Watcher]
  [Fintype Player] [Fintype Watcher] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)

local notation "Graph" => setup.informationGraph
local notation "App" => EventGraphRuntime.State Graph
local notation "World" => TickLedger.State Player Unit Watcher (WireBody Graph) App
local notation "Move" => TickLedger.Request Player Watcher (WitnessedSubmission Graph)
local notation "compiled" => compiledContract (Watcher := Watcher) setup timeouts

/-- The local checks needed of a ready owner on the compiled profile. -/
def TimelyCanonicalRequests
    (ledger : Ledger (Builder := Unit) (Watcher := Watcher) Graph)
    (intended : Profile setup.intendedModel.behavioralSignature) (state : World)
    (trace : (TickLedger.protocol ledger (compiled)).Trace (some state)) : Prop :=
  let reference := sourceClients setup intended
  ∀ event (ready : state.app.config.cut.Ready event) who, (Graph).actor? event = some who →
    state.app.WithinDeadline timeouts event ∧
    List.find? (fun entry => entry.1.any fun prior => prior.publicState.ownTurn? who == some event)
      ((game setup timeouts ledger).infoOf who trace).2 = none ∧
    (∀ action ∈ (actionDistribution reference state.app.config event).support,
      (canonicalReactiveDecision timeouts (fun _ _ => PMF.pure ∅)
        who event action (state.app.playerView who)).transmission.isSome) ∧
    (∀ next ∈ (eventStep reference state.app.config event ready).support, next.defaulted = ∅)

/-- On a running, clean history the actual compiled joint law preserves
the canonical continuation when the next owned decision can send its
supported actions at its first ready observation. The ownerless case
needs no strategic condition. -/
theorem cutoff_compiled_step_readout
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (state : World) (trace : (TickLedger.protocol
      (TickLedger.cutoffService close settle capacity release gossip watch) (compiled)).Trace
      (some state))
    (running : state.clock < settle)
    {inputs : (Graph).Inputs} (valid : state.app.Invariant inputs)
    (clean : state.app.config.defaulted = ∅)
    (intended : Profile setup.intendedModel.behavioralSignature) (fee : Player → Nat)
    (localOwner : TimelyCanonicalRequests setup timeouts
      (TickLedger.cutoffService close settle capacity release gossip watch) intended state trace) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    let read := canonicalReadoutLaw setup timeouts ledger (sourceClients setup intended)
    (((game setup timeouts ledger).runBehavioralFrom (compile setup timeouts ledger intended fee)
      1 ⟨some state, trace⟩).bind (fun history => read history.state)) = read (some state) := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let reference := sourceClients setup intended
  let model := game setup timeouts ledger
  let finish := canonicalContinuation reference
  let result := canonicalReadoutLaw setup timeouts ledger reference
  let project : (Graph).Config → Option (Config Player L setup.program.terminalCtx) :=
    fun final => if done : final.cut.Terminal then
      some (setup.graphReadout setup.informationDependencies ⟨final, done⟩) else none
  let law (who : Player) := request setup timeouts ledger reference fee who (model.infoOf who trace)
  have idles (who : Player) (hasNoTurn : ∀ event, state.app.config.cut.Ready event →
      (Graph).actor? event ≠ some who) : law who = PMF.pure TickLedger.Request.wait := by
    apply compiled_request_wait setup timeouts ledger intended fee state trace who
    cases turn : state.app.publicView.ownTurn? who with
    | none => rfl
    | some event =>
        obtain ⟨ready, owned⟩ := state.app.publicView.ownTurn?_spec who event turn
        exact (hasNoTurn event ((state.app.publicView_eventReady event).mp ready) owned).elim
  have continuation :
      (independentProduct law).bind (fun joint =>
        (TickLedger.tick ledger (compiled) state joint).bind
          (fun world => finish world.app.config)) = finish state.app.config := by
    by_cases hasOwner : ∃ event, state.app.config.cut.Ready event ∧
        ∃ who, (Graph).actor? event = some who
    · obtain ⟨event, ready, who, owner⟩ := hasOwner
      obtain ⟨timely, first, transmits, succeeded⟩ := localOwner event ready who owner
      have active : who ∉ state.app.config.defaulted := by simp [clean]
      have rests (other : Player) (different : other ≠ who) :
          law other = PMF.pure TickLedger.Request.wait := by
        apply idles
        intro another otherReady otherOwner
        have same := (Graph).sequentialize_ready_unique state.app.config.cut otherReady ready
        subst another
        exact different (Option.some.inj (otherOwner.symm.trans owner))
      rw [independentProduct_of_waiting_others law who .wait rests, PMF.bind_map]
      have visible := TickLedger.current_view ledger (compiled) State.publicView
        State.playerView who trace
      have requesting := request_of_first_ready setup timeouts ledger reference fee who state
        event owner (ownTurn?_of_ready setup state.app ready owner) active _ visible first
      rw [show law who = _ from requesting, PMF.bind_map]
      have remaining := runPlan_remaining_canonical_step reference state.app.config event ready
        (fun another otherReady =>
          ((Graph).sequentialize_ready_unique state.app.config.cut ready otherReady).le)
      change _ = canonicalContinuation reference state.app.config
      rw [show canonicalContinuation reference state.app.config =
        (eventStep reference state.app.config event ready).bind finish from remaining]
      unfold eventStep
      rw [PMF.bind_bind]
      apply bind_congr_on_support _
      intro action drawn
      obtain ⟨material, sends⟩ := Option.isSome_iff_exists.mp (transmits action drawn)
      simp only [Function.comp_apply, sends, Option.elim_some]
      exact cutoff_tick_bind_canonical setup timeouts close settle capacity release gossip watch
        enough durations state trace valid reference who event ready owner active timely
        action material sends _ (fee who) (Function.update_self ..)
        (fun other different => Function.update_of_ne different _ _)
        (fun next reached => succeeded next
          ((PMF.mem_support_bind_iff _ _ _).mpr ⟨action, drawn, reached⟩))
    · have noTurn (event : (Graph).EventId) (ready : state.app.config.cut.Ready event) :
          (Graph).actor? event = none := by
        cases owned : (Graph).actor? event with
        | none => rfl
        | some who => exact (hasOwner ⟨event, ready, who, owned⟩).elim
      have waits : law = fun _ => PMF.pure TickLedger.Request.wait := by
        funext who
        apply idles
        intro event ready
        rw [noTurn event ready]
        intro impossible
        cases impossible
      rw [waits, independentProduct_pure, PMF.pure_bind]
      exact cutoff_tick_wait_bind_canonical setup timeouts close settle capacity release gossip
        watch enough durations state trace valid reference clean noTurn
  have mapped := congrArg (PMF.map project) continuation
  simp only [PMF.map_bind] at mapped
  calc
    _ = (independentProduct law).bind (fun joint =>
        (TickLedger.tick ledger (compiled) state joint).bind
          (fun next => result (some next))) :=
      compiled_step_bind setup timeouts ledger intended fee state trace running result
    _ = _ := mapped

/-- The initialized compiled clients realize the intended source readout
under the cutoff service once the ready-owner checks are established on
their supported running histories. -/
theorem cutoff_compile_readout_eq
    (close settle capacity : Nat) (release : Option Nat)
    (gossip : TickLedger.Transport Player Unit Watcher (WireBody Graph))
    (watch : Watcher → TickLedger.WatcherView Player Unit Watcher (WireBody Graph) → PMF Move)
    (enough : Fintype.card Player + Fintype.card Watcher ≤ capacity)
    (durations : ∀ event owner, (Graph).actor? event = some owner → 2 ≤ timeouts.duration event)
    (deadline : (Graph).order.eventCount * deadlineSpan timeouts ≤ settle)
    (formed : setup.WellFormed) (intended : Profile setup.intendedModel.behavioralSignature)
    (fee : Player → Nat)
    (supported : let ledger := TickLedger.cutoffService close settle capacity release gossip watch
      let model := game setup timeouts ledger
      ∀ elapsed (state : World)
        (trace : (TickLedger.protocol ledger (compiled)).Trace (some state)),
        (⟨some state, trace⟩ : History setup timeouts ledger) ∈
          (model.runBehavioral (compile setup timeouts ledger intended fee) elapsed).support →
        state.clock < settle → state.app.config.defaulted = ∅ ∧
          TimelyCanonicalRequests setup timeouts ledger intended state trace) :
    let ledger := TickLedger.cutoffService close settle capacity release gossip watch
    (((game setup timeouts ledger).runBehavioral (compile setup timeouts ledger intended fee)
      (settle + 1)).map (readout setup timeouts ledger)) =
      (setup.intendedModel.runBehavioral intended (instructionCount setup.program + 1)).map
        (fun history => setup.protocolReadout history.state) := by
  let ledger := TickLedger.cutoffService close settle capacity release gossip watch
  let model := game setup timeouts ledger
  let profile := compile setup timeouts ledger intended fee
  refine (run_readout_eq_of_local_laws setup timeouts ledger (sourceClients setup intended)
    deadline profile ?_).trans (sourceClients_readout_eq_intended setup formed intended)
  intro elapsed history reached started
  rcases history with ⟨state, trace⟩
  cases state with
  | none => cases started
  | some state =>
      by_cases running : state.clock < settle
      · obtain ⟨clean, laws⟩ := supported elapsed state trace reached running
        obtain ⟨inputs, schedule⟩ := typed_completionSchedule setup timeouts ledger
          ⟨some state, trace⟩ state rfl
        exact cutoff_compiled_step_readout setup timeouts close settle capacity release
          gossip watch enough durations state trace running schedule.invariant clean intended fee
          laws
      · have settled : (TickLedger.protocol ledger (compiled)).terminal (some state) :=
          Nat.le_of_not_gt running
        rw [model.runBehavioralFrom_of_terminal profile 1 settled, PMF.pure_bind]

end VegasExperiments.TickLedgerCompiler
