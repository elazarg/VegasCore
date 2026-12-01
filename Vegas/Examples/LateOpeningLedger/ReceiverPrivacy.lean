module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.MessageNetworkOwner
public import Vegas.Examples.LateOpeningLedger.ReceiverContinuation
public import Vegas.Examples.LateOpeningLedger.ReceiverSignals

@[expose] public section

/-! # Receiver continuation laws with hidden outstanding sender packets -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction GameTheory.Math.Probability
  GameTheory.Protocol LateOpeningRuntimeSource

private def emptyEntry : app.EnvironmentEntry :=
  ⟨(initialExecution false 0).observeEnvironment app, .wait⟩

/-- Keep Bob's network information and the schedule position. The physical application
is retained so the projection can be applied before executing any receiver policy. -/
private def project (e : app.Execution) : app.Execution :=
  { e with
    network := e.network.ownerNetwork bob
    environmentRecall := List.replicate e.environmentRecall.length emptyEntry }

private theorem project_idem (e : app.Execution) : project (project e) = project e := by
  simp [project, MessageNetwork.ownerNetwork, List.filter_filter]

private theorem project_observe (e : app.Execution) :
    (project e).observe app bob = e.observe app bob := by
  unfold ReactiveApplication.Execution.observe
  simp only [project, MessageNetwork.ownerNetwork_observe]

private theorem project_respond (e : app.Execution) (action : app.Action) :
    project (e.respond app bob action) = (project e).respond app bob action := by
  rcases action with ⟨_ | material⟩
  · simp only [ReactiveApplication.Execution.respond, ← project_observe e]
    rfl
  · simp only [ReactiveApplication.Execution.respond, project,
      MessageNetwork.ownerNetwork_known, MessageNetwork.ownerNetwork_submit]
    rfl

private theorem project_include (e : app.Execution) (id : MessageId Player) (own : id.1 = bob) :
    project (e.includePending app id) = (project e).includePending app id := by
  unfold ReactiveApplication.Execution.includePending
  rw [show (project e).network = e.network.ownerNetwork bob from rfl,
    MessageNetwork.ownerNetwork_include bob _ id own]
  rcases e.network.includePending id with ⟨_ | msg, net⟩ <;> rfl

private theorem includeLatest_project (e : app.Execution) :
    includeLatest bob ((project e).observeEnvironment app) =
      includeLatest bob (e.observeEnvironment app) := by
  unfold includeLatest
  congr 1
  change ((e.network.pending.filter _).reverse.find? _) = _
  rw [← List.filter_reverse, List.find?_filter]
  congr 1
  funext m
  by_cases own : m.sender = bob <;> simp [own]

private def remainingCommand (cmd : app.Command) : Prop :=
  match cmd with
  | .activate who => who = bob
  | .include id => id.1 = bob
  | _ => True

private theorem latest_remaining (view : app.EnvironmentView) :
    remainingCommand (includeLatest bob view) := by
  unfold includeLatest
  split
  · trivial
  · rename_i m found
    have own : (m.sender == bob) = true :=
      List.find?_some (p := fun msg : Message Player app.Payload => msg.sender == bob) found
    exact beq_iff_eq.mp own

private theorem calendar (q : Chance) (e : app.Execution) (late : 10 < e.environmentRecall.length) :
    scheduler q (project e).environmentRecall ((project e).observeEnvironment app) =
      scheduler q e.environmentRecall (e.observeEnvironment app) ∧
      ∀ cmd ∈ (scheduler q e.environmentRecall (e.observeEnvironment app)).support,
        remainingCommand cmd := by
  change command q (List.replicate e.environmentRecall.length emptyEntry).length _ = _ ∧ _
  simp only [scheduler, List.length_replicate]
  generalize posEq : e.environmentRecall.length = n at *
  by_cases last : n < 26
  · interval_cases n <;> simp only [command, PMF.mem_support_pure_iff]
    all_goals try exact ⟨by trivial, fun _ eq => eq ▸ True.intro⟩
    all_goals try exact ⟨by trivial, fun _ eq => eq ▸ rfl⟩
    all_goals try exact ⟨congrArg PMF.pure (includeLatest_project e),
      fun _ eq => eq ▸ latest_remaining _⟩
    all_goals have gate : ((project e).observeEnvironment app).application =
        (e.observeEnvironment app).application := rfl
    all_goals rw [gate]
    all_goals split <;> first
      | exact ⟨by trivial, fun _ eq => eq ▸ rfl⟩
      | exact ⟨by trivial, fun _ eq => eq ▸ True.intro⟩
      | exact ⟨congrArg PMF.pure (includeLatest_project e), fun _ eq => eq ▸ latest_remaining _⟩
  · have idle (v : app.EnvironmentView) : command q n v = PMF.pure .wait := by
      unfold command
      split <;> first | omega | rfl
    simp only [idle, PMF.mem_support_pure_iff]
    exact ⟨by trivial, fun _ eq => eq ▸ True.intro⟩

private theorem project_record (e next : app.Execution) (cmd : app.Command) :
    project {next with environmentRecall := e.environmentRecall ++
      [⟨e.observeEnvironment app, cmd⟩]} =
      {project next with
        environmentRecall := List.replicate (e.environmentRecall.length + 1) emptyEntry} := by
  simp [project]

private theorem project_environment (e : app.Execution) (cmd : app.Command)
    (allowed : remainingCommand cmd) (clock : 1 < e.application.clock) :
    (e.environmentStep app cmd).map project =
      ((project e).environmentStep app cmd).map project := by
  have len : (project e).environmentRecall.length = e.environmentRecall.length := by simp [project]
  cases cmd with
  | activate p =>
    change p = bob at allowed
    subst p
    rw [bob_activation_no_sample e (by omega), bob_activation_no_sample (project e)
      (by change e.application.clock ≠ 1; omega), PMF.pure_map, PMF.pure_map]
    unfold recorded
    simp [project, MessageNetwork.ownerNetwork, List.filter_filter]
  | wait =>
    simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map, project_record,
      project_idem, len]
  | «include» id =>
    simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map, project_record,
      ← project_include e id allowed, project_idem, len]
  | application c =>
    simp only [ReactiveApplication.Execution.environmentStep, PMF.map_comp]
    apply map_congr_on_support _
    intro state _
    dsimp only [Function.comp_apply]
    simp [project, MessageNetwork.ownerNetwork, List.filter_filter]

private theorem project_resume (players : Player → app.Policy) (cmd : app.Command)
    (allowed : remainingCommand cmd) (e f : app.Execution) (same : project e = project f) :
    (app.resume players (cmd.actor? app) e).map project =
      (app.resume players (cmd.actor? app) f).map project := by
  cases cmd with
  | activate p =>
    change p = bob at allowed
    subst p
    have obs := (project_observe e).symm.trans
      ((congrArg (fun x : app.Execution => x.observe app bob) same).trans (project_observe f))
    have log : e.logs bob = f.logs bob := by
      have h := congrArg (fun x : app.Execution => x.logs bob) same
      exact h
    simp only [ReactiveApplication.Command.actor?, ReactiveApplication.resume,
      ReactiveApplication.invoke, PMF.map_comp, log, obs]
    apply map_congr_on_support _
    intro action _
    exact (project_respond e action).trans ((congrArg
      (fun x : app.Execution => x.respond app bob action) same).trans
        (project_respond f action).symm)
  | _ => simpa only [ReactiveApplication.Command.actor?, ReactiveApplication.resume, PMF.pure_map]
      using congrArg PMF.pure same

private theorem project_round (q : Chance) (players : Player → app.Policy) (e : app.Execution)
    (late : 10 < e.environmentRecall.length) (clock : 1 < e.application.clock) :
    (app.round (scheduler q) players e).map project =
      (app.round (scheduler q) players (project e)).map project := by
  have service := calendar q e late
  simp only [ReactiveApplication.round, PMF.map_bind, service.1]
  apply bind_congr_on_support _
  intro cmd chosen
  have allowed := service.2 cmd chosen
  simp only [ReactiveApplication.dispatch, PMF.map_bind]
  exact bind_eq_of_map_eq _ _ project project (project_environment e cmd allowed clock)
    _ _ (fun x _ y _ same => project_resume players cmd allowed x y same)

private theorem warm (players : Player → app.Policy) :
    app.PolicyInvariant players (fun e => 1 < e.application.clock) where
  respond e p act prior _ := (reactive_respond_clock deadlines leaks e p act) ▸ prior
  environment e next cmd prior reached := by
    rw [reactive_environmentStep_clock deadlines leaks e next cmd reached]
    omega

private theorem projected_rounds (q : Chance) (players : Player → app.Policy) (n : Nat)
    (e f : app.Execution) (late : 10 < e.environmentRecall.length)
    (clock : 1 < e.application.clock) (same : project e = project f) :
    (app.runRounds (scheduler q) players n e).map project =
      (app.runRounds (scheduler q) players n f).map project := by
  induction n generalizing e f with
  | zero => simpa only [ReactiveApplication.runRounds, PMF.pure_map] using congrArg PMF.pure same
  | succ n ih =>
    have len := congrArg (fun x : app.Execution => x.environmentRecall.length) same
    simp only [project, List.length_replicate] at len
    have clk : e.application.clock = f.application.clock := by
      have h := congrArg (fun x : app.Execution => x.application.clock) same
      exact h
    have step := (project_round q players e late clock).trans
      ((congrArg (fun x => (app.round (scheduler q) players x).map project) same).trans
        (project_round q players f (len ▸ late) (clk ▸ clock)).symm)
    simp only [ReactiveApplication.runRounds, PMF.map_bind]
    apply bind_eq_of_map_eq _ _ _ _ step
    intro next reached other _ pair
    have cursor := app.round_environmentRecall_length (scheduler q) players e next reached
    obtain ⟨cmd, _, dispatched⟩ := (PMF.mem_support_bind_iff ..).mp reached
    exact ih next other (by omega) ((warm players).dispatch cmd e next clock dispatched) pair

/-- Bob's subsequent observed decision history is unaffected by hidden foreign packets
and by the scheduler's earlier private observations. -/
theorem receiver_suffix_observation (q : Chance) (players : Player → app.Policy) (n : Nat)
    (e f : app.Execution) (late : 10 < e.environmentRecall.length)
    (clock : 1 < e.application.clock) (closed : aliceEvent ∈ e.application.config.cut.completed)
    (len : e.environmentRecall.length = f.environmentRecall.length)
    (localView : e.observe app bob = f.observe app bob) (log : e.logs bob = f.logs bob)
    (pending : (e.network.ownerNetwork bob).pending = (f.network.ownerNetwork bob).pending)
    (serial : e.network.nextSerial bob = f.network.nextSerial bob)
    (issued : (e.network.ownerNetwork bob).inputs = (f.network.ownerNetwork bob).inputs) :
    (app.runRounds (scheduler q) players n e).map (fun x => (x.logs bob, x.observe app bob)) =
      (app.runRounds (scheduler q) players n f).map (fun x => (x.logs bob, x.observe app bob)) := by
  let read := fun x : app.Execution => (x.logs bob, x.observe app bob)
  have normalize (x : app.Execution) (t : 10 < x.environmentRecall.length)
      (c : 1 < x.application.clock) :
      (app.runRounds (scheduler q) players n x).map read =
        (app.runRounds (scheduler q) players n (project x)).map read := by
    have eqn := congrArg (PMF.map read)
      (projected_rounds q players n x (project x) t c (project_idem x).symm)
    have recover : read ∘ project = read := by
      funext z
      exact Prod.ext rfl (project_observe z)
    simpa only [PMF.map_comp, recover] using eqn
  have v : e.application.playerView bob = f.application.playerView bob :=
    congrArg ReactiveApplication.PlayerView.application localView
  have observed : e.network.observe bob = f.network.observe bob :=
    congrArg ReactiveApplication.PlayerView.messages localView
  have receipts := congrArg ReactiveApplication.PlayerView.receipts localView
  change e.receipts = f.receipts at receipts
  have nw : (project e).network = (project f).network := by
    have l := congrArg MessageNetwork.PlayerView.leaked observed
    have r := congrArg MessageNetwork.PlayerView.ledger observed
    change e.network.leaked bob = f.network.leaked bob at l
    change e.network.ledger = f.network.ledger at r
    unfold project MessageNetwork.ownerNetwork at *
    simp only at pending issued
    dsimp only
    rw [pending, issued, l, r, serial]
  have traffic : bindingTraffic deadlines leaks bob (project e) =
      bindingTraffic deadlines leaks bob (project f) := by
    exact Prod.ext nw (Prod.ext receipts (Prod.ext
      (congrArg (fun k => List.replicate k emptyEntry) len)
      (Prod.ext log (Prod.ext v (congrArg PlayerView.publicView v)))))
  have clk : e.application.clock = f.application.clock :=
    congrArg (fun view : PlayerView nativeGraph => view.publicView.clock) v
  rw [normalize e late clock, normalize f (len ▸ late) (clk ▸ clock)]
  have step := receiver_continuation_traffic q (project e) (project f) players players rfl n
    (by simpa only [project, List.length_replicate] using Nat.lt_trans (by decide : 7 < 10) late)
    closed traffic
  let fromTraffic := fun t : MessageNetwork Player app.Payload ×
      List (MessageId Player × Bool) × List app.EnvironmentEntry × List app.PlayerEntry ×
      PlayerView nativeGraph × PublicView nativeGraph =>
        (t.2.2.2.1, (⟨t.1.observe bob, t.2.2.2.2.1, t.2.1⟩ : app.PlayerView))
  have recover : fromTraffic ∘ bindingTraffic deadlines leaks bob = read := by funext x; rfl
  simpa only [PMF.map_comp, recover] using congrArg (PMF.map fromTraffic) step

/-- The receiver's final public answer, treating a missing publication as failure. -/
def publicAnswer (state : app.ProtocolState) : PublicationResult Answer :=
  state.elim .failure fun c =>
    let store := (c.execution.observe app bob).application.publicView.observation.store
    (store (.inr bobRevealEvent)).getD .failure

theorem publicAnswer_of_decode (final : app.Execution)
    (source : SourceProgram.Config Player simpleExpr program.terminalCtx)
    (decoded : sourceReadout setup deadlines leaks (app.finished final) = some source) :
    publicAnswer (app.finished final) = bobResult (publicOutcome program source) := by
  change serviceSourceReadout _ _ _ _ (some _) = _ at decoded
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoded
  obtain ⟨cells, read, rfl⟩ := Option.map_eq_some_iff.mp decoded
  have cell := decodeState?_agrees (terminalRefs program) final.application.config.store _
    read bobPublication
  change final.application.config.store (.inr bobRevealEvent) = some (cells.get bobPublication)
    at cell
  change (nativeGraph.publicStore final.application.config.store (.inr bobRevealEvent)).getD _ = _
  rw [nativeGraph.publicStore_of_public _ _ (by decide), cell]
  rfl

local notation "model" q => menu.information initial horizon (scheduler q)

private theorem before_receiver (q : Chance) (e : app.Execution)
    (trace : (menu.protocol initial horizon (scheduler q)).Trace (some ⟨15, none, e⟩))
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (published : Bool)
    (info : e.observe app bob = (afterExpiry bit label slot published).observe app bob)
    (past : e.logs bob = [bobObservationRecord bit label (slot == 0)]) :
    e.environmentRecall.length = 11 ∧ e.application.clock = 3 ∧
      aliceEvent ∈ e.application.config.cut.completed ∧ e.network.nextSerial bob = 0 ∧
      (e.network.ownerNetwork bob).pending = [] ∧ (e.network.ownerNetwork bob).inputs = [] := by
  have raw := menu.toRawTrace _ _ _ trace
  have budget := command_budget q _ raw
  change 15 + e.environmentRecall.length = 26 at budget
  have physical := congrArg ReactiveApplication.PlayerView.application info
  change e.application.playerView bob =
    (afterExpiry bit label slot published).application.playerView bob at physical
  rw [expiry_physical] at physical
  have closed := cut_eq_of_publicView_eq (congrArg PlayerView.publicView physical)
  have serial : e.network.nextSerial bob = 0 := by
    have issued := app.serialRecall_history _ _ _ raw
    change e.SerialRecall app at issued
    rw [issued bob, past]
    rfl
  have allocated : e.network.SerialsBeforeNext := app.serialsBeforeNext_history _ _ _ raw
  have empty (m : Message Player app.Payload) (earlier : m.id.2 < e.network.nextSerial m.sender)
      (owner : decide (m.sender = bob) = true) : False := by
    rw [of_decide_eq_true owner, serial] at earlier
    omega
  refine ⟨by omega, congrArg (fun v : PlayerView nativeGraph => v.publicView.clock) physical,
    closed ▸ ?_, serial, List.filter_eq_nil_iff.mpr (fun m present => ?_),
    List.filter_eq_nil_iff.mpr (fun m present => ?_)⟩
  · exact Finset.mem_insert_self _ _
  · exact empty m (allocated.pending m present)
  · exact empty m (allocated.inputs m present)

/-- The final answer law is constant over the entire history fiber of either late
receipt, for every raw policy profile and regardless of the receiver's beliefs. -/
theorem receipt_answer_law_eq (q : Chance) (players : Player → app.Policy) (bit : Bool)
    (label : Fin 3) (slot : Fin 2) (published : Bool) (site : (model q).InformationSite bob)
    (info : site.1 = some ([bobObservationRecord bit label (slot == 0)],
      (afterExpiry bit label slot published).observe app bob))
    (h k : (model q).InformationHistory bob site.1) :
    (app.finish initial horizon (scheduler q) players h.1.state).map publicAnswer =
      (app.finish initial horizon (scheduler q) players k.1.state).map publicAnswer := by
  obtain ⟨e, ⟨te⟩, view, past, _, run⟩ := receiver_history_origin q bit label slot published
    site info h
  obtain ⟨f, ⟨tf⟩, view', past', _, run'⟩ := receiver_history_origin q bit label slot published
    site info k
  obtain ⟨time, clock, done, id, queue, sent⟩ := before_receiver q e te bit label slot
    published view past
  obtain ⟨time', _, _, id', queue', sent'⟩ := before_receiver q f tf bit label slot
    published view' past'
  have visible := receiver_suffix_observation q players 15 e f (by omega) (by omega) done
    (time.trans time'.symm) (view.trans view'.symm) (past.trans past'.symm)
    (queue.trans queue'.symm) (id.trans id'.symm) (sent.trans sent'.symm)
  let answer : List app.PlayerEntry × app.PlayerView → PublicationResult Answer := fun x =>
    (x.2.application.publicView.observation.store (.inr bobRevealEvent)).getD .failure
  have law := congrArg (PMF.map answer) visible
  rw [run, run', PMF.map_comp, PMF.map_comp]
  have read : publicAnswer ∘ app.finished = answer ∘ (fun x : app.Execution =>
      (x.logs bob, x.observe app bob)) := by funext x; rfl
  simpa only [PMF.map_comp, read] using law

end Vegas.Examples.LateOpeningLedger
