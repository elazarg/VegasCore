module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.CoalitionPrediction.Source
public import Vegas.Game.AsyncDeviationReadout
public import Vegas.Pending.ServiceRosterAsync
public import Interaction.MessageNetworkObservation
public import Interaction.ReactiveRoundCongruence

@[expose] public section

/-! # Two cooperating senders on the native prediction ledger -/

noncomputable section

namespace Vegas.Examples.CoalitionPrediction

open SourceProgram EventGraphRuntime Interaction GameTheory.Math.Probability

abbrev fairSetup := setup (uniformLaw Bool)
abbrev graph := fairSetup.informationGraph
abbrev deadlines := rosterTimeouts fairSetup.dataflowGraph
abbrev leaks := MessageNetwork.ObservationRule.allPending (Principal := Player)
  (Payload := WitnessedPacket graph)
abbrev app := application fairSetup deadlines leaks

/-- Before the receiver's prediction the builder also calls the sender. At the second
event the builder calls the client. Inclusion, ticks and expirations follow the roster. -/
def roster (e : graph.EventId) : List Player :=
  if e.val = 0 then [sender, receiver] else [client]

abbrev network : (NetworkPolicy deadlines) leaks := fun _ _ => PMF.pure .wait
abbrev horizon := (rosterPlan fairSetup.dataflowGraph roster).length
def builder : app.Scheduler := rosterScheduler fairSetup.dataflowGraph leaks roster network

theorem builder_contract (prior : PMF Bool) :
    AsyncContract deadlines leaks (initialDistribution (setup prior)) horizon builder
      (fun e => e.val) (fun _ => 0) := by
  have cover : ActorOpportunities fairSetup.dataflowGraph roster := by
    intro event owner owned
    fin_cases event <;> cases owned <;> decide
  have result := rosterScheduler_asyncContract fairSetup.dataflowGraph
    ((setup prior).initialDistribution.map (setup prior).eventInputs) leaks roster network cover
  simpa only [builder, rosterInitialDistribution, initialDistribution, serviceInitialDistribution,
    PMF.map_comp, Function.comp_def] using result

theorem builder_timely : AsyncTimely deadlines (fun e => e.val) (fun _ => 0) :=
  rosterScheduler_asyncTimely fairSetup.dataflowGraph

def clients (guess : Bool) : Player → app.Policy :=
  serviceClientPolicy fairSetup fairSetup.informationDependencies deadlines.duration leaks
    (fun _ => 0) 0 (firstTurnTiming fairSetup 0)
    (normalizeDisclosureProfile program (instructions guess))

/-- The signal is the presence of a fixed packet in the pending pool. -/
def marker : app.Action :=
  ⟨some ⟨⟨.malformed ⟨.bool, false⟩, none⟩, .none⟩⟩

def send : app.Policy := fun _ view =>
  if ((view.application.observation.store (.inl ⟨0, by decide⟩)).getD false : Bool) then
    PMF.pure marker else PMF.pure ⟨none⟩

def predict : app.Policy := fun past view =>
  clients (!view.messages.leaked.isEmpty) receiver past view

/-- Two unrestricted native policy replacements against the prescribed client. -/
def coalition : Player → app.Policy :=
  Function.update (Function.update (clients false) sender send) receiver predict

private def fixed (bit : Bool) := Function.update (clients bit) sender send

theorem coalition_client : coalition client = clients false client := by
  simp only [coalition, Function.update_of_ne (by decide : client ≠ receiver),
    Function.update_of_ne (by decide : client ≠ sender)]

private theorem client_fixed (bit : Bool) : coalition client = fixed bit client := by
  rw [coalition_client, fixed, Function.update_of_ne (by decide : client ≠ sender)]
  have same : instructions false client = instructions bit client := by
    apply Prod.ext
    · funext impossible; exact ((by decide : receiver ≠ client) impossible).elim
    · rfl
  unfold clients serviceClientPolicy EventGraphRuntime.clientPolicy EventGraphRuntime.turnPolicy
    EventGraphRuntime.turnFamily EventGraphRuntime.referenceOpportunity
    EventGraphRuntime.referencePolicy compileEventProfile normalizeDisclosureProfile
    normalizeDisclosureProfileFrom
  rw [same]

private abbrev start (bit : Bool) : app.Execution :=
  ReactiveApplication.Execution.initial app (State.initial (fairSetup.eventInputs (draw bit)))

private def activate (who : Player) (e : app.Execution) : app.Execution :=
  e.sampledActivation app who ((e.network.pending.map Message.id).toFinset)

private theorem round_activate (players : Player → app.Policy) (e : app.Execution) (who : Player)
    (scheduled : builder e.environmentRecall (e.observeEnvironment app) =
      PMF.pure (.activate who)) :
    app.round builder players e =
      (players who ((activate who e).logs who) ((activate who e).observe app who)).map
        ((activate who e).respond app who) := by
  simp only [ReactiveApplication.round, scheduled, PMF.pure_bind, ReactiveApplication.dispatch,
    ReactiveApplication.Execution.activation_samples]
  change ((PMF.pure _).map _).bind _ = _
  rw [PMF.pure_map, PMF.pure_bind]
  rfl

private def sent (bit : Bool) : app.Execution :=
  (activate sender (start bit)).respond app sender (if bit then marker else ⟨none⟩)

private theorem first_round (players : Player → app.Policy) (sends : players sender = send)
    (bit : Bool) : app.round builder players (start bit) = PMF.pure (sent bit) := by
  rw [round_activate players _ sender rfl, sends]
  have observed : (((activate sender (start bit)).observe app sender).application.observation.store
      (.inl ⟨0, by decide⟩)).getD false = bit := by cases bit <;> rfl
  simp only [send, observed]
  cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_map] <;> rfl

private theorem second_round (bit : Bool) :
    app.round builder coalition (sent bit) = app.round builder (fixed bit) (sent bit) := by
  have scheduled : builder (sent bit).environmentRecall ((sent bit).observeEnvironment app) =
      PMF.pure (.activate receiver) := by cases bit <;> rfl
  rw [round_activate _ _ _ scheduled, round_activate _ _ _ scheduled]
  have received : (!((activate receiver (sent bit)).observe app receiver).messages.leaked.isEmpty) =
      bit := by cases bit <;> rfl
  simp only [coalition, Function.update_self, predict, received, fixed,
    Function.update_of_ne (by decide : receiver ≠ sender)]

private theorem later_activation (e : app.Execution) (later : 2 ≤ e.environmentRecall.length)
    (who : Player) (called : (.activate who : app.Command) ∈
      (builder e.environmentRecall (e.observeEnvironment app)).support) : who = client := by
  let plan := rosterPlan fairSetup.dataflowGraph roster
  have tail (n : Nat) : match plan[n + 2]? with
      | some (_, .player p) => p = client
      | _ => True := by
    match n with
    | 0 | 1 | 2 | 4 | 5 | 6 | 7 | _ + 8 => trivial
    | 3 => rfl
  obtain ⟨n, count⟩ := Nat.exists_eq_add_of_le later
  have actor := tail n
  rw [Nat.add_comm, ← count] at actor
  unfold builder rosterScheduler at called
  cases found : (rosterPlan fairSetup.dataflowGraph roster)[e.environmentRecall.length]? with
  | none =>
    rw [found] at called
    cases (PMF.mem_support_pure_iff ..).mp called
  | some pair =>
    rcases pair with ⟨tag, instruction⟩
    dsimp only [plan] at actor
    rw [found] at actor called
    cases instruction with
    | player p =>
      change _ ∈ (PMF.pure (.activate p : app.Command)).support at called
      cases (PMF.mem_support_pure_iff ..).mp called
      exact actor
    | wire =>
      exact (rosterPlan_no_wire _ _ tag (List.mem_of_getElem? found)).elim
    | includeLatest event owner =>
      change _ ∈ (PMF.pure ((reactiveLatest deadlines) leaks event owner _)).support at called
      have same := (PMF.mem_support_pure_iff ..).mp called
      unfold reactiveLatest at same
      split at same <;> cases same
    | tick =>
      simp only [PMF.mem_support_pure_iff] at called
      split at called <;> cases called
    | sample event => cases (PMF.mem_support_pure_iff ..).mp called
    | expire event => cases (PMF.mem_support_pure_iff ..).mp called

private theorem after_prediction (bit : Bool) (n : Nat) (e : app.Execution)
    (later : 2 ≤ e.environmentRecall.length) :
    app.runRounds builder coalition n e = app.runRounds builder (fixed bit) n e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have step : app.round builder coalition e = app.round builder (fixed bit) e := by
      unfold ReactiveApplication.round
      apply bind_congr_on_support _
      intro command scheduled
      cases command with
      | activate who =>
        obtain rfl := later_activation e later who scheduled
        unfold ReactiveApplication.dispatch
        apply congrArg (PMF.bind _)
        funext next
        change (coalition client _ _).map _ = ((fixed bit) client _ _).map _
        rw [client_fixed]
      | wait | «include» | application => rfl
    simp only [ReactiveApplication.runRounds, ← step]
    apply bind_congr_on_support _
    intro next moved
    apply ih
    rw [app.round_environmentRecall_length builder coalition e next moved]
    omega

private theorem execution_given_draw (bit : Bool) :
    app.runRounds builder coalition horizon (start bit) =
      app.runRounds builder (fixed bit) horizon (start bit) := by
  have sends : coalition sender = send := by
    simp only [coalition, Function.update_of_ne (by decide : sender ≠ receiver),
      Function.update_self]
  change (app.round builder coalition (start bit)).bind (app.runRounds builder coalition 9) =
    (app.round builder (fixed bit) (start bit)).bind (app.runRounds builder (fixed bit) 9)
  rw [first_round coalition sends, first_round (fixed bit) (Function.update_self ..),
    PMF.pure_bind, PMF.pure_bind]
  change (app.round builder coalition (sent bit)).bind (app.runRounds builder coalition 8) =
    (app.round builder (fixed bit) (sent bit)).bind (app.runRounds builder (fixed bit) 8)
  rw [← second_round]
  apply bind_congr_on_support _
  intro next reached
  apply after_prediction
  rw [app.round_environmentRecall_length builder coalition _ _ reached]
  cases bit <;> decide

/-- The draw, the prediction and the client’s publication at native settlement. -/
def settlement (e : app.Execution) : Option Result :=
  (sourceReadout fairSetup deadlines leaks (app.finished e)).map (fun z => result z.state)

private theorem unilateral_result (prior : PMF Bool) (guess : Bool) (who : Player)
    (deviation : app.Policy) : ∃ policy : BehavioralPolicy who program,
    (app.roundsFrom (initialDistribution (setup prior)) builder
      (Function.update (clients guess) who deviation) horizon).map settlement =
      ((setup prior).run (Function.update (instructions guess) who policy)).map
        (fun z => some (result z.state)) := by
  obtain ⟨policy, matched⟩ := asyncClientDeviation_readout_distribution (setup prior) leaks
    (builder_contract _) builder_timely 0 (instructions guess) who deviation
  refine ⟨policy, ?_⟩
  have projected := congrArg (PMF.map (Option.map
    (fun x : State simpleExpr program.terminalCtx × DefaultHistory Player => result x.1))) matched
  simp only [PMF.map_comp, Function.comp_def, Option.map_map, Option.map_some] at projected
  exact projected

/-- Every single native opponent, with the other two clients prescribed, leaves
the opening client's fair expected reward unchanged. -/
theorem unilateral_client_value (who : Player) (other : who ≠ client) (deviation : app.Policy) :
    expect (app.roundsFrom (initialDistribution fairSetup) builder
      (Function.update (clients false) who deviation) horizon)
      (fun e => (settlement e).elim 0 (fun r => reward r.win)) = 1 / 2 := by
  obtain ⟨policy, matched⟩ := unilateral_result (uniformLaw Bool) false who deviation
  have value := congrArg (fun law : PMF (Option Result) =>
    expect law (fun read => read.elim 0 (fun r => reward r.win))) matched
  have source := source_client_value (Function.update (instructions false) who policy)
    (Function.update_of_ne (Ne.symm other) ..)
  simp only [expect_map, Function.comp_def, Option.elim_some] at value source
  exact value.trans source

private theorem fixed_result (bit : Bool) :
    (app.runRounds builder coalition horizon (start bit)).map settlement =
      PMF.pure (some ⟨bit, bit, true⟩) := by
  rw [execution_given_draw]
  obtain ⟨policy, matched⟩ := unilateral_result (PMF.pure bit) bit sender send
  have law := matched.trans (correct_prediction bit policy)
  simp only [ReactiveApplication.roundsFrom, initialDistribution, serviceInitialDistribution,
    setup, PMF.pure_map, PMF.pure_bind] at law
  exact law

/-- Under the two replacements the receiver predicts each draw correctly and the client
opens its commitment. The joint law retains the original prior. -/
theorem coalition_settlement (prior : PMF Bool) :
    (app.roundsFrom (initialDistribution (setup prior)) builder coalition horizon).map
      settlement = prior.map (fun bit => some ⟨bit, bit, true⟩) := by
  simp only [ReactiveApplication.roundsFrom, initialDistribution, serviceInitialDistribution,
    setup, PMF.bind_map, PMF.map_bind, Function.comp_def]
  change (prior.bind fun bit => (app.runRounds builder coalition horizon (start bit)).map
    settlement) = _
  simp only [fixed_result]
  rfl

/-- On the fair prior the opening client secures one half against every pair of source
opponents, yet the same client's expected reward is zero under the two native replacements. -/
theorem client_security_separation :
    (∀ source : BehavioralProfile program, source client = instructions false client →
      expect (fairSetup.run source) (fun z => reward (result z.state).win) = 1 / 2) ∧
    coalition client = clients false client ∧
    expect (app.roundsFrom (initialDistribution fairSetup) builder coalition horizon)
      (fun e => (settlement e).elim 0 (fun r => reward r.win)) = 0 := by
  refine ⟨fun source opens => ?_, coalition_client, ?_⟩
  · have value := source_client_value source opens
    simpa only [expect_map, Function.comp_def] using value
  · have value := congrArg (fun law : PMF (Option Result) =>
      expect law (fun read => read.elim 0 (fun r => reward r.win)))
      (coalition_settlement (uniformLaw Bool))
    simp only [expect_map, Function.comp_def, Option.elim_some] at value
    have zero (bit : Bool) : reward (Result.win ⟨bit, bit, true⟩) = 0 := by cases bit <;> rfl
    simpa only [zero, expect_constant] using value

end Vegas.Examples.CoalitionPrediction
