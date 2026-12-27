module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.LateOpeningLedger.Model
public import Vegas.Ledger.Response.OpeningWindow
public import Interaction.ReactiveMessageReadout

@[expose] public section

/-! # Certified late openings and the receiver's information in the native ledger -/

noncomputable section
namespace Vegas.Examples.LateOpeningLedger
open SourceProgram EventGraph EventGraphRuntime Interaction
open GameTheory.Math.Probability GameTheory.Protocol LateOpeningRuntimeSource

abbrev aliceInput : nativeGraph.InputId := ⟨0, by decide⟩
abbrev aliceCandidate : Handle nativeGraph := (alice, .initial aliceInput)
abbrev aliceBinding : FieldRef nativeGraph.layout (.binding alice .bool) := ⟨.inl aliceInput, rfl⟩

def initialPhysical (bit : Bool) (label : Fin 3) : app.State :=
  State.initial (graph := nativeGraph) (setup.eventInputs (sourceInitial bit label))

def initialExecution (bit : Bool) (label : Fin 3) : app.Execution :=
  ReactiveApplication.Execution.initial app (initialPhysical bit label)

def opening (bit : Bool) : app.Action :=
  windowOpening deadlines leaks aliceEvent aliceCandidate ⟨.bool, bit⟩

def openingMessage (bit : Bool) : Message Player (WitnessedPacket nativeGraph) :=
  ⟨(alice, 0), ⟨.opening aliceEvent aliceCandidate ⟨.bool, bit⟩,
    some ⟨aliceCandidate, ⟨.bool, bit⟩⟩, some ⟨aliceEvent⟩⟩⟩

/-- Slot zero sends at the first late activation; slot one sends at the second.
Neither policy emits any other packet, including at the protected activation. -/
def latePlayers (bit : Bool) (slot : Fin 2) : Player → app.Policy :=
  fun who past _ => PMF.pure
    (if who = alice ∧ past.length = 1 + slot.val then opening bit else ⟨none⟩)

def recorded (execution : app.Execution) (command : app.Command)
    (physical : app.State) : app.Execution :=
  { execution with application := physical, environmentRecall := execution.environmentRecall ++
      [⟨execution.observeEnvironment app, command⟩] }

def protectedSilent (bit : Bool) (label : Fin 3) : app.Execution :=
  let start := initialExecution bit label
  (recorded start (.activate alice) start.application).respond app alice ⟨none⟩

def firstLateDecision (bit : Bool) (label : Fin 3) : app.Execution :=
  let silent := protectedSilent bit label
  let waited := recorded silent .wait silent.application
  let ticked := recorded waited (.application .advanceClock)
    { waited.application with clock := waited.application.clock + 1 }
  recorded ticked (.activate alice) ticked.application

def beforeBob (bit : Bool) (label : Fin 3) (slot : Fin 2) : app.Execution :=
  (firstLateDecision bit label).respond app alice
    (if slot.val = 0 then opening bit else ⟨none⟩)

theorem recorded_activation (execution : app.Execution) :
    execution.environmentStep app (.activate alice) =
      PMF.pure (recorded execution (.activate alice) execution.application) := by
  rw [ReactiveApplication.Execution.activation_samples]
  change (leaks alice _).map _ = _
  simp only [leaks, show alice ≠ bob by decide, false_and, ↓reduceIte, PMF.pure_map,
    ReactiveApplication.Execution.sampledActivation, MessageNetwork.learn_empty]
  rfl

theorem recorded_wait (execution : app.Execution) :
    execution.environmentStep app .wait =
      PMF.pure (recorded execution .wait execution.application) := by
  simp only [ReactiveApplication.Execution.environmentStep, PMF.pure_map]
  rfl

theorem recorded_clock (execution : app.Execution)
    (clear : execution.application.config.disqualified = ∅) :
    execution.environmentStep app (.application .advanceClock) =
      PMF.pure (recorded execution (.application .advanceClock)
        { execution.application with clock := execution.application.clock + 1 }) := by
  have tick := reactiveApplication_tick_eq_pure deadlines leaks execution.application (by
    intro event ready
    obtain ⟨owner, _, inactive⟩ := ready.owned
    rw [clear] at inactive
    exact Finset.notMem_empty owner inactive)
  simp only [ReactiveApplication.Execution.environmentStep, tick, PMF.pure_map]
  rfl

theorem fixed_round (q : Chance)
    (players : Player → app.Policy) (execution next : app.Execution)
    (position : Nat) (cmd : app.Command)
    (cursor : execution.environmentRecall.length = position)
    (selected : command q position (execution.observeEnvironment app) =
      PMF.pure cmd)
    (moved : execution.environmentStep app cmd = PMF.pure next) :
    app.round (scheduler q) players execution =
      app.resume players (cmd.actor? app) next := by
  rw [ReactiveApplication.round, scheduler, cursor, selected,
    PMF.pure_bind,
    ReactiveApplication.dispatch, moved, PMF.pure_bind]

/-- The protected silence and first late response are a true initialized
four-command run, before any Bob response or any discretionary inclusion. -/
theorem beforeBob_run (q : Chance)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    app.runRounds (scheduler q) (latePlayers bit slot) 4
      (initialExecution bit label) = PMF.pure (beforeBob bit label slot) := by
  let e0 := initialExecution bit label
  let p0 := recorded e0 (.activate alice) e0.application
  let e1 := p0.respond app alice ⟨none⟩
  let e2 := recorded e1 .wait e1.application
  let e3 := recorded e2 (.application .advanceClock)
    { e2.application with clock := e2.application.clock + 1 }
  let p3 := recorded e3 (.activate alice) e3.application
  have s0 : app.round (scheduler q)
      (latePlayers bit slot) e0 =
      PMF.pure e1 := by
    rw [fixed_round q (latePlayers bit slot) e0 p0 0 (.activate alice)
      rfl rfl (recorded_activation e0)]
    simp only [ReactiveApplication.resume, ReactiveApplication.invoke, latePlayers]
    change (PMF.pure (if alice = alice ∧ 0 = 1 + slot.val then opening bit else ⟨none⟩)).map
      (p0.respond app alice) = _
    rw [ite_eq_right (by omega), PMF.pure_map]
  have s1 : app.round (scheduler q)
      (latePlayers bit slot) e1 =
      PMF.pure e2 := by
    rw [fixed_round q (latePlayers bit slot) e1 e2 1 .wait
      rfl rfl (recorded_wait e1)]
    rfl
  have s2 : app.round (scheduler q)
      (latePlayers bit slot) e2 =
      PMF.pure e3 := by
    rw [fixed_round q (latePlayers bit slot) e2 e3 2
      (.application .advanceClock) rfl rfl (recorded_clock e2 rfl)]
    rfl
  have s3 : app.round (scheduler q)
      (latePlayers bit slot) e3 =
      PMF.pure (beforeBob bit label slot) := by
    rw [fixed_round q (latePlayers bit slot) e3 p3 3 (.activate alice)
      rfl rfl (recorded_activation e3)]
    change (PMF.pure (if alice = alice ∧ 1 = 1 + slot.val then opening bit else ⟨none⟩)).map
      (p3.respond app alice) = _
    have test : 1 = 1 + slot.val ↔ slot.val = 0 := by omega
    simp only [true_and, test, PMF.pure_map]
    rfl
  rw [ReactiveApplication.runRounds, s0, PMF.pure_bind,
    ReactiveApplication.runRounds, s1, PMF.pure_bind,
    ReactiveApplication.runRounds, s2, PMF.pure_bind,
    ReactiveApplication.runRounds, s3, PMF.pure_bind,
    ReactiveApplication.runRounds]

/-- The owned initial candidate supplies a genuine certificate; the runtime's
readiness token carries no emission time. -/
theorem firstLate_opening_packet (bit : Bool) (label : Fin 3) :
    app.packet (firstLateDecision bit label).application alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)) =
        (openingMessage bit).payload := by
  rw [windowOpening_packet deadlines leaks alice aliceEvent aliceCandidate
    ⟨.bool, bit⟩ _ [] rfl (by rfl)]
  congr 1

theorem beforeBob_first_network (bit : Bool) (label : Fin 3) :
    (beforeBob bit label 0).network =
      (MessageNetwork.empty.submit alice (openingMessage bit).payload).2 := by
  change (MessageNetwork.empty.submit alice (app.packet
    (firstLateDecision bit label).application alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)))).2 = _
  rw [firstLate_opening_packet]

theorem beforeBob_second_network (bit : Bool) (label : Fin 3) :
    (beforeBob bit label 1).network = MessageNetwork.empty := rfl

def bobObserved (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) : app.Execution :=
  ((beforeBob bit label slot).sampledActivation app bob
    (if seen then {(alice, 0)} else ∅)).respond app bob ⟨none⟩

theorem bob_round (q : Chance) (bit : Bool) (label : Fin 3) (slot : Fin 2) :
    app.round (scheduler q) (latePlayers bit slot) (beforeBob bit label slot) =
      PMF.pure (bobObserved bit label slot (slot == 0)) := by
  rw [ReactiveApplication.round]
  change (PMF.pure (.activate bob : app.Command)).bind _ = _
  rw [PMF.pure_bind, ReactiveApplication.dispatch, ReactiveApplication.Execution.activation_samples]
  change (((leaks bob _).map _).bind _) = _
  have sample : leaks bob ((beforeBob bit label slot).observationContext app) =
      PMF.pure (if slot == 0 then {(alice, 0)} else ∅) := by
    fin_cases slot <;> rfl
  rw [sample, PMF.pure_map, PMF.pure_bind]
  change (PMF.pure (if bob = alice ∧ _ then _ else _)).map _ = _
  simp only [show bob ≠ alice by decide, false_and, ↓reduceIte, PMF.pure_map]
  rfl

def bobObservationRecord (bit : Bool) (label : Fin 3) (seen : Bool) : app.PlayerEntry :=
  ⟨⟨⟨if seen then [openingMessage bit] else [], []⟩,
    (firstLateDecision bit label).application.playerView bob, []⟩, ⟨none⟩, none⟩

theorem bobObserved_first_recall (bit : Bool) (label : Fin 3) (seen : Bool) :
    (bobObserved bit label 0 seen).logs bob = [bobObservationRecord bit label seen] := by
  have packet := beforeBob_first_network bit label
  change (beforeBob bit label 0).logs bob ++
    [⟨((beforeBob bit label 0).sampledActivation app bob
      (if seen then {(alice, 0)} else ∅)).observe app bob, ⟨none⟩, none⟩] = _
  have recalled : (beforeBob bit label 0).logs bob = [] := rfl
  rw [recalled, List.nil_append]
  have localView : (beforeBob bit label 0).application.playerView bob =
      (firstLateDecision bit label).application.playerView bob := rfl
  unfold ReactiveApplication.Execution.sampledActivation ReactiveApplication.Execution.observe
  change [ReactiveApplication.PlayerEntry.mk (app := app)
    (ReactiveApplication.PlayerView.mk (app := app)
      (((beforeBob bit label 0).network.learn bob
        (if seen then {(alice, 0)} else ∅)).observe bob)
      ((beforeBob bit label 0).application.playerView bob) []) ⟨none⟩ none] = _
  rw [localView, packet]
  cases seen <;> rfl

theorem bobObserved_second_recall (bit : Bool) (label : Fin 3) :
    (bobObserved bit label 1 false).logs bob = [bobObservationRecord bit label false] := by
  rfl

def secondLateDecision (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) : app.Execution :=
  let observed := bobObserved bit label slot seen
  let waited := recorded observed .wait observed.application
  let ticked := recorded waited (.application .advanceClock)
    { waited.application with clock := waited.application.clock + 1 }
  recorded ticked (.activate alice) ticked.application

def beforeLottery (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) : app.Execution :=
  (secondLateDecision bit label slot seen).respond app alice
    (if slot.val = 1 then opening bit else ⟨none⟩)

theorem beforeLottery_run (q : Chance)
    (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    app.runRounds (scheduler q) (latePlayers bit slot) 3
      (bobObserved bit label slot seen) = PMF.pure (beforeLottery bit label slot seen) := by
  let e5 := bobObserved bit label slot seen
  let e6 := recorded e5 .wait e5.application
  let e7 := recorded e6 (.application .advanceClock)
    { e6.application with clock := e6.application.clock + 1 }
  let p7 := recorded e7 (.activate alice) e7.application
  have noBob : app.includeLatest bob (e5.observeEnvironment app) = .wait := by
    fin_cases slot <;> cases seen <;> rfl
  have s5 : app.round (scheduler q)
      (latePlayers bit slot) e5 = PMF.pure e6 := by
    rw [fixed_round q (latePlayers bit slot) e5 e6 5 .wait rfl
      (by change PMF.pure (app.includeLatest bob _) = PMF.pure .wait; rw [noBob])
      (recorded_wait e5)]
    rfl
  have s6 : app.round (scheduler q)
      (latePlayers bit slot) e6 = PMF.pure e7 := by
    rw [fixed_round q (latePlayers bit slot) e6 e7 6
      (.application .advanceClock) rfl rfl (recorded_clock e6 (by fin_cases slot <;> rfl))]
    rfl
  have s7 : app.round (scheduler q)
      (latePlayers bit slot) e7 = PMF.pure (beforeLottery bit label slot seen) := by
    rw [fixed_round q (latePlayers bit slot) e7 p7 7 (.activate alice)
      rfl rfl (recorded_activation e7)]
    change (PMF.pure (if alice = alice ∧ 2 = 1 + slot.val then opening bit else ⟨none⟩)).map
      (p7.respond app alice) = _
    have test : 2 = 1 + slot.val ↔ slot.val = 1 := by omega
    simp only [true_and, test, PMF.pure_map]
    rfl
  rw [ReactiveApplication.runRounds, s5, PMF.pure_bind,
    ReactiveApplication.runRounds, s6, PMF.pure_bind,
    ReactiveApplication.runRounds, s7, PMF.pure_bind,
    ReactiveApplication.runRounds]

theorem secondLate_opening_packet (bit : Bool) (label : Fin 3) (seen : Bool) :
    app.packet (secondLateDecision bit label 1 seen).application alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩)) =
        (openingMessage bit).payload := by
  rw [windowOpening_packet deadlines leaks alice aliceEvent aliceCandidate
    ⟨.bool, bit⟩ _ [] rfl (by rfl)]
  congr 1

theorem beforeLottery_pending (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (beforeLottery bit label slot seen).network.pending = [openingMessage bit] := by
  fin_cases slot
  · change (beforeBob bit label 0).network.pending = _
    rw [beforeBob_first_network]
    rfl
  · change [(⟨(alice, 0), app.packet (secondLateDecision bit label 1 seen).application alice []
      (disclosureSubmission (.opening aliceEvent aliceCandidate ⟨.bool, bit⟩))⟩ :
        Message Player app.Payload)] = _
    rw [secondLate_opening_packet]
    rfl

theorem beforeLottery_physical (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (beforeLottery bit label slot seen).application =
      { initialPhysical bit label with clock := 2 } := by
  fin_cases slot <;> rfl

theorem beforeLottery_bobRecall (bit : Bool) (label : Fin 3) (slot : Fin 2) (seen : Bool) :
    (beforeLottery bit label slot seen).logs bob =
      (bobObserved bit label slot seen).logs bob := rfl

end Vegas.Examples.LateOpeningLedger
