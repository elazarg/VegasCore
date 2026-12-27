module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Calendar
public import Vegas.Ledger.Execution.StateInvariant

@[expose] public section

/-! # What a completed execution is worth

The payoffs of the program can be read from Bob's bit and from the two published results
(`Vegas.Examples.GuessingGame.payoff_eq`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss : ℝ}

/-! ## Bob's bit -/

abbrev bitInput : graph.InputId := ⟨0, by decide⟩

/-- Bob's bit, as the contract of the ledger was started with it. -/
def bitOf (config : graph.Config) : Bool := config.inputs bitInput

theorem bitOf_steps {before after : graph.Config}
    (path : Relation.ReflTransGen Config.Step before after) : bitOf after = bitOf before :=
  congrFun (Config.Step.path_inputs_eq path) bitInput

theorem respond_bit (e : (app leaks).Execution) (who : Player) (action : (app leaks).Action) :
    bitOf (e.respond (app leaks) who action).application.config = bitOf e.application.config :=
  bitOf_steps ((reactiveApplication_graphSteps deadlines leaks).respond e who action)

theorem step_bit {e next : (app leaks).Execution} {cmd : (app leaks).Command}
    (moved : next ∈ (e.environmentStep (app leaks) cmd).support) :
    bitOf next.application.config = bitOf e.application.config :=
  bitOf_steps ((reactiveApplication_graphSteps deadlines leaks).environmentStep e next cmd moved)

/-- **The calendar holds, and Bob's bit does not change.** -/
theorem withBit (bit : Bool) : (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
    fun c => OnSchedule c ∧ bitOf c.execution.application.config = bit where
  respond remaining who e action valid _ :=
    ⟨(onSchedule (risk := risk)).respond remaining who e action valid.1 trivial,
      (respond_bit e who action).trans valid.2⟩
  environment remaining e next cmd valid chosen moved :=
    ⟨onSchedule.environment remaining e next cmd valid.1 chosen moved,
      (step_bit moved).trans valid.2⟩

/-- **A result never changes.** -/
theorem lasting (event : graph.EventId) (value : PublicationResult Bool) :
    (app leaks).TurnInvariant (builder risk leaks) (fun _ _ _ => True)
      fun c => OnSchedule c ∧ result c.execution.application.config event = some value where
  respond remaining who e action valid _ := by
    refine ⟨(onSchedule (risk := risk)).respond remaining who e action valid.1 trivial, ?_⟩
    change result (e.respond (app leaks) who action).application.config event = _
    rw [(respond_kept valid.1.kept valid.1.quiet who action).2.2.1]
    exact valid.2
  environment remaining e next cmd valid chosen moved :=
    ⟨onSchedule.environment remaining e next cmd valid.1 chosen moved,
      (stepped valid.1 chosen moved).changes.lasting valid.2⟩

/-! ## The payoffs -/

/-- What the program publishes for a player is its result on the ledger, and the program has
Bob's bit. -/
theorem read_outcome (outcome : graph.gameSignature.Outcome) :
    let source := setup.eventParameterOutcome secret
      ⟨rankedConfig (graph := graph) outcome.1 outcome.2,
        rankedConfig_terminal (graph := graph) outcome.1 outcome.2⟩
    source.1 = bitOf outcome.1 ∧ ∀ who,
      result outcome.1 (reveal who) = some (published source.2 who) := by
  intro source
  let ranked : {config : (toProgramOrderGraph program).Config // config.cut.Terminal} :=
    ⟨rankedConfig (graph := graph) outcome.1 outcome.2,
      rankedConfig_terminal (graph := graph) outcome.1 outcome.2⟩
  obtain ⟨state, _, agree⟩ := exists_decodeState_agrees (terminalRefs program) ranked.1.store
    fun field => ranked.1.store_available_of_terminal ranked.2 field
  have decoded : terminalState program ranked = state := terminalState_eq program ranked state agree
  constructor
  · change secret (initialState program (terminalState program ranked)) = _
    rw [decoded]
    exact (Option.some.inj (agree (.there (.there (.there (.there .here)))))).symm
  · intro who
    change _ = some (published ⟨sourcePublicEnv (terminalState program ranked), _⟩ who)
    rw [decoded]
    have read : result outcome.1 (reveal who) =
        cast (congrArg (fun kind => Option (EventField.Value kind)) (output_reveal who))
          (outcome.1.outputs (reveal who)) := by
      unfold result
      generalize outcome.1.outputs (reveal who) = value
      cases who <;> cases value <;> rfl
    rw [read]
    cases who
    · exact agree (.there .here)
    · exact agree .here

theorem OnSchedule.finished {remaining : ℕ} {actor : Option Player} {e : (app leaks).Execution}
    (valid : OnSchedule ⟨remaining, actor, e⟩) (last : remaining = 0) :
    e.environmentRecall.length = 22 := by
  subst last
  exact (Nat.zero_add _).symm.trans valid.budget

theorem OnSchedule.terminal {e : (app leaks).Execution} (valid : OnSchedule ⟨0, none, e⟩) :
    e.application.config.cut.Terminal := by
  have position := valid.finished rfl
  refine Finset.eq_univ_of_forall fun event => result_ne_none.mp ?_
  obtain ⟨who, rfl | rfl⟩ := event_cases event
  · exact valid.committed who (((firstPacket_le who).2.2.1.trans (by decide)).trans position.ge)
  · exact valid.revealed who ((firstPacket_le who).2.2.2.2.trans position.ge)

/-- **The payoffs of the program, read from the ledger.** -/
theorem payoff_eq {e : (app leaks).Execution} (valid : OnSchedule ⟨0, none, e⟩)
    {results : Player → PublicationResult Bool} (known : ∀ who, shown e who = some (results who))
    (who : Player) : payoff leaks loss ((app leaks).finished e) who =
      worth loss (bitOf e.application.config) results who := by
  have terminal := valid.terminal
  obtain ⟨bit, read⟩ := read_outcome ⟨e.application.config, terminal⟩
  change setup.graphConfigPayoff dependencies _ _ e.application.config who = _
  rw [setup.graphConfigPayoff_terminal dependencies _ _ _ terminal]
  have same : results = _ := funext fun p => Option.some.inj ((known p).symm.trans (read p))
  rw [same, ← bit]
  rfl

theorem payoff_bounded (state : (app leaks).ProtocolState) (who : Player) :
    |payoff leaks loss state who| ≤ 1 + |loss| := by
  cases state with
  | none => exact abs_zero.trans_le (by positivity)
  | some control =>
      change |setup.graphConfigPayoff dependencies _ _ control.execution.application.config who| ≤ _
      unfold Setup.graphConfigPayoff
      split
      · exact worth_bounded _ _ _ _
      · rw [abs_zero]; positivity

/-- At the end each player has a result. -/
theorem OnSchedule.results {e : (app leaks).Execution} (valid : OnSchedule ⟨0, none, e⟩) :
    ∃ results : Player → PublicationResult Bool, ∀ who, shown e who = some (results who) :=
  Classical.skolem.mp fun who => Option.ne_none_iff_exists'.mp (valid.revealed who
    ((firstPacket_le who).2.2.2.2.trans (valid.finished rfl).ge))

theorem OnSchedule.guess {e : (app leaks).Execution} (valid : OnSchedule ⟨0, none, e⟩) :
    ∃ guess, shown e alice = some guess :=
  valid.results.elim fun results known => ⟨results alice, known alice⟩

/-! ## The start of the ledger -/

/-- The ledger before the first command. -/
abbrev opened (bit : Bool) : Ledger.State graph :=
  State.initial (setup.eventInputs (draw bit))

variable (leaks) in
/-- The execution before the first command. -/
abbrev begin_ (bit : Bool) : (app leaks).Execution :=
  ReactiveApplication.Execution.initial (app leaks) (opened bit)

theorem bitOf_opened (bit : Bool) : bitOf (opened bit).config = bit := rfl

theorem initial_eq : initial leaks = (uniformLaw Bool).map opened :=
  (congrArg _ (PMF.map_comp _ _ _)).trans (PMF.map_comp _ _ _)

theorem result_opened (bit : Bool) (event : graph.EventId) :
    result (opened bit).config event = none := rfl

theorem not_disqualified_opened (bit : Bool) : (opened bit).config.disqualified = ∅ := rfl

theorem kept_opened (bit : Bool) : Kept (opened bit) where
  started who _ := by
    have ready : (Config.initial (graph := graph) (setup.eventInputs (draw bit))).cut.Ready
        (commit who) := commit_ready (Finset.notMem_empty _)
    change State.refreshReady _ 0 (fun _ => none) (commit who) = _
    unfold State.refreshReady
    rw [dite_eq_left ready, actor_commit]
    rfl
  live event ready := by
    change (State.refreshReady _ 0 (fun _ => none) event).isSome
    unfold State.refreshReady
    obtain ⟨who, acting⟩ := actor_event event
    split
    · rw [acting]
      rfl
    · next closed => exact absurd ready closed
  timed event time activated := by
    change State.refreshReady _ 0 (fun _ => none) event = some time at activated
    unfold State.refreshReady at activated
    split at activated
    · split at activated
      · cases activated
      · cases activated
        exact Nat.zero_le _
    · cases activated
  settled late := by cases late
  disqualified who impossible := absurd impossible (Finset.notMem_empty _)
  faithful _ _ impossible := by cases impossible

theorem quiet_opened (bit : Bool) : Quiet (opened bit) := by
  intro event automatic
  obtain ⟨_, _, impossible⟩ := automatic.owned
  exact Finset.notMem_empty _ impossible

theorem onSchedule_begin (bit : Bool) : OnSchedule ⟨horizon, none, begin_ leaks bit⟩ where
  budget := rfl
  kept := kept_opened bit
  quiet := quiet_opened bit
  books := {
    binding := State.initial_bindingInvariant _
    slots := fun who serial _ => State.initial_candidate _ who (.prepared serial)
    issued := MessageNetwork.Satisfies.empty
    inputs := (app leaks).initial_inputRecall _
    serial := (app leaks).initial_serialRecall _
    serials := MessageNetwork.SerialsBeforeNext.empty }
  clock := rfl
  turn _ := rfl
  acts _ impossible := by cases impossible
  waiting _ := Nat.zero_le _
  unborn who _ := result_opened bit _
  committed who late := by
    change bindingPacket who ≤ 0 at late
    cases who <;> cases late
  revealed who late := by
    change lastPacket who ≤ 0 at late
    cases who <;> cases late
  early _ _ impossible := by cases impossible

end Vegas.Examples.GuessingGame
