module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.ProgramRecordGame
public import Vegas.Game.RecordGame.Network.Mempool

@[expose] public section

/-! # Programs over a network

In a program a player may omit an action. If a player that did this gets a payoff that depends
only on what it did, then the actions can travel as messages that may be late and lost, and all
laws of results in sequential equilibrium are kept
(`Vegas.SourceProgram.Setup.Settles.results_subset`).

If in addition the payoff after a failure is fixed and nobody prefers it, then the same holds for
the program in which everyone follows the rules
(`Vegas.SourceProgram.Setup.intended_results_kept`). These are the first two steps of
the tower.

They hold for programs whose initial state is known and whose guards accept everything.
-/

noncomputable section

namespace Vegas

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability SourceProgram

namespace SourceProgram.Setup

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

/-- The initial state is known, there are finitely many values, and the guards accept all of
them. -/
class Elementary (setup : Setup (Player := Player) (L := L)) : Prop where
  certain (setup) : ∃ initial, setup.initialDistribution = PMF.pure initial
  finite (setup) : setup.program.FiniteBindingTypes
  wellFormed (setup) : setup.WellFormed
  accepts (setup) : setup.program.Unguarded

variable (setup : Setup (Player := Player) (L := L)) [setup.Elementary]

instance : setup.FiniteInitialSupport := by
  obtain ⟨initial, certain⟩ := Elementary.certain setup
  exact ⟨by rw [certain, PMF.support_pure]; exact Set.finite_singleton _⟩

/-- The program as a record game. -/
abbrev form : RecordForm (setup.informationModel (.values setup.program)) :=
  setup.recordForm (Elementary.certain setup).choose_spec (Elementary.finite setup) _

variable {setup} {payoff : Player → setup.ProtocolState → ℝ}
  {exit : Player → List (OwnAction Player L) → ℝ}

variable (payoff exit) in
/-- What a player gets after a failure depends only on what it did. -/
def Settles : Prop :=
  ∀ who {state : SourceProgram.ProtocolState setup.program},
    (setup.executionProtocol (.values setup.program)).Trace (some state) →
      ProtocolState.terminal setup.program state →
        who ∈ ProtocolState.defaulted setup.program state →
          payoff who (some state) = exit who (setup.ownHistory who (some state))

/-- Players may fail by omitting an action. -/
abbrev Settles.failures (settles : Settles payoff exit) : setup.form.Failures payoff :=
  setup.failures (Elementary.certain setup).choose_spec (Elementary.finite setup)
    (Elementary.wellFormed setup) (Elementary.accepts setup) exit settles

/-- A player that failed has a failed reveal in the end. -/
theorem failedReveals_pos_of_defaulted {who : Player}
    {state : SourceProgram.ProtocolState setup.program}
    (trace : (setup.executionProtocol (.values setup.program)).Trace (some state))
    (gone : who ∈ ProtocolState.defaulted setup.program state)
    {final : Config Player L setup.program.terminalCtx}
    (read : ProtocolState.readout setup.program state = some final) :
    1 ≤ failedReveals setup.program who (publicOutcome setup.program final) := by
  have owes : ∀ {state} (_ : (setup.executionProtocol (.values setup.program)).Trace state),
      state.elim True fun state => ProtocolState.IntendedFor who setup.program state ∨
        ProtocolState.OwesFailure who setup.program state := by
    intro state trace
    induction trace with
    | start => trivial
    | @extend source _ prior joint legal reached ih =>
        cases source with
        | none =>
            obtain ⟨_, drawn, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            exact .inl (ProtocolState.intendedFor_entry setup.program _
              ((setup.initialConfig_intended (Elementary.wellFormed setup) drawn).intendedFor who))
        | some source =>
            obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
            exact ProtocolState.intendedForOrOwes_step who setup.program source joint _ ih moved
  exact ProtocolState.failedReveals_pos_of_owesFailure who setup.program state
    ((owes trace).resolve_left fun intended =>
      ProtocolState.not_excluded_of_intendedFor who setup.program state intended gone) read

instance [Finite Player] : Finite (setup.executionProtocol (.values setup.program)).History :=
  setup.finite_history (Elementary.finite setup) _

variable [Fintype Player]

/-- The deadlines of the program: every action has one. -/
abbrev Settles.deadlines (settles : Settles payoff exit) :
    setup.form.game.Deadlines settles.failures.utility :=
  settles.failures.deadlines

/-- A state of the program over a network, read as a state of the program. -/
def Settles.read {settles : Settles payoff exit} (N : RecordGame.Network settles.deadlines)
    (state : N.game.State) : setup.ProtocolState :=
  setup.form.read (N.read state)

/-- **Every network keeps every equilibrium result of the program.** -/
theorem Settles.results_subset (settles : Settles payoff exit)
    (N : RecordGame.Network settles.deadlines) :
    setup.Results (.values setup.program) payoff ⊆
      PMF.map (Settles.read N) '' N.game.Results N.utility :=
  have : Nonempty ((who : Player) →
      (setup.informationModel (.values setup.program)).BehavioralPolicy who) :=
    ⟨(setup.uniformReference (Elementary.finite setup) (.values setup.program)).strategy⟩
  settles.failures.results_subset
    (setup.protocol_bounded (.values setup.program)).wellFoundedHistories
    (setup.protocol_decisionRecall (.values setup.program)) N

/-- The program over a network on which everyone sees pending messages. -/
abbrev Settles.mempool (settles : Settles payoff exit) (patience : ℕ) (q : ℝ) (nonneg : 0 ≤ q)
    (proper : q ≤ 1) : RecordGame.Network settles.deadlines :=
  .mempool settles.deadlines (fun timed sends reached reached' =>
    settles.failures.move_certain (fun {h i} acts joint legal => by
      obtain ⟨state, _⟩ := h
      cases state with
      | none => exact acts.elim
      | some state =>
          obtain ⟨after, same⟩ := ProtocolState.step_eq_pure_of_actor i i _ state joint acts
          exact ⟨some after, (congrArg (PMF.map some) same).trans (PMF.pure_map _ _)⟩)
      timed sends.1 reached reached') patience q nonneg proper

/-- **A program and its record game have the same results.** -/
theorem results_eq {payoff' : Option Player → setup.form.game.State → ℝ}
    (pays : ∀ who {state : SourceProgram.ProtocolState setup.program}
      (trace : (setup.executionProtocol (.values setup.program)).Trace (some state)),
        ProtocolState.terminal setup.program state →
          payoff' (some who) (setup.form.state ⟨_, trace⟩) = payoff who (some state)) :
    PMF.map setup.form.read '' setup.form.game.Results payoff' =
      setup.Results (.values setup.program) payoff :=
  have : Nonempty ((who : Player) →
      (setup.informationModel (.values setup.program)).BehavioralPolicy who) :=
    ⟨(setup.uniformReference (Elementary.finite setup) (.values setup.program)).strategy⟩
  setup.form.results_eq (setup.protocol_bounded (.values setup.program)).wellFoundedHistories
    (setup.protocol_decisionRecall (.values setup.program)) fun ⟨state, trace⟩ who stopped => by
      cases state with
      | none => exact stopped.elim
      | some state => exact pays who trace stopped

/-- Only payoffs at the end of a play matter. -/
theorem results_congr {payoff' : Player → setup.ProtocolState → ℝ}
    (same : ∀ who {state : SourceProgram.ProtocolState setup.program},
      (setup.executionProtocol (.values setup.program)).Trace (some state) →
        ProtocolState.terminal setup.program state →
          payoff who (some state) = payoff' who (some state)) :
    setup.Results (.values setup.program) payoff =
      setup.Results (.values setup.program) payoff' := by
  let paid (who : Option Player) (state : setup.form.game.State) : ℝ :=
    who.elim 0 fun who => payoff who (setup.form.read state)
  have read who {state} (trace : (setup.executionProtocol (.values setup.program)).Trace state) :
      paid (some who) (setup.form.state ⟨state, trace⟩) = payoff who state :=
    congrArg (payoff who) (RecordForm.read_state (R := setup.form) ⟨state, trace⟩)
  exact (results_eq (payoff' := paid) fun who _ trace _ => read who trace).symm.trans
    (results_eq fun who _ trace stopped => (read who trace).trans (same who trace stopped))

/-! ## Following the rules -/

/-- **Two steps of the tower.** Suppose a player that failed gets a fixed payoff, which is at most
what it gets if everyone follows the rules. Then every law of results of a sequential
equilibrium in which everyone has to follow the rules is one of the program over any network,
where players may omit their actions, send them late and lose them. -/
theorem intended_results_kept {fixed : Player → ℝ} {Parameter : Type}
    (parameter : State L setup.context → Parameter)
    (utility : Parameter × PublicOutcome setup.program → Player → ℝ)
    (settles : Settles payoff fun who _ => fixed who)
    (plays : ∀ who state final, setup.protocolReadout state = some final →
      who ∉ final.defaulted →
        payoff who state = utility (setup.parameterOutcome parameter final) who)
    (below : ∀ (final : setup.intendedProtocol.History) terminal,
      setup.protocolReadout final.state = some terminal →
        ∀ who, fixed who ≤ utility (setup.parameterOutcome parameter terminal) who)
    (N : RecordGame.Network settles.deadlines)
    {intended : setup.intendedModel.BehavioralAssessment}
    (equilibrium : setup.IntendedSequentialEquilibrium parameter utility intended) :
    ∃ law ∈ N.game.Results N.utility,
      law.map (fun state => setup.protocolReadout (Settles.read N state)) =
        (setup.intendedModel.runBehavioralTerminalFrom
          setup.intended_bounded.wellFoundedHistories intended.strategy
          setup.intendedProtocol.initHistory).map
            fun final => setup.protocolReadout final.state := by
  obtain ⟨target, sequential, -, -, -, same⟩ :=
    setup.intended_sequentialEquilibrium_preserved (.values setup.program)
      (Elementary.finite setup) (Elementary.wellFormed setup) parameter utility fixed below intended
      equilibrium
  have pays : setup.Results (.values setup.program) _ = setup.Results _ payoff :=
    results_congr (payoff := fun who state => (setup.protocolReadout state).elim 0 fun terminal =>
      exclusionUtility setup.program fixed utility (setup.parameterOutcome parameter terminal) who)
      fun who state trace stopped => by
        obtain ⟨final, read⟩ := setup.exists_protocolReadout_of_terminal
          (.values setup.program) (state := some state) stopped
        rw [read]
        by_cases gone : who ∈ final.defaulted
        · refine (exclusionUtility_of_defaulted _ _ _ gone).trans
            (settles who trace stopped ?_).symm
          rwa [ProtocolState.defaulted_eq_of_readout setup.program state read]
        · exact (exclusionUtility_of_not_defaulted _ _ _ gone).trans
            (plays who (some state) final read gone).symm
  obtain ⟨law, isResult, reads⟩ := settles.results_subset N
    (pays.subset ⟨target, sequential, rfl⟩)
  refine ⟨law, isResult, ?_⟩
  have readouts := congrArg (PMF.map Prod.fst) same
  have results := congrArg (PMF.map setup.protocolReadout) reads
  rw [PMF.map_comp, PMF.map_comp] at readouts results
  exact results.trans readouts

end SourceProgram.Setup

end Vegas
