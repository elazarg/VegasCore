module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheory.Protocol.BehavioralTerminal
public import GameTheory.Math.Probability.ExpectationComposition

@[expose] public section

/-! # Play until a stopping set

Behavioral play from a history until it reaches a stopping set or a terminal
history (`GameTheory.Protocol.InformationModel.runBehavioralUntil`) is a law on
the first such histories. Terminal play is play until the stopping set followed
by terminal play from there
(`GameTheory.Protocol.InformationModel.runBehavioralTerminalFrom_eq_bind_runBehavioralUntil`).

-/

noncomputable section

namespace GameTheory.Protocol

open GameTheory.Math.Probability

universe uι

variable {ι : Type uι} {E : ExecutionProtocol ι} [E.FiniteMovers]

namespace InformationModel

variable (M : InformationModel E)

/-- One step of play from a nonterminal history reaches only its one-step
extensions, and whatever they reach. -/
theorem mem_support_runBehavioralFrom_one (policies : (i : ι) → M.BehavioralPolicy i)
    {history next : E.History} (running : ¬ E.terminal history.state)
    (member : next ∈ (M.runBehavioralFrom policies 1 history).support) :
    E.HistorySuccessor next history ∧
      ∀ later, E.HistoryReaches next later → E.HistoryReaches history later := by
  rw [M.runBehavioralFrom_succ_of_not_terminal policies 0 running,
    PMF.mem_support_bind_iff] at member
  obtain ⟨draw, _, stepped⟩ := member
  rw [PMF.mem_support_bindOnSupport_iff] at stepped
  obtain ⟨target, realized, reached⟩ := stepped
  change next ∈ (PMF.pure _).support at reached
  rw [PMF.mem_support_pure_iff] at reached
  subst reached
  exact ⟨⟨draw.1, draw.2, realized⟩, fun later reached =>
    ExecutionProtocol.HistoryReaches.step E draw.2 realized reached⟩

open Classical in
/-- **Play until a stopping set.** Behavioral play from a history, one step at a
time, until it reaches a history of the stopping set or a terminal history. -/
def runBehavioralUntil (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) (stopped : E.History → Prop) :
    E.History → PMF E.History :=
  E.historyBackwardRec certificate fun history recurse =>
    if stopped history then PMF.pure history
    else if running : E.terminal history.state then PMF.pure history
    else (M.runBehavioralFrom policies 1 history).bindOnSupport fun next member =>
      recurse next (M.mem_support_runBehavioralFrom_one policies running member).1

theorem runBehavioralUntil_of_stopped (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (stop : stopped history) :
    M.runBehavioralUntil certificate policies stopped history = PMF.pure history := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq, ite_eq_left stop ..]

theorem runBehavioralUntil_of_terminal (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (ended : E.terminal history.state) :
    M.runBehavioralUntil certificate policies stopped history = PMF.pure history := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq]
  split <;> rfl

/-- From an unstopped nonterminal history, play until the stopping set takes
one step and continues. -/
theorem runBehavioralUntil_of_running (certificate : E.WellFoundedHistories)
    (policies : (i : ι) → M.BehavioralPolicy i) {stopped : E.History → Prop}
    {history : E.History} (going : ¬ stopped history) (running : ¬ E.terminal history.state) :
    M.runBehavioralUntil certificate policies stopped history =
      (M.runBehavioralFrom policies 1 history).bind
        (M.runBehavioralUntil certificate policies stopped) := by
  classical
  rw [runBehavioralUntil, ExecutionProtocol.historyBackwardRec_eq, ite_eq_right going ..,
    dite_eq_right running]
  exact PMF.bindOnSupport_eq_bind _ _

/-- A pure current commitment is consumed at the first step. Its continuation
uses the original profile because the information state cannot matter twice. -/
theorem runBehavioralTerminalFrom_commit_eq_bind [DecidableEq ι]
    [∀ i, DecidableEq (M.InfoState i)]
    (certificate : E.WellFoundedHistories) (actsOnce : M.ActsOnceWhereItMatters)
    (profile : ∀ i, M.BehavioralPolicy i) (who : ι) (history : E.History)
    (choice : M.Choice who (M.infoOf who history.trace)) :
    let forced := Profile.update (sig := M.behavioralSignature) profile who
      ((profile who).commit (M.infoOf who history.trace) choice)
    M.runBehavioralTerminalFrom certificate forced history =
      (M.runBehavioralFrom forced 1 history).bind
        (M.runBehavioralTerminalFrom certificate profile) := by
  classical
  intro forced
  rw [M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate forced 1 history]
  apply bind_congr_on_support
  intro next supported
  by_cases ended : E.terminal history.state
  · rw [M.runBehavioralFrom_of_terminal forced 1 ended,
      PMF.mem_support_pure_iff] at supported
    subst next
    simp only [runBehavioralTerminalFrom, E.randomizedBackwardLaw_of_terminal ended]
  rw [M.runBehavioralFrom_succ_of_not_terminal forced 0 ended,
    PMF.mem_support_bind_iff] at supported
  obtain ⟨joint, _drawn, supported⟩ := supported
  rw [PMF.mem_support_bindOnSupport_iff] at supported
  obtain ⟨target, realized, exactNext⟩ := supported
  change next ∈ (PMF.pure (history.extend joint.property realized)).support at exactNext
  cases (PMF.mem_support_pure_iff _ _).mp exactNext
  let draws : ∀ owner, M.Choice owner (M.infoOf owner history.trace) := fun owner =>
    if same : owner = who then same.symm ▸ choice
    else (profile owner (M.infoOf owner history.trace)).support_nonempty.choose
  apply M.runBehavioralTerminalFrom_congr certificate
  intro later reachable running owner
  by_cases own : owner = who
  · subst owner
    obtain ⟨fuel, reachable⟩ := reachable
    have agree := M.commit_agree_of_actsOnce actsOnce profile draws joint.property realized
      later reachable running who
    simpa only [forced, Profile.update_same, draws, dite_true, eq_rec_constant] using agree
  · simp only [forced, Profile.update_of_ne _ _ own]

/-- **Terminal play splits at a stopping set.** Terminal play from a history is
play until the stopping set followed by terminal play from there. -/
theorem runBehavioralTerminalFrom_eq_bind_runBehavioralUntil
    (certificate : E.WellFoundedHistories) (policies : (i : ι) → M.BehavioralPolicy i)
    (stopped : E.History → Prop) (start : E.History) :
    M.runBehavioralTerminalFrom certificate policies start =
      (M.runBehavioralUntil certificate policies stopped start).bind
        (M.runBehavioralTerminalFrom certificate policies) := by
  induction start using certificate.induction with
  | _ history ih =>
  by_cases stop : stopped history
  · rw [M.runBehavioralUntil_of_stopped certificate policies stop, PMF.pure_bind]
  by_cases ended : E.terminal history.state
  · rw [M.runBehavioralUntil_of_terminal certificate policies ended, PMF.pure_bind]
  rw [M.runBehavioralUntil_of_running certificate policies stop ended, PMF.bind_bind,
    M.runBehavioralTerminalFrom_eq_bind_runBehavioralFrom certificate policies 1 history]
  apply bind_congr_on_support
  intro next member
  exact ih next (M.mem_support_runBehavioralFrom_one policies ended member).1

end InformationModel

end GameTheory.Protocol
