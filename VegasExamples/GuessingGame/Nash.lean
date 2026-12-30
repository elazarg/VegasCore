module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Blind
public import VegasExamples.GuessingGame.Builder
public import Vegas.Game.Concurrent.Correspondence

@[expose] public section

/-! # The compiled clients guess blindly, and they are a Nash equilibrium

The Nash theorem for concurrent execution applies to this ledger: its builder is timely
(`Vegas.Examples.GuessingGame.timely`), and a failure does not pay in any play of the program. So
the compiled clients of every profile are a Nash equilibrium
(`Vegas.Examples.GuessingGame.clients_nash`). Their guess has the law that it has in the program
(`Vegas.Examples.GuessingGame.clients_report`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph Ledger Interaction GameTheory GameTheory.Protocol
  GameTheory.Math.Probability

variable {risk : Set.Icc (0 : ℝ) 1} {leaks : Leaks} {loss : ℝ}

/-- The clients that the compiler produces for a profile of the program. -/
abbrev clients (leaks : Leaks) (profile : Profile setup.abstractModel.behavioralSignature) :
    Player → (app leaks).Policy :=
  prefixClients setup dependencies patience leaks allowance 0
    (setup.abstractSourceProfile (AdmissionRules.full program) profile)

/-- The ledger as a game in which the players choose clients. -/
abbrev game (risk : Set.Icc (0 : ℝ) 1) (leaks : Leaks) : GameForm Player :=
  ledgerGame setup dependencies patience leaks (builder risk leaks) horizon

/-- **The compiled clients are a Nash equilibrium of the ledger.** -/
theorem clients_nash (fair : 0 ≤ loss)
    (profile : Profile setup.abstractModel.behavioralSignature) :
    IsεNash (game risk leaks) (setup.graphConfigPayoff dependencies secret (utility loss)) 0
      (clients leaks profile) :=
  (ledger_compileAbstractExtension_isεNash_iff setup dependencies patience leaks
    (builder risk leaks) allowance timely relaxed wellFormed meets secret (utility loss)
    profile _ (setup.abstractSourceProfile_extends _ _) finiteBindingTypes (utility_bounded loss)
    (failures_unprofitable fair) 0 0).mp (program_nash loss profile)

/-- What an execution tells about the guess. -/
def ledgerReport (e : (app leaks).Execution) : Option Report :=
  (shown e alice).map fun told => (bitOf e.application.config, told)

/-- The source of a completed execution tells the same as the execution. -/
theorem terminalConfig_report {e : (app leaks).Execution}
    (terminal : e.application.config.cut.Terminal) :
    (rankedSourceConfig? setup dependencies patience leaks ((app leaks).finished e)).map report =
      ledgerReport e := by
  obtain ⟨bit, read⟩ := read_outcome ⟨e.application.config, terminal⟩
  have same := graphObservation_read_eq_rankedSourceConfig setup dependencies patience leaks
    secret (utility 0) (fun _ => 0) e
  rw [← same]
  unfold Setup.graphObservation ledgerReport shown
  rw [read alice, ← bit]
  simp only [dite_eq_left terminal]
  rfl

/-- **The guess of the compiled clients has the law that it has in the program.** -/
theorem clients_report (profile : Profile setup.abstractModel.behavioralSignature) :
    ((app leaks).roundsFrom (initial leaks) (builder risk leaks) (clients leaks profile)
      horizon).map ledgerReport = (programRun profile).map programReport := by
  obtain ⟨ended, law⟩ := ledger_compileAbstractExtension_payoff_distribution setup dependencies
    patience leaks (builder risk leaks) allowance timely relaxed wellFormed meets secret
    (utility 0) profile _ (setup.abstractSourceProfile_extends _ _) 0
  have reports := congrArg (PMF.map fun pair => pair.1.map report) law
  unfold Setup.abstractConfigPayoffLaw at reports
  rw [PMF.map_comp, PMF.map_comp] at reports
  exact (map_congr_on_support _ fun e reached =>
      (terminalConfig_report (ended e reached).1).symm).trans
    reports

end Vegas.Examples.GuessingGame
