module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Program
public import Vegas.Game.Program.AuthenticOpening
public import Vegas.Game.Graph.UnprofitableFailures

@[expose] public section

/-! # In the program Alice guesses blindly

When Alice commits to its guess it has seen nothing that depends on Bob's bit. So whatever the
players do, Alice's guess is independent of the bit (`Vegas.Examples.GuessingGame.program_report`),
and it is wrong with probability one half. Every profile of the program is a Nash equilibrium
(`Vegas.Examples.GuessingGame.program_nash`), and a failure never pays
(`Vegas.Examples.GuessingGame.failures_unprofitable`).
-/

noncomputable section

namespace Vegas.Examples.GuessingGame

open SourceProgram EventGraph GameTheory GameTheory.Protocol GameTheory.Math.Probability

/-- Bob's bit, and what Alice has published. -/
abbrev Report := Bool × PublicationResult Bool

def report (terminal : Config Player simpleExpr program.terminalCtx) : Report :=
  let outcome := setup.parameterOutcome secret terminal
  (outcome.1, published outcome.2 alice)

/-! ## Failures -/

/-- The failed reveals of a player are those that the payoffs count. -/
theorem failedReveals_eq (outcome : PublicOutcome program) (who : Player) :
    failedReveals program who outcome = if (published outcome who).isFailure then 1 else 0 := by
  unfold failedReveals
  change (List.filter (fun cell => _) [_, _]).length = _
  rw [List.filter_cons, List.filter_cons, List.filter_nil]
  change (if (decide (alice = who) && !(published outcome alice).isSuccess) = true then
      _ :: (if (decide (bob = who) && !(published outcome bob).isSuccess) = true then [_] else [])
    else if (decide (bob = who) && !(published outcome bob).isSuccess) = true then [_]
    else []).length = _
  have swap (value : PublicationResult Bool) : (!value.isSuccess) = value.isFailure := by
    cases value <;> rfl
  rw [swap, swap]
  cases who <;> generalize (published outcome alice).isFailure = first <;>
    generalize (published outcome bob).isFailure = second <;>
      cases first <;> cases second <;> rfl

theorem published_of_clean {outcome : PublicOutcome program}
    (clean : ∀ who, failedReveals program who outcome = 0) (who : Player) :
    ∃ value, published outcome who = .success value := by
  have none_ := clean who
  rw [failedReveals_eq] at none_
  cases known : published outcome who with
  | success value => exact ⟨value, rfl⟩
  | failure =>
      rw [known] at none_
      cases none_

/-- A failure never pays, for any loss that is not negative. -/
theorem failures_unprofitable {loss : ℝ} (fair : 0 ≤ loss) :
    setup.FailuresUnprofitable secret (utility loss) := by
  intro failing completing _ who _ failed clean
  change 1 ≤ failedReveals program who (publicOutcome program failing) at failed
  rw [failedReveals_eq] at failed
  have mine : (published (publicOutcome program failing) who).isFailure = true := by
    by_contra kept
    rw [ite_eq_right kept] at failed
    cases failed
  refine le_trans (b := 0) ((worth_of_failure loss _ mine).trans_le ?_)
    (worth_nonneg loss _ (published_of_clean clean) who)
  split <;> linarith

theorem utility_bounded (loss : ℝ) (who : Player) :
    ∃ bound, ∀ outcome, |utility loss outcome who| ≤ bound :=
  ⟨1 + |loss|, fun _ => worth_bounded _ _ _ _⟩

/-! ## The guess and the bit -/

private def firstView (bit : Bool) : DecisionView (L := simpleExpr) alice initialCtx :=
  (Config.initial (draw bit)).view alice

/-- Alice does not see Bob's bit. -/
private theorem sameView (bit : Bool) : firstView bit = firstView false := by
  suffices equal : sourceObserve alice (draw bit) = sourceObserve alice (draw false) from
    congrArg (fun observation => DecisionView.mk observation ⟨[]⟩ []) equal
  apply congrArg SourceObservation.mk
  funext name cell member
  cases member with
  | here => rfl
  | there member => cases member

/-- What a commitment without a value means. -/
private def meaning (choice : Option (PublicationResult Bool)) : PublicationResult Bool :=
  choice.getD .failure

/-- Alice is disqualified by its commitment only if it does not commit. -/
private theorem disqualified_silent {bit : Bool} {choice other : Option (PublicationResult Bool)}
    (disqualified : alice ∈ (commitSuccessor 2 (⟨[]⟩ : SourceGuard simpleExpr _ bob 2 .bool)
      (commitSuccessor 1 (⟨[]⟩ : SourceGuard simpleExpr _ alice 1 .bool) (Config.initial (draw bit))
        choice) other).disqualified) : choice = none := by
  revert disqualified
  cases bit <;> rcases choice with _ | (_ | _) | _ <;> rcases other with _ | (_ | _) | _ <;>
    decide +revert

private theorem run_report (profile : BehavioralProfile program)
    (disclosing : ∀ who, Disclosing program (profile who)) (bit : Bool) :
    (SourceProgram.run program profile (draw bit)).map report =
      (commitKernel profile (firstView false) (by decide)).map fun choice =>
        (bit, meaning choice) := by
  have opens (view) (active) :
      revealKernel (afterCommit (afterCommit profile)) view active = PMF.pure true :=
    eq_pure_true_of_false_not_mem ((disclosing alice).1 rfl view active)
  have active : alice ∉ (Config.initial (draw bit)).disqualified := Finset.notMem_empty _
  have kernel : commitKernel profile (firstView bit) active =
      commitKernel profile (firstView false) (by decide) := by
    congr 1
    exact sameView bit
  change (runFrom program profile (Config.initial (draw bit))).map report = _
  unfold program
  rw [runFrom_commit, dite_eq_right active]
  change PMF.map report ((commitKernel profile (firstView bit) active).bind _) = _
  rw [kernel, PMF.map_bind]
  change _ = (commitKernel profile (firstView false) _).bind fun choice =>
    PMF.pure (bit, meaning choice)
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  rw [runFrom_commit, PMF.map_bind]
  refine Eq.trans (congrArg (PMF.bind _) (funext fun other => ?_))
    (PMF.bind_const _ (PMF.pure (bit, meaning choice)))
  rw [runFrom_reveal, PMF.map_bind]
  split
  on_goal 2 => rw [opens]
  all_goals
    rw [PMF.pure_bind, runFrom_reveal, PMF.map_bind]
    refine Eq.trans (congrArg (PMF.bind _) (funext fun last => ?_)) (PMF.bind_const _ _)
    refine (PMF.pure_map _ _).trans (congrArg PMF.pure ?_)
  · next inactive =>
      obtain rfl := disqualified_silent inactive
      rcases other with _ | _ | _ <;> cases last <;> rfl
  · rcases choice with _ | _ | _ <;> rcases other with _ | _ | _ <;> cases last <;> rfl

/-- What a history of the program tells about the guess. -/
def programReport (final : setup.intendedProtocol.History) : Option Report :=
  (setup.protocolReadout final.state).map report

/-- The histories that a profile of the program produces. -/
abbrev programRun (profile : Profile setup.intendedModel.behavioralSignature) :
    PMF setup.intendedProtocol.History :=
  setup.intendedModel.runBehavioral profile (instructionCount setup.program + 1)

theorem programRun_readout (profile : Profile setup.intendedModel.behavioralSignature) :
    (programRun profile).map (fun final => setup.protocolReadout final.state) =
      (setup.run (setup.decodeBehavioralProfile (CommitmentInterface.values setup.program)
        (setup.intendedSourceProfile (CommitmentInterface.values setup.program) profile))).map
        some := by
  have law := setup.intendedOpeningProfile_runFrom wellFormed profile
    (instructionCount setup.program + 1) setup.intendedProtocol.initHistory le_rfl
  have same := setup.continuationDistribution_eq_of_intended_extension wellFormed
    (CommitmentInterface.values setup.program) profile _
    (setup.intendedSourceProfile_extends _ _) setup.intendedProtocol.initHistory
  rw [← same] at law
  exact law

/-- A history that ends the program tells a guess, since nobody can fail. -/
theorem programReport_success {final : setup.intendedProtocol.History} {bit : Bool}
    {result_ : PublicationResult Bool} (known : programReport final = some (bit, result_)) :
    ∃ value, result_ = .success value := by
  obtain ⟨terminal, read, same⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨value, success⟩ :=
    published_of_clean (setup.intended_no_failed_reveals wellFormed final read) alice
  exact ⟨value, (congrArg Prod.snd same).symm.trans success⟩

/-- The law of a guess that is independent of the bit. -/
def blind (guess : PMF Bool) : PMF (Option Report) :=
  (uniformLaw Bool).bind fun bit => guess.map fun value => some (bit, .success value)

/-- What Alice commits to in a play of the program. -/
private def committed (profile : Profile setup.intendedModel.behavioralSignature) :
    PMF (PublicationResult Bool) :=
  (commitKernel (setup.decodeBehavioralProfile (CommitmentInterface.values setup.program)
    (setup.intendedSourceProfile (CommitmentInterface.values setup.program) profile))
      (firstView false) (by decide)).map meaning

private theorem program_law (profile : Profile setup.intendedModel.behavioralSignature) :
    (programRun profile).map programReport = (uniformLaw Bool).bind fun bit =>
      (committed profile).map fun result_ => some (bit, result_) := by
  have disclosing := setup.intendedSourceProfile_disclosing
    (CommitmentInterface.values setup.program) profile
  have read := congrArg (PMF.map (Option.map report)) (programRun_readout profile)
  rw [PMF.map_comp, PMF.map_comp] at read
  refine read.trans ?_
  change PMF.map (some ∘ report) (((uniformLaw Bool).map draw).bind _) = _
  rw [PMF.bind_map, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [← PMF.map_comp]
  refine (congrArg (PMF.map some) (run_report _ disclosing bit)).trans ?_
  rw [committed, PMF.map_comp, PMF.map_comp]
  rfl

/-- **In the program the guess is independent of the bit**, whatever the players do. -/
theorem program_report (profile : Profile setup.intendedModel.behavioralSignature) :
    ∃ guess, (programRun profile).map programReport = blind guess := by
  have law := program_law profile
  refine ⟨(committed profile).map fun result_ => match result_ with
    | .success value => value
    | .failure => false, law.trans ?_⟩
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [PMF.map_comp]
  refine map_congr_on_support _ fun result_ chosen => ?_
  have reached : some (bit, result_) ∈ ((programRun profile).map programReport).support := by
    rw [law]
    exact (PMF.mem_support_bind_iff ..).mpr ⟨bit, mem_support_uniformLaw bit,
      (PMF.mem_support_map_iff ..).mpr ⟨result_, chosen, rfl⟩⟩
  obtain ⟨final, _, known⟩ := (PMF.mem_support_map_iff ..).mp reached
  obtain ⟨value, rfl⟩ := programReport_success known
  rfl

/-- What Alice knows when it commits. -/
private def firstInfo : setup.ProtocolView alice := some (.inl (firstView false))

private def commitTo (value : Bool) : setup.intendedModel.Choice alice firstInfo :=
  ⟨some (.commit alice 1 .bool (some (.success value))),
    ⟨rfl, some value, fun _ _ _ => rfl, nofun, rfl⟩⟩

/-- **Every blind guess is the guess of some play of the program.** -/
theorem program_guess (guess : PMF Bool) : ∃ profile, (programRun profile).map programReport =
    blind guess := by
  classical
  let fallback (who : Player) : setup.intendedModel.Policy who
    | none => ⟨none, rfl⟩
    | some view => ⟨_, (ProtocolView.offeredMenu_nonempty false who setup.program view).choose_spec⟩
  let profile : Profile setup.intendedModel.behavioralSignature :=
    Function.update (fun who view => PMF.pure (fallback who view)) alice fun view =>
      if first : view = firstInfo then first ▸ guess.map commitTo
      else PMF.pure (fallback alice view)
  have here : profile alice firstInfo = guess.map commitTo :=
    (congrFun (Function.update_self ..) firstInfo).trans (dite_eq_left rfl)
  have kernel : committed profile = guess.map .success := by
    unfold committed
    change PMF.map meaning (((profile alice firstInfo).map _).map _) = _
    rw [here, PMF.map_comp, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · guess) (funext fun value => ?_)
    change meaning (OwnAction.binding (L := simpleExpr) alice 1 .bool
      (some (.commit alice 1 .bool (some (.success value))))) = _
    rw [OwnAction.binding_commit]
    rfl
  refine ⟨profile, (program_law profile).trans ?_⟩
  rw [kernel]
  refine congrArg (PMF.bind _) (funext fun bit => ?_)
  rw [PMF.map_comp]
  rfl

/-- What a blind guess is worth on average, if every fixed guess is worth the same. -/
theorem blind_value (guess : PMF Bool) (score : Option Report → ℝ) (value : ℝ)
    (fair : ∀ fixed, (score (some (true, .success fixed)) + score (some (false, .success fixed))) /
      2 = value) : expect (blind guess) score = value := by
  have swap : blind guess =
      guess.bind fun fixed => (uniformLaw Bool).map fun bit => some (bit, .success fixed) :=
    PMF.bind_comm ..
  rw [swap, expect_bind_of_finite]
  refine (congrArg (expect guess) (funext fun fixed => ?_)).trans (expect_constant guess value)
  rw [expect_map, expect_fair]
  exact fair fixed

/-- One for a wrong guess, and nothing otherwise. -/
def missed : Option Report → ℝ
  | some (bit, .success value) => if value = bit then 0 else 1
  | _ => 0

/-- **In the program the guess is wrong with probability one half.** -/
theorem program_missed (profile : Profile setup.intendedModel.behavioralSignature) :
    expect ((programRun profile).map programReport) missed = 1 / 2 := by
  obtain ⟨guess, law⟩ := program_report profile
  rw [law]
  exact blind_value guess _ _ fun fixed => by cases fixed <;> norm_num [missed]

/-! ## The payoffs of the program -/

/-- What a history of the program is worth. -/
def programPayoff (loss : ℝ) (final : setup.intendedProtocol.History) (who : Player) : ℝ :=
  (setup.protocolReadout final.state).elim 0 fun terminal =>
    utility loss (setup.parameterOutcome secret terminal) who

/-- Alice's payoff can be read from the report, and Bob gets nothing. -/
theorem programPayoff_eq (loss : ℝ) (final : setup.intendedProtocol.History) (who : Player) :
    programPayoff loss final who = if who = alice then
      (programReport final).elim 0 fun told => worth loss told.1 (fun _ => told.2) alice
        else 0 := by
  unfold programPayoff programReport
  cases read : setup.protocolReadout final.state with
  | none => cases who <;> rfl
  | some terminal =>
      cases who with
      | false => rfl
      | true =>
          exact worth_of_success loss _
            (published_of_clean (setup.intended_no_failed_reveals wellFormed final read))

/-- What a player gets in the program does not depend on what the players do. -/
theorem program_value (loss : ℝ) (profile : Profile setup.intendedModel.behavioralSignature)
    (who : Player) : expect (programRun profile) (programPayoff loss · who) =
      if who = alice then 1 / 2 else 0 := by
  rw [show (programPayoff loss · who) = _ from funext fun final => programPayoff_eq loss final who]
  split
  · obtain ⟨guess, law⟩ := program_report profile
    let score (told : Option Report) : ℝ :=
      told.elim 0 fun told => worth loss told.1 (fun _ => told.2) alice
    refine (expect_map programReport (programRun profile) score).symm.trans ?_
    rw [law]
    exact blind_value guess _ _ fun fixed => by cases fixed <;> norm_num [score, worth]
  · exact expect_constant _ _

/-- **Every profile of the program is a Nash equilibrium.** -/
theorem program_nash (loss : ℝ) (profile : Profile setup.intendedModel.behavioralSignature) :
    IsεNash (setup.intendedModel.toBehavioralGameForm (instructionCount setup.program + 1))
      (programPayoff loss) 0 profile := by
  have bounded (final : setup.intendedProtocol.History) (who : Player) :
      |programPayoff loss final who| ≤ 1 + |loss| := by
    unfold programPayoff
    cases setup.protocolReadout final.state with
    | none => exact abs_zero.trans_le (by positivity)
    | some terminal => exact worth_bounded _ _ _ _
  refine (isεNash_iff_expect_le_of_integrable _ fun who _ =>
    payoffIntegrable_of_bounded _ _ (bounded · who)).mpr fun who replacement => ?_
  rw [add_zero]
  exact ((program_value loss _ who).trans (program_value loss profile who).symm).le

end Vegas.Examples.GuessingGame
