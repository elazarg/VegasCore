module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphAssembly
public import Vegas.Compile.EventGraphDeviation
public import Vegas.Compile.EventGraphHistory
public import Vegas.Compile.EventGraphObservation
public import Vegas.Game.Graph.Compilation
public import Vegas.Ledger.Contract.Basic
public import Vegas.Ledger.Outcome.DrainContinuation
public import VegasTests.SourceSemantics

@[expose] public section

/-! # Source-ranked compiler regressions

Information dependencies retain source order, public disqualification timing and actual
choices. Arbitrary schedulers and deviations use exact full-configuration laws.
Heterogeneous values, correlated initial inputs and public chance stay supported.
-/

namespace VegasTests.EventCompilation

open Vegas GameTheory.Math.Probability

noncomputable section

def unrestricted {Γ : SourceCtx Bool simpleExpr} (owner : Bool) (name : VarId) :
    SourceGuard simpleExpr Γ owner name .bool :=
  .single {
    schema := []
    schemaNames := by simp
    subjectFresh := by simp
    code := .constBool true
    reads := fun source => nomatch source }

def pairSource : SourceProgram Bool simpleExpr [] ∅ :=
  .commit 0 false (by decide) (unrestricted false 0) <|
  .commit 1 true (by decide) (unrestricted true 1) <|
  .reveal 2 false 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 true 1 (by decide) (.there .here) (by decide) <|
  .ret []

def pairGraph := toInformationGraph pairSource
def pairConfig : pairGraph.Config := .initial (fun input => nomatch input)
abbrev first : pairGraph.EventId := ⟨0, by decide⟩
abbrev second : pairGraph.EventId := ⟨1, by decide⟩
theorem first_ready : pairConfig.cut.Ready first := by decide

example : pairGraph.InformationDiscipline pairGraph.prefixSchema :=
  (toInformationGraph_barrierOrdered pairSource).informationDiscipline

/-- Full source ranking makes only the first binding initially ready. -/
example : pairConfig.cut.enabled = {first} := by decide
example : ¬ pairConfig.cut.Ready second := by decide

def completedFirst : pairGraph.Config :=
  pairConfig.complete first first_ready (some (.success false)) (.success false)

private theorem step_first :
    pairConfig.step first first_ready (some (.success false)) = PMF.pure completedFirst := by
  rw [pairConfig.step_eq_map_of_eval first first_ready (some (.success false))
    (PMF.pure (PublicationResult.success false)) (by rfl)]
  exact PMF.pure_map _ _

example : completedFirst.history.map Vegas.EventCompletion.event = [first] := rfl
example : completedFirst.cut.Ready second := by decide
example : completedFirst.disqualifications = ⟨[none]⟩ := rfl

example : completedFirst ∈
    (pairConfig.step first first_ready (some (.success false))).support := by
  rw [step_first]
  exact (PMF.mem_support_pure_iff _ _).mpr rfl

def firstRefs : ContextRefs pairGraph.layout
    [(0, CellTy.commitment false simpleExpr.bool)] :=
  ContextRefs.cons (outputRef pairSource first)
    (ContextRefs.initial [] (outputLayout pairSource))

def firstState (choice : Bool) :
    State simpleExpr [(0, CellTy.commitment false simpleExpr.bool)] :=
  Env.cons (PublicationResult.success choice) (Env.empty (CellVal simpleExpr))

/-- Hidden cells require neither a fabricated value nor an in-domain disqualification. -/
example (choice : Bool) :
    decodeObservation? true firstRefs (pairGraph.playerStore true pairConfig.store) =
      some (sourceObserve true (firstState choice)) := by
  apply congrArg some
  apply congrArg SourceObservation.mk
  funext name cell source
  cases source with
  | here => rfl
  | there source => nomatch source

example : decodeObservation? (Γ := [(0, CellTy.commitment false simpleExpr.bool)])
    false firstRefs (pairGraph.playerStore false pairConfig.store) = none := rfl

def pairProfile : SourceProgram.BehavioralProfile pairSource :=
  fun _ =>
    (fun _ _ _ => PMF.pure (some (.success false)),
     (fun _ _ _ => PMF.pure (some (.success true)),
      (fun _ _ _ => PMF.pure true,
       (fun _ _ _ => PMF.pure true, PUnit.unit))))

/-- Every graph profile, including arbitrary deviations, has one scheduler law. -/
example (scheduler : pairGraph.PublicScheduler) (profile : pairGraph.BehavioralProfile) :
    pairGraph.runPolicies scheduler profile pairConfig.inputs =
      pairGraph.runPolicies pairGraph.canonicalScheduler profile pairConfig.inputs :=
  toInformationGraph_runPolicies_eq pairSource profile scheduler pairGraph.canonicalScheduler _

def pairSetup : SourceProgram.Setup (Player := Bool) (L := simpleExpr) where
  context := []
  namesNodup := by decide
  initialDistribution := PMF.pure (Env.empty (CellVal simpleExpr))
  obligations := ∅
  program := pairSource
  accounts := rfl
  exitTransfers := fun _ => 0

/-- One replacement source policy works before private setup is sampled.
The exact configuration law requires neither a mixture nor finite payloads. -/
example (scheduler : pairSetup.informationGraph.PublicScheduler)
    (replacement : pairSetup.informationGraph.BehavioralPolicy false) :
    (pairSetup.initialDistribution.bind fun initial =>
      (pairSetup.informationGraph.terminalOutcomes scheduler
        (GameTheory.Profile.update (sig := pairSetup.informationGraph.gameSignature)
          (compileEventProfile pairSource pairProfile) false replacement)
        (pairSetup.eventInputs initial)).map (terminalConfig pairSource)) =
      pairSetup.run (GameTheory.Profile.update
        (sig := SourceProgram.gameSignature pairSource) pairProfile false
        (backtranslateEventPolicy pairSource false replacement)) :=
  scheduled_setup_deviation_distribution pairSetup scheduler pairProfile false replacement

/-- The typed catalog retains the original optional payload separately from
the failure-aware publication result. -/
example : outputLayout SourceSemantics.mixedProgram ⟨0, by decide⟩ =
    .binding SourceSemantics.Player.alice (.option .bool) := rfl

example : outputLayout SourceSemantics.mixedProgram ⟨1, by decide⟩ =
    .publication (.option .bool) := rfl

example : outputLayout SourceSemantics.mixedProgram ⟨2, by decide⟩ = .publication .bool := rfl

example : outputLayout SourceSemantics.mixedProgram ⟨3, by decide⟩ = .publicData .bool := rfl

/-- The complete mixed source compiles with its initial private input and
deferred guard; no sample-free or homogeneous-payload restriction is needed. -/
example : SourceSemantics.mixedSetup.informationGraph.InformationDiscipline
    SourceSemantics.mixedSetup.informationGraph.prefixSchema :=
  (toInformationGraph_barrierOrdered SourceSemantics.mixedSetup.program).informationDiscipline


example : SourceSemantics.mixedSetup.informationGraph.order.eventCount = 4 := rfl

/-- Private initial values are graph inputs rather than another player move. -/
example : inputLayout SourceSemantics.mixedSetup.context ⟨0, by decide⟩ =
    .binding SourceSemantics.Player.alice .bool := rfl

example : encodeInputs SourceSemantics.mixedState ⟨0, by decide⟩ =
    PublicationResult.success true := rfl

/-- The complete mixed program has its source law under every adaptive public
scheduler, not just under the canonical schedule. -/
example (scheduler : SourceSemantics.mixedSetup.informationGraph.PublicScheduler)
    (profile : SourceProgram.BehavioralProfile SourceSemantics.mixedSetup.program) :
    (SourceSemantics.mixedSetup.informationGraph.terminalOutcomes scheduler
      (compileEventProfile SourceSemantics.mixedSetup.program profile)
      (encodeInputs SourceSemantics.mixedState)).map
        (terminalState SourceSemantics.mixedSetup.program) =
      (SourceProgram.run SourceSemantics.mixedSetup.program profile
        SourceSemantics.mixedState).map SourceProgram.Config.state :=
  scheduled_terminalState_distribution SourceSemantics.mixedSetup.program scheduler profile
    SourceSemantics.mixedState

def rejectingGraph := toInformationGraph SourceSemantics.falseGuardProgram

abbrev rejectingBind : rejectingGraph.EventId := ⟨0, by decide⟩
abbrev rejectingReveal : rejectingGraph.EventId := ⟨1, by decide⟩

def rejectingInitial : rejectingGraph.Config :=
  .initial (fun input => nomatch input)

def rejectingBound : rejectingGraph.Config :=
  rejectingInitial.complete rejectingBind (by decide)
    (some (PublicationResult.success true)) (PublicationResult.success true)

/-- An unsatisfiable guard compiles, and its reveal computes failure. It is not
silently replaced by an unrestricted commitment or a valid in-domain value. -/
example : (rejectingGraph.nodes rejectingReveal).eval? true rejectingBound.store =
    some (PMF.pure (PublicationResult.failure : PublicationResult Bool)) := rfl

def rejected : rejectingGraph.Config :=
  rejectingBound.complete rejectingReveal (by decide) true PublicationResult.failure

/-- Public rejection does not erase the player's original disclosure choice
from its own recall. -/
example : decodeHistory SourceSemantics.falseGuardProgram
      rejected.history SourceSemantics.Player.alice =
    [SourceProgram.OwnAction.commit (L := simpleExpr) SourceSemantics.Player.alice 20 .bool
      (some (PublicationResult.success true)),
     SourceProgram.OwnAction.reveal SourceSemantics.Player.alice 20 true] := by
  rfl

def omissionChain : SourceProgram Bool simpleExpr [] ∅ :=
  .commit 0 false (by decide) (unrestricted false 0) <|
  .reveal 1 false 0 (by decide) .here (by decide) <|
  .commit 2 false (by decide) (unrestricted false 2) <|
  .reveal 3 false 2 (by decide) .here (by decide) <| .ret []

abbrev omissionGraph := (toInformationGraph omissionChain).sequentialize

def omissionInitial : EventGraphRuntime.State omissionGraph :=
  .initial (encodeInputs (Env.empty (CellVal simpleExpr)))

def omitted : EventGraphRuntime.State omissionGraph :=
  omissionInitial.completeFailure ⟨0, by decide⟩ (by decide)

theorem firstAutomatic : omitted.AutomaticReady ⟨1, by decide⟩ := by
  constructor
  · decide
  · change false ∈ omitted.config.disqualified
    decide

def afterFirstAutomatic := omitted.completeAutomatic ⟨1, by decide⟩ firstAutomatic

theorem secondAutomatic : afterFirstAutomatic.AutomaticReady ⟨2, by decide⟩ := by
  constructor
  · decide
  · change false ∈ afterFirstAutomatic.config.disqualified
    decide

def afterSecondAutomatic :=
  afterFirstAutomatic.completeAutomatic ⟨2, by decide⟩ secondAutomatic

theorem thirdAutomatic : afterSecondAutomatic.AutomaticReady ⟨3, by decide⟩ := by
  constructor
  · decide
  · change false ∈ afterSecondAutomatic.config.disqualified
    decide

def afterThirdAutomatic :=
  afterSecondAutomatic.completeAutomatic ⟨3, by decide⟩ thirdAutomatic

/-- Three automatic instructions retain their own public completion positions. -/
example : afterThirdAutomatic.config.disqualifications.events = [none, none, none, some false] :=
  rfl

/-- Mechanical work records no further strategic decision. -/
example : afterThirdAutomatic.config.history.map (fun completion => completion.decision.isSome) =
    [true, false, false, false] := rfl

/-- Every continuation profile has the same complete endpoint after these
automatic instructions, including profiles that request different actions. -/
example (profile : omissionGraph.BehavioralProfile) :
    omissionGraph.runPlan (omissionGraph.policyPlan profile omissionGraph.canonicalScheduler)
      omitted.config.remaining omitted.config = PMF.pure afterThirdAutomatic.config := by
  calc
    _ = omissionGraph.runPlan (omissionGraph.policyPlan profile omissionGraph.canonicalScheduler)
          afterFirstAutomatic.config.remaining afterFirstAutomatic.config :=
      EventGraphRuntime.State.completeAutomatic_runPlan_canonical _ profile omitted
        ⟨1, by decide⟩ firstAutomatic
    _ = omissionGraph.runPlan (omissionGraph.policyPlan profile omissionGraph.canonicalScheduler)
          afterSecondAutomatic.config.remaining afterSecondAutomatic.config :=
      EventGraphRuntime.State.completeAutomatic_runPlan_canonical _ profile afterFirstAutomatic
        ⟨2, by decide⟩ secondAutomatic
    _ = omissionGraph.runPlan (omissionGraph.policyPlan profile omissionGraph.canonicalScheduler)
          afterThirdAutomatic.config.remaining afterThirdAutomatic.config :=
      EventGraphRuntime.State.completeAutomatic_runPlan_canonical _ profile afterSecondAutomatic
        ⟨3, by decide⟩ thirdAutomatic
    _ = _ := by
      have finished : afterThirdAutomatic.config.remaining = 0 := by decide
      rw [finished]
      rfl

end

end VegasTests.EventCompilation
