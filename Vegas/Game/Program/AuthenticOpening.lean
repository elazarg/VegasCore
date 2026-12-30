module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.AuthenticOpening
public import Vegas.Game.Program.AbstractProfile
public import Vegas.Game.Program.AbstractPreservation

@[expose] public section

/-! # The abstract law through authentic openings

An abstract profile, read as a law of source choices at every source view
(`Vegas.SourceProgram.Setup.abstractSourceProfile`), extends itself, decodes to
source policies that attempt every reveal, and its authentic opening
(`Vegas.SourceProgram.Setup.abstractOpeningProfile`) opens authentic bindings by
construction. Every point of the abstract game carries the program's registry
and publication status (`Vegas.SourceProgram.Setup.staticState_trace`), so at
every abstract decision site the authentic opening plays the abstract law, and
its source run has the abstract law of terminal configurations
(`Vegas.SourceProgram.Setup.abstractOpeningProfile_run`).
-/

noncomputable section

namespace Vegas.SourceProgram.Setup

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  (setup : Setup (Player := Player) (L := L))

/-- The normalized source policy of a strategy plays the strategy, as long as its player can open
what it committed. -/
theorem protocolAction_normalizeAttemptProfile (admission : AdmissionRules setup.program)
    (source : Profile (setup.disqualificationModel admission).behavioralSignature) {who : Player}
    {point : SourceProgram.ProtocolState setup.program}
    (static : SourceProgram.ProtocolState.StaticAt setup.program []
      (Revelations.initial setup.context) point)
    (regular : SourceProgram.ProtocolState.RegularFor who setup.program point) :
    (normalizeAttemptProfile setup.program (setup.decodeBehavioralProfile admission source)
        who).protocolAction setup.program
          (SourceProgram.ProtocolState.observe who setup.program point) =
      (source who (setup.protocolObserve who (some point))).map Subtype.val :=
  (BehavioralPolicy.protocolAction_normalizeAttempts setup.program _ point static
    regular).trans (BehavioralPolicy.protocolAction_fromProtocol setup.program admission
      (fun view => source who (some view)) _)

/-- **The authentic opening of an abstract profile.** The abstract profile's source policies,
opening exactly their effective attempts. -/
def abstractOpeningProfile (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who) :
    BehavioralProfile setup.program := fun who =>
  (setup.decodeBehavioralProfile (AdmissionRules.values setup.program)
    (setup.abstractSourceProfile (AdmissionRules.values setup.program) abstract)
      who).authenticOpening setup.program

theorem abstractOpeningProfile_admitted
    (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who) (who : Player) :
    (setup.abstractOpeningProfile abstract who).Admitted setup.program
      (AdmissionRules.values setup.program) :=
  BehavioralPolicy.admitted_authenticOpening _ _ _
    ((setup.behavioralPolicyEquiv (AdmissionRules.values setup.program) who).symm
      (setup.abstractSourceProfile (AdmissionRules.values setup.program) abstract who)).2

/-- Every state of the abstract game carries the program's registry and
publication status. -/
theorem staticState_trace :
    ∀ {state} (_ : setup.abstractProtocol.Trace state),
      state.elim True
        (ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context))
  | _, .start => trivial
  | _, .extend (source := before) prior joint _ realized => by
      have earlier := staticState_trace prior
      cases before with
      | none =>
          change _ ∈ (setup.initialDistribution.map fun initial =>
            some (ProtocolState.entry setup.program (Config.initial initial))).support
              at realized
          rw [PMF.support_map] at realized
          obtain ⟨initial, _, rfl⟩ := realized
          exact ProtocolState.staticAt_entry setup.program _ rfl rfl
      | some before =>
          change _ ∈ ((ProtocolState.step setup.program before joint).map some).support
            at realized
          rw [PMF.support_map] at realized
          obtain ⟨after, reached, rfl⟩ := realized
          exact ProtocolState.staticAt_step setup.program _ _ before joint after earlier reached

/-- **The authentic opening plays the abstract law at abstract sites.** -/
theorem abstractOpeningProfile_extends (wellFormed : setup.WellFormed)
    (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who) :
    (setup.abstractRestriction (AdmissionRules.values setup.program)).ExtendsProfile
      abstract (fun who => setup.toProtocolBehavioralPolicy
        (AdmissionRules.values setup.program) who (setup.abstractOpeningProfile abstract who)
        (setup.abstractOpeningProfile_admitted abstract who)) := by
  intro who site
  rcases site with ⟨info, occurs⟩
  change setup.toProtocolBehavioralPolicy (AdmissionRules.values setup.program) who
      (setup.abstractOpeningProfile abstract who)
      (setup.abstractOpeningProfile_admitted abstract who) info =
    setup.abstractSourceProfile (AdmissionRules.values setup.program) abstract who info
  obtain ⟨⟨history, infoEq⟩, -, action, offered⟩ := occurs
  have observed : setup.abstractModel.infoOf who history.trace =
      setup.protocolObserve who history.state := setup.offered_info who history.trace
  have regularState := setup.regularState_trace wellFormed history.trace
  have staticState := setup.staticState_trace history.trace
  rw [observed] at infoEq
  subst infoEq
  revert offered regularState staticState
  cases history.state with
  | none =>
      intro _ _ offered
      exact (nomatch (show some action = none from offered))
  | some state =>
      intro regularState staticState _
      change ProtocolState.Regular setup.program state at regularState
      change ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context) state
        at staticState
      change setup.toProtocolBehavioralPolicy (AdmissionRules.values setup.program) who
          (setup.abstractOpeningProfile abstract who)
          (setup.abstractOpeningProfile_admitted abstract who)
          (some (ProtocolState.observe who setup.program state)) =
        setup.abstractSourceProfile (AdmissionRules.values setup.program) abstract who
          (some (ProtocolState.observe who setup.program state))
      apply pmf_map_injective Subtype.val_injective
      rw [setup.toProtocolBehavioralPolicy_map_val]
      change (setup.abstractOpeningProfile abstract who).protocolAction setup.program
          (ProtocolState.observe who setup.program state) = _
      unfold abstractOpeningProfile
      have attempting : Attempting setup.program (setup.decodeBehavioralProfile
          (AdmissionRules.values setup.program) (setup.abstractSourceProfile
            (AdmissionRules.values setup.program) abstract)
          who) :=
        setup.abstractSourceProfile_attempting (AdmissionRules.values setup.program)
          abstract who
      rw [BehavioralPolicy.protocolAction_authenticOpening setup.program _ attempting
        state staticState regularState]
      exact BehavioralPolicy.protocolAction_fromProtocol setup.program _ _ _

/-- **The abstract law through authentic openings.** For a well-formed setup,
the source run of the abstract authentic opening reads out exactly the abstract
law of terminal configurations. -/
theorem abstractOpeningProfile_run [Finite Player] (wellFormed : setup.WellFormed)
    (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who) :
    (setup.abstractModel.runBehavioral abstract (instructionCount setup.program + 1)).map
        (fun final => setup.terminalConfig? final.state) =
      (setup.run (setup.abstractOpeningProfile abstract)).map some := by
  have law := (setup.abstractRestriction (AdmissionRules.values
    setup.program)).initialized_law abstract _ (setup.abstractOpeningProfile_extends wellFormed
      abstract) (instructionCount setup.program + 1)
  have source := setup.protocol_runBehavioral_eq (AdmissionRules.values setup.program)
    (setup.abstractOpeningProfile abstract) (setup.abstractOpeningProfile_admitted abstract)
  rw [InformationModel.runSingleMoverBehavioralFrom_eq_runBehavioralFrom] at source
  rw [← source]
  change _ = ((setup.disqualificationModel (AdmissionRules.values setup.program)).runBehavioral
    _ (instructionCount setup.program + 1)).map _
  rw [← law, PMF.map_comp]
  rfl

/-- **Abstract play from a history is the authentic opening's continuation.**
For a well-formed setup, from every history of the abstract game, play of an
abstract profile for enough steps reads out the continuation of its abstract
authentic opening from the history's state. -/
theorem abstractOpeningProfile_runFrom [Finite Player] (wellFormed : setup.WellFormed)
    (abstract : ∀ who, setup.abstractModel.BehavioralPolicy who) (fuel : Nat)
    (history : setup.abstractProtocol.History)
    (enough : setup.protocolRemaining history.state ≤ fuel) :
    (setup.abstractModel.runBehavioralFrom abstract fuel history).map
        (fun final => setup.terminalConfig? final.state) =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract) history.state).map
        some := by
  let restriction := setup.abstractRestriction (AdmissionRules.values setup.program)
  have law := restriction.runFrom_law abstract _ (setup.abstractOpeningProfile_extends wellFormed
    abstract) fuel history
  have source := setup.protocol_runBehavioralFrom_eq (AdmissionRules.values setup.program)
    (setup.abstractOpeningProfile abstract) (setup.abstractOpeningProfile_admitted abstract) fuel
    (restriction.history history) enough
  rw [InformationModel.runSingleMoverBehavioralFrom_eq_runBehavioralFrom] at source
  rw [← law, PMF.map_comp] at source
  exact source

/-- Every extension has the same full source continuation from any genuine
abstract history, including histories with zero probability under the profile. -/
theorem continuationDistribution_eq_of_abstract_extension [Finite Player]
    (wellFormed : setup.WellFormed)
    (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (history : setup.abstractProtocol.History) :
    setup.continuationDistribution (setup.decodeBehavioralProfile admission target) history.state =
      setup.continuationDistribution (setup.abstractOpeningProfile abstract) history.state := by
  let restriction := setup.abstractRestriction admission
  let fuel := setup.protocolRemaining history.state
  have histories := restriction.runFrom_law abstract target agrees fuel history
  have reads := congrArg (PMF.map fun final => setup.terminalConfig? final.state) histories
  have targetLaw := setup.runBehavioralFrom_terminalConfig admission target fuel
    (restriction.history history) (by rfl)
  have abstractLaw := setup.abstractOpeningProfile_runFrom wellFormed abstract fuel history le_rfl
  have equal : (setup.continuationDistribution (setup.decodeBehavioralProfile admission target)
      history.state).map some =
      (setup.continuationDistribution (setup.abstractOpeningProfile abstract) history.state).map
        some := by
    rw [PMF.map_comp] at reads
    exact targetLaw.symm.trans (reads.symm.trans abstractLaw)
  exact pmf_map_injective (Option.some_injective _) equal

/-- The source continuation of an arbitrary extension is clear at every
abstract history; no reach probability or equilibrium hypothesis is needed. -/
theorem continuation_clean_of_abstract_extension [Finite Player]
    (wellFormed : setup.WellFormed)
    (admission : AdmissionRules setup.program)
    (abstract : Profile setup.abstractModel.behavioralSignature)
    (target : Profile (setup.disqualificationModel admission).behavioralSignature)
    (agrees : (setup.abstractRestriction admission).ExtendsProfile abstract target)
    (history : setup.abstractProtocol.History)
    (terminal : Config Player L setup.program.terminalCtx)
    (supported : terminal ∈ (setup.continuationDistribution
      (setup.decodeBehavioralProfile admission target) history.state).support) :
    terminal.disqualified = ∅ ∧
      ∀ who, failedReveals setup.program who (publicOutcome setup.program terminal) = 0 := by
  rw [setup.continuationDistribution_eq_of_abstract_extension wellFormed admission abstract target
    agrees history] at supported
  let fuel := setup.protocolRemaining history.state
  have abstractLaw := setup.abstractOpeningProfile_runFrom wellFormed abstract fuel history le_rfl
  have chosen : some terminal ∈ ((setup.continuationDistribution
      (setup.abstractOpeningProfile abstract) history.state).map some).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨terminal, supported, rfl⟩
  rw [← abstractLaw] at chosen
  obtain ⟨final, _finalSupport, read⟩ := (PMF.mem_support_map_iff _ _ _).mp chosen
  exact ⟨Finset.eq_empty_iff_forall_notMem.mpr fun who =>
    setup.not_disqualified_of_regularState (setup.regularState_trace wellFormed final.trace)
      who read, setup.abstract_no_failed_reveals wellFormed final read⟩

end Vegas.SourceProgram.Setup
