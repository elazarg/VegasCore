module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.CertificateExposure
public import Interaction.ReactiveRecovery

@[expose] public section

/-! # Coupling a ledger disclosure to the forced behavioral decision -/

noncomputable section
namespace Vegas.Examples.CoordinationLedger
open Ledger Interaction OddsEvens OddsEvensLedger GameTheory

local notation "rt" => OddsEvensLedger.timeouts
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" =>
  ReactiveApplication.ResponseMenu.information (raw) initial horizon builder
local notation "decode" =>
  ReactiveApplication.ResponseMenu.decodeProfile (raw) initial horizon builder

def forceCertificate (a : (model).BehavioralAssessment) (bit : Bool) :
    (who : Player) → (model).BehavioralPolicy who := by
  classical
  exact Profile.update (sig := (model).behavioralSignature) a.strategy even
    ((a.strategy even).commit (some ([], firstSenderView)) (certifiedFirstChoice bit))

private theorem forced_first (a : (model).BehavioralAssessment) (bit : Bool) :
    (decode) (forceCertificate a bit) even [] firstSenderView =
      PMF.pure ⟨some (certifiedBinding bit)⟩ := by
  classical
  simp only [ReactiveApplication.ResponseMenu.decodeProfile, ReactiveApplication.decodePolicy,
    ReactiveApplication.ResponseMenu.embedPolicy, forceCertificate, Profile.update_same,
    Protocol.InformationModel.BehavioralPolicy.commit_self, PMF.pure_map]
  rfl

private theorem forced_later (a : (model).BehavioralAssessment) (bit : Bool)
    (who : Player) (past : List app.PlayerEntry) (view : app.PlayerView)
    (later : who = even → past ≠ []) :
    (decode) (forceCertificate a bit) who past view = (decode) a.strategy who past view := by
  classical
  by_cases same : who = even
  · subst who
    have other : some (past, view) ≠ some ([], firstSenderView) := by
      intro eq
      exact later rfl (congrArg Prod.fst (Option.some.inj eq))
    simp only [ReactiveApplication.ResponseMenu.decodeProfile, ReactiveApplication.decodePolicy,
      ReactiveApplication.ResponseMenu.embedPolicy, forceCertificate, Profile.update_same,
      Protocol.InformationModel.BehavioralPolicy.commit_of_ne (a.strategy even) _ _ other]
  · simp only [ReactiveApplication.ResponseMenu.decodeProfile, forceCertificate,
      Profile.update, Function.update_of_ne same]

private theorem recall_nonempty (players : Player → app.Policy) :
    app.PolicyInvariant players (fun e => e.logs even ≠ []) where
  respond e who x nonempty _ := by
    obtain ⟨entry, mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact List.ne_nil_of_mem (app.respond_recall_mono e who even x mem)
  environment e next cmd nonempty moved := by
    rwa [app.environmentStep_recall e next cmd moved]

/-- From the first recorded response onward the ledger deviation runs the
assessed continuation for both players. -/
theorem disclosed_later (p : Player → app.Policy) (bit : Bool) (count : Nat) (e : app.Execution)
    (known : e.logs even ≠ []) :
    app.runRounds builder (discloseAtFirst bit p) count e =
      app.runRounds builder p count e := by
  apply (recall_nonempty _).runRounds_congr p _ builder count e known
  intro current ok who
  by_cases same : who = even
  · subst who; simp [discloseAtFirst, ok]
  · simp [discloseAtFirst, same]

/-- The entire ledger prefix law agrees with the raw protocol in which the
assessment is changed at only the first sender information set. -/
theorem disclosed_forced_rounds (a : (model).BehavioralAssessment) (bit : Bool) (extra : Nat) :
    app.roundsFrom initial builder (discloseAtFirst bit ((decode) a.strategy)) (136 + extra) =
      app.roundsFrom initial builder ((decode) (forceCertificate a bit)) (136 + extra) := by
  have split (p : Player → app.Policy) : app.roundsFrom initial builder p (136 + extra) =
      (app.roundsFrom initial builder p 136).bind (app.runRounds builder p extra) := by
    simp only [ReactiveApplication.roundsFrom, ReactiveApplication.runRounds_add, PMF.bind_bind]
  obtain ⟨e, issued, _, _, _, _, _, _, _, _, known⟩ := certified_first_rounds bit
  rw [split, split, issued _ (by simp [discloseAtFirst]), issued _ (forced_first a bit),
    PMF.pure_bind, PMF.pure_bind, disclosed_later _ _ _ _ known]
  symm
  apply (recall_nonempty _).runRounds_congr _ _ builder extra e known
  exact fun _ ok who => forced_later a bit who _ _ (fun same => same ▸ ok)

end Vegas.Examples.CoordinationLedger
