module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.CertifiedBinding
public import Vegas.Examples.OddsEvens.UnauditedNash
public import Vegas.Game.CompilerDeviationFunding

@[expose] public section

/-! # Base payoff bounds on the periodic venue ledger

The source readout and zero exit payoff bound each player's base payoff
between zero and twenty at every native state.
-/

noncomputable section
namespace Vegas.Examples.CoordinationService
open SourceProgram EventGraphRuntime Interaction GameTheory GameTheory.Enforcement
  GameTheory.Protocol GameTheory.Math.Probability OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "wire" => OddsEvensService.scheduler
local notation "raw" => OddsEvens.bounds.rawMenu rt leaks
local notation "model" => ReactiveApplication.ResponseMenu.information (raw) initial horizon wire
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks
local notation "audit" => (countAudit rt) leaks OddsEvensRaw.evidenceService.sample

theorem native_payment_mem (s : app.ProtocolState) (who : Bool) : base s who ∈ Set.Icc 0 20 := by
  have read := OddsEvensRaw.physicalService.zeroExit_eq_readout (fun _ => ()) utility s who
  change base s who = (sourceReadout setup rt leaks s).elim 0
    (fun t => exclusionTerminalUtility setup (fun _ => ()) utility (fun _ => 0) t who) at read
  rw [read]
  cases sourceReadout setup rt leaks s with
  | none => norm_num
  | some t =>
    by_cases stopped : who ∈ t.defaulted
    · rw [Option.elim_some, exclusionTerminalUtility_of_defaulted setup (fun _ => ())
        utility (fun _ => 0) stopped]
      exact ⟨le_rfl, by norm_num⟩
    · rw [Option.elim_some, exclusionTerminalUtility_of_not_defaulted setup (fun _ => ())
        utility (fun _ => 0) stopped]
      exact bounds_utility _ who

end Vegas.Examples.CoordinationService
