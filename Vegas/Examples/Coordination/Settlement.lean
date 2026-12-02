module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Coordination.Opening
public import Vegas.Examples.Coordination.Service

@[expose] public section

/-! # The actual venue payoff on every terminal native history -/

noncomputable section

namespace Vegas.Examples.CoordinationService

open SourceProgram EventGraphRuntime Interaction OddsEvens OddsEvensService

local notation "rt" => OddsEvensService.timeouts
local notation "base" => exclusionBase setup rt (fun _ => ()) utility (fun _ => 0) leaks

/-- Every completed raw venue history pays the entries of the matrix on its two
actual publications, including survivor and default payments. -/
theorem publication_settlement
    (cash : PublicationResult Bool → PublicationResult Bool → Player → ℝ)
    (noPay : ∀ a b i, (if i then b else a) = .failure → cash a b i = 0)
    (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c)) :
    ∃ alice bob : PublicationResult Bool,
      c.execution.application.config.outputs (publicationEvent false) = some alice ∧
      c.execution.application.config.outputs (publicationEvent true) = some bob ∧
      ∀ who, exclusionBase setup rt (fun _ => ()) (publicationUtility cash)
        (fun _ => 0) leaks (some c) who = cash alice bob who := by
  obtain ⟨s, read⟩ := serviceSourceReadout_exists_of_terminal setup setup.informationDependencies
    (rt).duration leaks c (contract.completes c trace terminal)
  have decoding := read
  rw [serviceSourceReadout_eq_decode, decodeConfig?] at decoding
  obtain ⟨cells, decoded, eq⟩ := Option.map_eq_some_iff.mp decoding
  cases eq
  have agrees : (terminalRefs program).Agrees cells c.execution.application.config.store :=
    decodeState?_agrees _ _ cells decoded
  have a := agrees (HasVar.there HasVar.here)
  have b := agrees HasVar.here
  change c.execution.application.config.outputs (publicationEvent false) =
    some (cells.get (.there .here)) at a
  change c.execution.application.config.outputs (publicationEvent true) =
    some (cells.get .here) at b
  refine ⟨_, _, a, b, ?_⟩
  intro who
  have payment := exclusionBase_eq_readout_of_readout setup rt (fun _ => ())
    (publicationUtility cash)
    (fun _ => 0) leaks (some c) _ read who
  change sourceReadout setup rt leaks (some c) = some _ at read
  rw [read, exclusionReadoutUtility, Option.elim_some] at payment
  by_cases live : who ∉ c.execution.application.config.defaulted
  · rw [exclusionTerminalUtility_of_not_defaulted setup (fun _ => ()) (publicationUtility cash)
      (fun _ => 0) live] at payment
    exact payment
  · rw [exclusionBase_of_defaulted setup rt (fun _ => ()) (publicationUtility cash)
      (fun _ => 0) leaks c who
      (Classical.not_not.mp live)]
    cases who with
    | false =>
      generalize bitEq : cells.get (HasVar.there HasVar.here) = value at a ⊢
      cases value with
      | success bit => exact (live (active_of_publication c trace false bit a)).elim
      | failure => exact (noPay _ _ false rfl).symm
    | true =>
      generalize bitEq : cells.get HasVar.here =
        value at b ⊢
      cases value with
      | success bit => exact (live (active_of_publication c trace true bit b)).elim
      | failure => exact (noPay _ _ true rfl).symm

theorem publicationCash_default (a b : PublicationResult Bool) (i : Player)
    (failed : (if i then b else a) = .failure) : publicationCash a b i = 0 := by
  cases i with
  | false => change a = .failure at failed; subst a; cases b <;> rfl
  | true => change b = .failure at failed; subst b; cases a <;> rfl

theorem native_settlement (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c)) :
    ∃ alice bob : PublicationResult Bool,
      c.execution.application.config.outputs (publicationEvent false) = some alice ∧
      c.execution.application.config.outputs (publicationEvent true) = some bob ∧
      ∀ who, base (some c) who = publicationCash alice bob who :=
  publication_settlement publicationCash publicationCash_default c trace terminal

/-- An active player at settlement has a successful own publication. -/
theorem publication_ne_failure_of_active (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (who : Player) (active : who ∉ c.execution.application.config.defaulted)
    (a b : PublicationResult Bool)
    (alice : c.execution.application.config.outputs (publicationEvent false) = some a)
    (bob : c.execution.application.config.outputs (publicationEvent true) = some b) :
    (if who then b else a) ≠ .failure := by
  have initEq : initial = (setup.initialDistribution.map setup.eventInputs).map
      (State.initial (graph := compiled)) :=
    serviceInitialDistribution_eq_inputs (deps := setup.informationDependencies) setup
  rw [initEq] at trace
  have exclude := (ExclusionEvidence.history_defaulted_iff rt leaks _ horizon scheduler
    trace who).mpr
  have noFailure : ¬ c.execution.application.PublicFailure (publicationEvent who) :=
    fun failed => active (exclude ⟨_, by cases who <;> rfl, failed⟩)
  intro failed
  apply noFailure
  apply Or.inr
  cases who with
  | false =>
    change a = .failure at failed
    subst a
    rw [State.publicationFailed, nodeView_eq_resolve (publicationLayout false)
        (publicationCode false), alice]
    rfl
  | true =>
    change b = .failure at failed
    subst b
    rw [State.publicationFailed, nodeView_eq_resolve (publicationLayout true)
        (publicationCode true), bob]
    rfl

/-- Surviving the last venue decision guarantees a strictly positive gross
payment against every continuation of the other player. -/
theorem positive_payment_of_active (c : app.Control)
    (trace : (app.protocol initial horizon scheduler).Trace (some c))
    (terminal : (app.protocol initial horizon scheduler).terminal (some c)) (who : Player)
    (active : who ∉ c.execution.application.config.defaulted) : 1 ≤ base (some c) who := by
  obtain ⟨a, b, alice, bob, pay⟩ := native_settlement c trace terminal
  have succeeds := publication_ne_failure_of_active c trace who active a b alice bob
  rw [pay]
  cases who <;> rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;>
    first | exact (succeeds rfl).elim | norm_num [publicationCash, CoordinationDisclosure.cash]

/-- At every terminal history survival gives Alice a positive floor, and
default gives her zero. These are precisely the comparisons needed at her last opening. -/
structure SenderOpeningPayoff (gross : app.ProtocolState → Player → ℝ) where
  floor : ℝ
  positive : 0 < floor
  active : ∀ c : app.Control, (app.protocol initial horizon scheduler).Trace (some c) →
    (app.protocol initial horizon scheduler).terminal (some c) →
    even ∉ c.execution.application.config.defaulted → floor ≤ gross (some c) even
  defaulted : ∀ c : app.Control, even ∈ c.execution.application.config.defaulted →
    gross (some c) even = 0

def venueOpeningPayoff : SenderOpeningPayoff (base) where
  floor := 1
  positive := one_pos
  active c legal done := positive_payment_of_active c legal done even
  defaulted c := exclusionBase_of_defaulted setup rt (fun _ => ()) utility (fun _ => 0) leaks c even

end Vegas.Examples.CoordinationService
