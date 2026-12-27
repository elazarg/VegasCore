module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Foundation.RationalSampling
public import Vegas.Game.Client.Compiler
public import Mathlib.Analysis.Real.Cardinality

@[expose] public section

/-! # Executing rational strategies of a bounded response menu -/

namespace Vegas

open Interaction GameTheory.Math.Probability

/-- At a single binary decision a countable code language with a fixed random source
already misses a fully supported behavioral law. This applies to any interpretation
of the code, independently of its sampling algorithm. -/
theorem exists_binary_policy_outside_code_range {Code : Type*} [Countable Code]
    (interpret : Code → PMF Bool) :
    ∃ law : PMF Bool, (∀ b, b ∈ law.support) ∧ law ∉ Set.range interpret := by
  let mass := fun c => (interpret c true).toReal
  have missing : ¬ Set.Ioo (0 : ℝ) 1 ⊆ Set.range mass := by
    intro covers
    exact (by norm_num : ¬ (1 : ℝ) ≤ 0)
      (Cardinal.Real.Ioo_countable_iff.mp ((Set.countable_range mass).mono covers))
  obtain ⟨p, ⟨pos, small⟩, outside⟩ := Set.not_subset.mp missing
  let law := mix p pos.le small.le (PMF.pure true) (PMF.pure false)
  have prob : (law true).toReal = p := by simp [law, pos.le]
  refine ⟨law, ?_, ?_⟩
  · intro b
    cases b
    · exact mem_support_mix_right _ _ _ small (by simp)
    · exact mem_support_mix_left _ _ _ pos (by simp)
  · rintro ⟨code, eq⟩
    exact outside ⟨code, (congrArg (fun μ : PMF Bool => (μ true).toReal) eq).trans prob⟩

variable {Player : Type} {app : ReactiveApplication Player} (menu : app.ResponseMenu)

/-- Executable strategy data at each callback. Each row contains physical responses
permitted at the actual view and recall. -/
abbrev RationalMenuPolicy (who : Player) :=
  (past : List app.PlayerEntry) → (view : app.PlayerView) →
    RationalDistribution {action : app.Action // action ∈ menu.actions who past view}

namespace RationalMenuPolicy

variable {menu} {who : Player}

/-- A physical callback requires only its retained information and a uniform ticket. -/
@[macro_inline]
def compile (policy : RationalMenuPolicy menu who) (past : List app.PlayerEntry)
    (view : app.PlayerView) : RationalDistribution.Sampler app.Action :=
  let row := (policy past view).compileSampler
  ⟨row.bound, row.positive, fun t => (row.sample t).val⟩

/-- The ledger-only callback erases pending observations from both current and
remembered views before selecting its row. -/
@[macro_inline]
def compileLedger (policy : RationalMenuPolicy menu who) (past : List app.PlayerEntry)
    (view : app.PlayerView) : RationalDistribution.Sampler app.Action :=
  policy.compile (past.map fun e => e.ledgerOnly app) (view.ledgerOnly app)

variable [DecidableEq Player] (initial : PMF app.State) (horizon : Nat) (scheduler : app.Scheduler)

/-- The behavioral strategy represented by the rational rows, including the
unique inactive choice. -/
noncomputable def behavioral (policy : RationalMenuPolicy menu who) :
    (menu.information initial horizon scheduler).BehavioralPolicy who
  | none => PMF.pure ⟨none, rfl⟩
  | some (past, view) => (policy past view).denote.map fun choice =>
      ⟨some choice.val, ⟨choice.val, choice.property, rfl⟩⟩

/-- Equality of physical response laws at every callback, including off-path rows. -/
theorem compile_law (profile : ∀ i, RationalMenuPolicy menu i) (i : Player)
    (past : List app.PlayerEntry) (view : app.PlayerView) :
    ((profile i).compile past view).law =
      menu.decodeProfile initial horizon scheduler
        (fun j => (profile j).behavioral initial horizon scheduler) i past view := by
  let row := profile i past view
  have projected := congrArg (PMF.map Subtype.val) row.compileSampler_correct
  simpa only [compile, RationalDistribution.Sampler.law,
    ReactiveApplication.ResponseMenu.decodeProfile,
    ReactiveApplication.decodePolicy, ReactiveApplication.ResponseMenu.embedPolicy, behavioral,
    PMF.map_comp, Function.comp_def, ReactiveApplication.ResponseMenu.rawChoice, Option.getD_some]
    using projected

/-- The executable ledger-only callbacks realize the semantic ledger profile. -/
theorem compileLedger_law (profile : ∀ i, RationalMenuPolicy menu i) (i : Player)
    (past : List app.PlayerEntry) (view : app.PlayerView) :
    ((profile i).compileLedger past view).law =
      menu.ledgerProfile initial horizon scheduler
        (fun j => (profile j).behavioral initial horizon scheduler) i past view :=
  compile_law initial horizon scheduler profile i _ _

end RationalMenuPolicy

namespace ClientCompilation

open SourceProgram EventGraphRuntime

variable {P : Type} [DecidableEq P] [Fintype P] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := P) (L := L)} {timeouts : EventTimeouts setup.informationGraph}
  {leaks : MessageNetwork.ObservationRule P (WitnessedPacket setup.informationGraph)}
  {bounds : MessageBounds setup.informationGraph} {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}
  {Param : Type} {parameter : State L setup.context → Param}
  {utility : Param × PublicOutcome setup.program → P → ℝ} {exit : P → ℝ}
  {spec : ClientSpec setup timeouts leaks bounds horizon scheduler parameter utility exit}
  {intended : setup.intendedModel.BehavioralAssessment}

/-- Executable rows representing a certified assessment give its ordinary and ledger-only
physical policies pointwise. The assessment and the representation proof stay outside the
executable callbacks. -/
theorem clients_eq_of_rational_rows (compiled : ClientCompilation spec intended)
    (rows : ∀ i, RationalMenuPolicy (bounds.rawMenu timeouts leaks) i)
    (represented : (fun i => (rows i).behavioral (initialDistribution setup) horizon scheduler) =
      compiled.assessment.strategy) (who : P) :
    (fun past view => ((rows who).compile past view).law) = compiled.clients who ∧
      (fun past view => ((rows who).compileLedger past view).law) = compiled.ledgerClients who := by
  unfold clients ledgerClients
  rw [← represented]
  exact ⟨funext fun past => funext fun view =>
    RationalMenuPolicy.compile_law _ _ _ rows who past view,
    funext fun past => funext fun view =>
      RationalMenuPolicy.compileLedger_law _ _ _ rows who past view⟩

end ClientCompilation

end Vegas
