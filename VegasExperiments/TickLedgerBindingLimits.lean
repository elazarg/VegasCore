module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerPublication
public import VegasExperiments.TickLedgerSourceSafety
public import Vegas.Pending.ReactiveSignedCommitments

@[expose] public section

/-! # Required on-chain binding in the typed tick compiler -/

noncomputable section

namespace VegasExperiments.TickLedgerCompiler

open Vegas Vegas.SourceProgram Vegas.EventGraphRuntime Vegas.EventGraph
  GameTheory GameTheory.Protocol GameTheory.Math.Probability

variable {Player Builder Watcher : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]
  {L : IExpr} [IExpr.ResultTypes L] (setup : Setup (Player := Player) (L := L))
  (timeouts : EventTimeouts setup.informationGraph)
  (service : Ledger (Builder := Builder) (Watcher := Watcher) setup.informationGraph)

local notation "App" => EventGraphRuntime.State setup.informationGraph
local notation "compiled" => compiledContract (Watcher := Watcher) setup timeouts
local notation "target" => TickLedger.protocol service (compiled)

omit [DecidableEq Builder] [DecidableEq Watcher] [Fintype Player] [Fintype Watcher] in
private theorem unbound_without_calls (event : setup.informationGraph.EventId) :
    (compiled).NoCallInvariant (fun state => state.accepted (.inr event) = none) where
  initial := by
    intro state drawn
    obtain ⟨initial, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp drawn
    rfl
  encode := by
    intro state author known call unbound
    cases author with
    | inr watcher => exact unbound
    | inl who =>
        change (submitStep (call.call.register state who) who call.call.packet).accepted
          (.inr event) = none
        rwa [submitStep_accepted, Submission.register_accepted]
  advance := advance_preserves timeouts _ (fun step before after unbound arrived => by
    unfold serviceEvent at arrived
    rw [(reactiveApplication_environment_tables timeouts _ before after _ arrived).1]
    exact unbound) (fun _ _ unbound => unbound)

/-- No typed event binding can succeed along a history with zero canonical
calls. Initial input bindings are already installed and are excluded. -/
theorem no_binding_success_without_calls (history : History setup timeouts service)
    (world : TickLedger.State Player Builder Watcher (WireBody setup.informationGraph) App)
    (reached : history.state = some world)
    (empty : ∀ block ∈ world.chain, block.transactions = [])
    {owner : Player} {payload : L.Ty}
    (ref : FieldRef setup.informationGraph.layout (.binding owner payload))
    (event : setup.informationGraph.EventId) (field : ref.field = .inr event)
    (value : L.Val payload) :
    ref.get? world.app.config.store ≠ some (.success value) := by
  intro stored
  obtain ⟨handle, accepted, _, _⟩ :=
    (typed_binding_invariant setup timeouts service history world reached)
      |>.success_provenance ref value stored
  have missing := TickLedger.Contract.NoCallInvariant.trace service (compiled)
    (unbound_without_calls (Watcher := Watcher) setup timeouts event)
    history.trace (by simpa only [TickLedger.chainAt, reached, Option.elim_some] using empty)
    world reached
  rw [field, missing] at accepted
  cases accepted

private theorem canonical_call_of_binding (history : History setup timeouts service)
    {owner : Player} {payload : L.Ty}
    (ref : FieldRef setup.informationGraph.layout (.binding owner payload))
    (event : setup.informationGraph.EventId) (field : ref.field = .inr event)
    (bound : ∃ world, history.state = some world ∧
      ∃ value, ref.get? world.app.config.store = some (.success value)) :
    ∃ block ∈ TickLedger.chainAt service (compiled) history.state, block.transactions ≠ [] := by
  obtain ⟨world, reached, value, stored⟩ := bound
  rw [TickLedger.chainAt, reached, Option.elim_some]
  by_contra! noCalls
  exact no_binding_success_without_calls setup timeouts service history world reached
    noCalls ref event field value stored

/-- If a supported readout requires a successful event binding, possible
omission at every proposal or possible empty selection at every local view
rules out exact implementation by any client. -/
theorem no_exact_readout_requiring_binding
    (canStall : service.CanDrop ∨ service.CanSelectEmpty)
    {owner : Player} {payload : L.Ty}
    (ref : FieldRef setup.informationGraph.layout (.binding owner payload))
    (event : setup.informationGraph.EventId) (field : ref.field = .inr event)
    {Outcome : Type} (read : (target).History → Outcome) (intended : PMF Outcome)
    (requiresBinding : ∀ history, read history ∈ intended.support →
      ∃ world, history.state = some world ∧
        ∃ value, ref.get? world.app.config.store = some (.success value)) :
    ¬ ∃ profile : Profile (game setup timeouts service).behavioralSignature,
      ((game setup timeouts service).runBehavioral profile (service.settle + 1)).map read =
        intended := by
  have needsCall (history : (target).History) (realized : read history ∈ intended.support) :=
    canonical_call_of_binding setup timeouts service history ref event field
      (requiresBinding history realized)
  rcases canStall with drops | empty
  · apply TickLedger.no_exact_readout_requiring_block service (compiled)
      State.publicView State.playerView drops read intended
    intro history realized noBlocks
    obtain ⟨block, recorded, _⟩ := needsCall history realized
    rw [noBlocks] at recorded
    cases recorded
  · exact TickLedger.no_exact_readout_requiring_transaction service (compiled)
      State.publicView State.playerView empty read intended needsCall

/-- A required binding rules out both equilibrium implementations when
every proposal can be omitted or every builder can select nothing.
The Nash obstruction holds for any allowed Nash error because the
required readout law is already impossible. -/
theorem no_equilibrium_requiring_binding
    (canStall : service.CanDrop ∨ service.CanSelectEmpty)
    {owner : Player} {payload : L.Ty}
    (ref : FieldRef setup.informationGraph.layout (.binding owner payload))
    (event : setup.informationGraph.EventId) (field : ref.field = .inr event)
    {Outcome : Type} (read : (target).History → Outcome) (intended : PMF Outcome)
    (payoff : Outcome → Player → ℝ)
    (requiresBinding : ∀ history, read history ∈ intended.support →
      ∃ world, history.state = some world ∧
        ∃ value, ref.get? world.app.config.store = some (.success value)) :
    let model := game setup timeouts service
    let horizon := TickLedger.bounded service (compiled)
    let memory := TickLedger.decisionRecall service (compiled) State.publicView State.playerView
    (∀ error, IsEmpty ((model.toBehavioralGameForm (service.settle + 1)).NashImplementation
      read payoff intended error)) ∧
    IsEmpty (model.SequentialImplementation horizon.wellFoundedHistories read memory
      payoff intended) := by
  let model := game setup timeouts service
  let horizon := TickLedger.bounded service (compiled)
  have impossible := no_exact_readout_requiring_binding setup timeouts service canStall
    ref event field read intended requiresBinding
  constructor
  · intro error
    exact ⟨fun implementation => impossible ⟨implementation.profile, implementation.outcome_eq⟩⟩
  · constructor
    intro implementation
    apply impossible
    refine ⟨implementation.assessment.strategy, ?_⟩
    have outcome := implementation.outcome_eq
    unfold InformationModel.initializedReadout at outcome
    rw [model.runBehavioralTerminalFrom_eq_runBehavioralFrom_of_bounded
      horizon.wellFoundedHistories horizon] at outcome
    exact outcome

/-- A lower bound on omission at each proposal separates any typed
readout requiring a successful binding from every policy's realized law. -/
theorem binding_readout_error_of_omission_bound (rate : Set.Ioc (0 : ℝ) 1)
    (lower : ∀ builder slot chain proposal,
      rate.val ≤ (service.publishes builder slot chain proposal false).toReal)
    {owner : Player} {payload : L.Ty}
    (ref : FieldRef setup.informationGraph.layout (.binding owner payload))
    (event : setup.informationGraph.EventId) (field : ref.field = .inr event)
    {Outcome : Type} (read : (target).History → Outcome) (intended : PMF Outcome)
    (requiresBinding : ∀ history, read history ∈ intended.support →
      ∃ world, history.state = some world ∧
        ∃ value, ref.get? world.app.config.store = some (.success value))
    (profile : Profile (game setup timeouts service).behavioralSignature)
    {error : ℝ} (close : PMF.WithinTV error
      (((game setup timeouts service).runBehavioral profile (service.settle + 1)).map read)
      intended) :
    rate.val ^ (service.settle + 1) ≤ error := by
  apply TickLedger.readout_error_of_omission_bound service (compiled) rate lower
    State.publicView State.playerView profile (service.settle + 1) read intended _ close
  intro history realized noBlocks
  obtain ⟨block, recorded, _⟩ := canonical_call_of_binding setup timeouts service
    history ref event field (requiresBinding history realized)
  rw [noBlocks] at recorded
  cases recorded

end VegasExperiments.TickLedgerCompiler
