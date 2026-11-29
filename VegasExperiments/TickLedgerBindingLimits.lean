module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerLimits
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
  have needsCall (history : (target).History) (realized : read history ∈ intended.support) :
      ∃ block ∈ TickLedger.chainAt service (compiled) history.state, block.transactions ≠ [] := by
    obtain ⟨world, reached, value, stored⟩ := requiresBinding history realized
    rw [TickLedger.chainAt, reached, Option.elim_some]
    by_contra! noCalls
    exact no_binding_success_without_calls setup timeouts service history world reached
      noCalls ref event field value stored
  rcases canStall with drops | empty
  · apply TickLedger.no_exact_readout_requiring_block service (compiled)
      State.publicView State.playerView drops read intended
    intro history realized noBlocks
    obtain ⟨block, recorded, _⟩ := needsCall history realized
    rw [noBlocks] at recorded
    cases recorded
  · exact TickLedger.no_exact_readout_requiring_transaction service (compiled)
      State.publicView State.playerView empty read intended needsCall

end VegasExperiments.TickLedgerCompiler
