module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExperiments.TickLedgerAdmission
public import GameTheoryExtensions.Analysis.Protocol.OutcomeImplementation

@[expose] public section

/-! # Deadline obstructions for the tick ledger -/

noncomputable section

namespace VegasExperiments.TickLedger

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player Builder Watcher Input Body App : Type} [DecidableEq Player] [DecidableEq Builder]
  [DecidableEq Watcher] [Fintype Player] [Fintype Watcher]

local notation "World" => State Player Builder Watcher Body App
local notation "ClientMove" => Request Player Watcher Input
local notation "Chain" => List (Block Player Builder Watcher Body)

omit [Fintype Player] [Fintype Watcher] in
private theorem deliver_chain (state : World) (delivery : Delivery Player Builder Watcher) :
    (state.deliver delivery).chain = state.chain := by
  unfold State.deliver
  split
  · rfl
  · split <;> rfl

omit [Fintype Player] [Fintype Watcher] in
private theorem fold_arrivals_chain (state : World)
    (batch : List (Delivery Player Builder Watcher)) :
    (batch.foldl State.deliver state).chain = state.chain := by
  induction batch generalizing state with
  | nil => rfl
  | cons head tail ih => rw [List.foldl_cons, ih, deliver_chain]

/-- At each possible proposal a slot can still go unpublished. The law of
the drop may depend on the entire public chain and the proposal. -/
def Service.CanDrop (service : Service Player Builder Watcher Input Body) : Prop :=
  ∀ builder clock chain proposed, false ∈ (service.publishes builder clock chain proposed).support

/-- Empty selection is possible even with local copies of every submitted call. -/
def Service.CanSelectEmpty (service : Service Player Builder Watcher Input Body) : Prop :=
  ∀ builder view, [] ∈ (service.select builder view).support

private theorem tick_can_keep (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App) (state : World)
    (joint : Player → ClientMove)
    (invariant : Chain → Prop) (holds : invariant state.chain)
    (canKeep : ∀ delivered : World, ∀ builder, invariant delivered.chain →
      ∃ ids ∈ (service.select builder (delivered.builderView builder)).support,
        ∃ published ∈ (service.publishes builder delivered.clock delivered.chain
          (delivered.proposal builder service.capacity ids)).support,
          invariant (if published then
            (delivered.publish contract builder
              (delivered.proposal builder service.capacity ids)).chain else delivered.chain)) :
    ∃ next ∈ (tick service contract state joint).support, invariant next.chain := by
  obtain ⟨submitted, sent⟩ := (service.submit contract.encode state joint).support_nonempty
  obtain ⟨batch, routed⟩ := (service.transport submitted.networkView).support_nonempty
  let delivered := batch.foldl State.deliver submitted
  obtain ⟨builder, chosen⟩ := (service.proposer delivered.clock delivered.chain).support_nonempty
  have chain : delivered.chain = state.chain :=
    (fold_arrivals_chain submitted batch).trans
      (service.submit_clock_chain contract state joint _ sent).2
  obtain ⟨ids, selected, published, publication, kept⟩ :=
    canKeep delivered builder (chain.symm ▸ holds)
  let closed := if published then delivered.publish contract builder
    (delivered.proposal builder service.capacity ids) else delivered
  have resolved : closed ∈ (resolveSlot service contract state joint).support := by
    unfold resolveSlot
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨submitted, sent, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨batch, routed, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨builder, chosen, ?_⟩
    refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨ids, selected, ?_⟩
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨published, publication, rfl⟩
  obtain ⟨app, reached⟩ := (contract.advance (state.clock + 1) closed.app).support_nonempty
  refine ⟨{ closed with app, clock := state.clock + 1 }, ?_, ?_⟩
  · exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨closed, resolved,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨app, reached, rfl⟩⟩
  · cases published <;> exact kept

theorem tick_can_omit (service : Service Player Builder Watcher Input Body)
    (contract : Contract Player Watcher Input Body App) (drops : service.CanDrop) (state : World)
    (joint : Player → ClientMove) :
    ∃ next ∈ (tick service contract state joint).support, next.chain = state.chain := by
  apply tick_can_keep service contract state joint (· = state.chain) rfl
  intro delivered builder same
  obtain ⟨ids, selected⟩ :=
    (service.select builder (delivered.builderView builder)).support_nonempty
  exact ⟨ids, selected, false, drops _ _ _ _, same⟩

variable (service : Service Player Builder Watcher Input Body)
  (contract : Contract Player Watcher Input Body App)

abbrev chainAt (state : (protocol service contract).State) : Chain := state.elim [] State.chain

/-- Admission and expiry may update an application without included calls.
This invariant identifies facts that both of those operations preserve. -/
structure Contract.NoCallInvariant (valid : App → Prop) : Prop where
  initial : ∀ state ∈ contract.initial.support, valid state
  encode : ∀ state author known input, valid state →
    valid (contract.encode state author known input).1
  advance : ∀ slot state next, valid state →
    next ∈ (contract.advance slot state).support → valid next

private theorem resolve_without_calls {valid : App → Prop}
    (invariant : Contract.NoCallInvariant contract valid)
    (before closed : World) (joint : Player → ClientMove)
    (reached : closed ∈ (resolveSlot service contract before joint).support)
    (empty : ∀ block ∈ closed.chain, block.transactions = []) :
    (∀ block ∈ before.chain, block.transactions = []) ∧ (valid before.app → valid closed.app) := by
  obtain ⟨submitted, sent, routed⟩ := (PMF.mem_support_bind_iff _ _ _).mp reached
  obtain ⟨batch, _, chosen⟩ := (PMF.mem_support_bind_iff _ _ _).mp routed
  let delivered := batch.foldl State.deliver submitted
  have chain : delivered.chain = before.chain :=
    (fold_arrivals_chain submitted batch).trans
      (service.submit_clock_chain contract before joint _ sent).2
  have delivers (state : World) (arrivals : List (Delivery Player Builder Watcher)) :
      (arrivals.foldl State.deliver state).app = state.app := by
    induction arrivals generalizing state with
    | nil => rfl
    | cons delivery rest induction =>
        rw [List.foldl_cons, induction]
        unfold State.deliver
        split
        · rfl
        · split <;> rfl
  have applies (start : valid before.app) : valid delivered.app := by
    rw [show delivered.app = submitted.app from delivers submitted batch]
    apply service.submit_preserves contract (fun world => valid world.app) _ before joint start
      submitted sent
    intro state who request holds
    cases request with
    | wait => exact holds
    | send fee input =>
        exact invariant.encode state.app who
          (state.availableEvidence service.close service.archiveRelease who) input holds
    | relay =>
        simp only [State.request]
        split <;> exact holds
  obtain ⟨who, _, selected⟩ := (PMF.mem_support_bind_iff _ _ _).mp chosen
  obtain ⟨nominations, _, publishedLaw⟩ := (PMF.mem_support_bind_iff _ _ _).mp selected
  obtain ⟨published, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp publishedLaw
  cases published with
  | false => exact ⟨fun block member => empty block (chain.symm ▸ member), applies⟩
  | true =>
      let packets := delivered.proposal who service.capacity nominations
      let block : Block Player Builder Watcher Body := ⟨delivered.clock, who, packets,
        (applyBlock contract delivered.clock delivered.app packets).2⟩
      change ∀ entry ∈ delivered.chain ++ [block], entry.transactions = [] at empty
      have noPackets : packets = [] := empty block (List.mem_append_right _ (by simp))
      refine ⟨fun entry member => empty entry (List.mem_append_left _ (chain.symm ▸ member)), ?_⟩
      intro holds
      change valid (delivered.publish contract who packets).app
      simpa only [State.publish, noPackets, applyBlock, List.foldl_nil] using applies holds

/-- On any initialized trace containing zero transactions, only admission
and time advance can affect the application, even if empty blocks publish. -/
theorem Contract.NoCallInvariant.trace {valid : App → Prop}
    (invariant : Contract.NoCallInvariant contract valid)
    {state : (protocol service contract).State} (trace : (protocol service contract).Trace state)
    (empty : ∀ block ∈ chainAt service contract state, block.transactions = []) :
    ∀ world, state = some world → valid world.app := by
  induction trace with
  | start => intro _ impossible; cases impossible
  | @extend before after prior joint legal reached induction =>
      intro world same
      subst after
      cases before with
      | none =>
          obtain ⟨app, drawn, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          exact invariant.initial app drawn
      | some before =>
          obtain ⟨next, supported, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          cases Option.some.inj same
          obtain ⟨closed, resolved, updated⟩ := (PMF.mem_support_bind_iff _ _ _).mp supported
          obtain ⟨_, advanced, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp updated
          have stays := resolve_without_calls service contract invariant before closed
            (fun who => (joint who).getD .wait) resolved empty
          exact invariant.advance _ _ _ (stays.2 (induction stays.1 before rfl)) advanced

private theorem run_can_keep_chain (invariant : Chain → Prop)
    (canKeep : ∀ state joint, invariant state.chain →
      ∃ next ∈ (tick service contract state joint).support, invariant next.chain)
    (chooser : (protocol service contract).RandomizedChooser) (fuel : Nat)
    (initial : (protocol service contract).History)
    (holds : invariant (chainAt service contract initial.state)) :
    ∃ final ∈ ((protocol service contract).runRandomizedFor chooser fuel initial).support,
      invariant (chainAt service contract final.state) := by
  have stepCanKeep {state : (protocol service contract).State}
      (joint : {joint // (protocol service contract).Legal state joint})
      (holds : invariant (chainAt service contract state)) :
      ∃ next ∈ ((protocol service contract).step state joint).support,
        invariant (chainAt service contract next) := by
    cases state with
    | none =>
        obtain ⟨app, reached⟩ := contract.initial.support_nonempty
        exact ⟨some (State.start app), (PMF.mem_support_map_iff _ _ _).mpr
          ⟨app, reached, rfl⟩, holds⟩
    | some world =>
        obtain ⟨next, reached, keeps⟩ := canKeep world (fun who =>
          (joint.1 who).getD .wait) holds
        exact ⟨some next, (PMF.mem_support_map_iff _ _ _).mpr ⟨next, reached, rfl⟩, keeps⟩
  induction fuel generalizing initial with
  | zero => exact ⟨initial, by simp, holds⟩
  | succ fuel ih =>
      by_cases stopped : (protocol service contract).terminal initial.state
      · exact ⟨initial, by simp [stopped], holds⟩
      · rw [ExecutionProtocol.runRandomizedFor_succ_of_not_terminal chooser fuel stopped]
        obtain ⟨joint, drawn⟩ := (chooser initial stopped).support_nonempty
        obtain ⟨next, reached, keeps⟩ := stepCanKeep joint holds
        obtain ⟨final, later, chain⟩ := ih (initial.extend joint.2 reached) keeps
        refine ⟨final, (PMF.mem_support_bind_iff _ _ _).mpr ⟨joint, drawn, ?_⟩, chain⟩
        rw [PMF.mem_support_bindOnSupport_iff]
        exact ⟨next, reached, later⟩

/-- If omission has positive support after each actual proposal, every
policy has a supported history without any new blocks, even with retries. -/
theorem run_can_omit_every_block (drops : service.CanDrop)
    (chooser : (protocol service contract).RandomizedChooser) (fuel : Nat)
    (initial : (protocol service contract).History) :
    ∃ final ∈ ((protocol service contract).runRandomizedFor chooser fuel initial).support,
      chainAt service contract final.state = chainAt service contract initial.state := by
  apply run_can_keep_chain service contract (· = chainAt service contract initial.state) _ _ _ _ rfl
  intro state joint same
  obtain ⟨next, reached, unchanged⟩ := tick_can_omit service contract drops state joint
  exact ⟨next, reached, unchanged.trans same⟩

/-- Ever receiving a packet can be insufficient even when every slot publishes. -/
theorem run_can_include_no_transactions (empty : service.CanSelectEmpty)
    (chooser : (protocol service contract).RandomizedChooser) (fuel : Nat) :
    ∃ final ∈ ((protocol service contract).runRandomizedFor chooser fuel
      (protocol service contract).initHistory).support,
      ∀ block ∈ chainAt service contract final.state, block.transactions = [] := by
  let invariant : Chain → Prop := fun chain => ∀ block ∈ chain, block.transactions = []
  apply run_can_keep_chain service contract invariant
  · intro state joint holds
    apply tick_can_keep service contract state joint invariant holds
    intro delivered builder prior
    obtain ⟨published, outcome⟩ :=
      (service.publishes builder delivered.clock delivered.chain
        (delivered.proposal builder service.capacity [])).support_nonempty
    refine ⟨[], empty _ _, published, outcome, ?_⟩
    cases published
    · exact prior
    · intro block member
      rcases List.mem_append.mp member with old | new
      · exact prior block old
      · cases List.mem_singleton.mp new
        simp [State.proposal]
  · simp [invariant, chainAt, protocol, ExecutionProtocol.initHistory]

variable {Public Private Outcome : Type} (publicState : App → Public)
  (privateState : App → Player → Private)

/-- If every slot can still be missed, a contract readout requiring
published evidence by settlement has no exact implementation. -/
theorem no_exact_readout_requiring_block (drops : service.CanDrop)
    (readout : (protocol service contract).History → Outcome) (intended : PMF Outcome)
    (requiresBlock : ∀ final, readout final ∈ intended.support →
      chainAt service contract final.state ≠ []) :
    ¬ ∃ profile : Profile
        (information service contract publicState privateState).behavioralSignature,
      ((information service contract publicState privateState).runBehavioral profile
        (service.settle + 1)).map readout = intended := by
  apply no_exact_readout_of_unavoidable_failure
  intro profile
  let game := information service contract publicState privateState
  obtain ⟨final, supported, empty⟩ := run_can_omit_every_block service contract drops
    (game.randomizedChooser profile) (service.settle + 1) (protocol service contract).initHistory
  exact ⟨final, supported, fun success => requiresBlock final success empty⟩

/-- Exact implementation of a readout requiring a published transaction
fails if every builder can leave every slot empty. -/
theorem no_exact_readout_requiring_transaction (empty : service.CanSelectEmpty)
    (readout : (protocol service contract).History → Outcome) (intended : PMF Outcome)
    (requiresTransaction : ∀ final, readout final ∈ intended.support →
      ∃ block ∈ chainAt service contract final.state, block.transactions ≠ []) :
    ¬ ∃ profile : Profile
        (information service contract publicState privateState).behavioralSignature,
      ((information service contract publicState privateState).runBehavioral profile
        (service.settle + 1)).map readout = intended := by
  apply no_exact_readout_of_unavoidable_failure
  intro profile
  let game := information service contract publicState privateState
  obtain ⟨final, supported, absent⟩ := run_can_include_no_transactions service contract empty
    (game.randomizedChooser profile) (service.settle + 1)
  refine ⟨final, supported, fun success => ?_⟩
  obtain ⟨block, member, nonempty⟩ := requiresTransaction final success
  exact nonempty (absent block member)

end VegasExperiments.TickLedger
