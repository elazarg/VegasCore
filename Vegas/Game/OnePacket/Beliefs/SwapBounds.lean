module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.OnePacket.Beliefs.SwapGuardSite
public import Vegas.Pending.ReactiveBoundedValues

@[expose] public section

/-! # The site swap keeps the message bounds

The message bounds cover the binding fields when they contain every value of
every binding field (`Vegas.BindingFieldsCovered`), which follows from covering
every output value and every initial binding input
(`Vegas.bindingFieldsCovered_of_covers`).

Along every history of the one-packet game, every openable candidate in the
contract's catalogue is then within the message bounds
(`Vegas.candidate_mem_values_of_trace`). Initially an openable candidate is the
typed value of an initial binding input of its owner. Afterwards a value becomes
openable only when a submission of the menu prepares it, and the menu admits
only bounded opening data; freezing only makes fresh candidates unopenable, and
inclusion and environment service only freeze.

Hence the site swap between two histories keeps the message bounds
(`Vegas.siteSwap_bounded`): it transposes openable candidates of the two views,
or values of a binding field.
-/

noncomputable section

namespace Vegas

open SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol Interaction
  EventGraphRuntime

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {timeouts : EventTimeouts setup.informationGraph}
  {bounds : MessageBounds setup.informationGraph}

/-- Every value of the payload type of every binding field is within the message
bounds. -/
def BindingFieldsCovered (bounds : MessageBounds setup.informationGraph) : Prop :=
  ∀ field owner payload, setup.informationGraph.layout field = .binding owner payload →
    ∀ value : L.Val payload, (⟨payload, value⟩ : Raw L) ∈ bounds.values

/-- The message bounds cover every value of every initial binding input. -/
def EventGraphRuntime.MessageBounds.CoversInputValues (bounds : MessageBounds
  setup.informationGraph) :
    Prop :=
  ∀ input owner payload, setup.informationGraph.inputLayout input = .binding owner payload →
    ∀ value : L.Val payload, (⟨payload, value⟩ : Raw L) ∈ bounds.values

/-- **Binding fields are covered** when the bounds cover every output value and
every value of an initial binding input. -/
theorem bindingFieldsCovered_of_covers (covers : bounds.CoversOutputValues)
    (inputs : bounds.CoversInputValues) : BindingFieldsCovered bounds := by
  intro field owner payload layoutEq
  cases field with
  | inl input => exact inputs input owner payload layoutEq
  | inr event =>
      have covered := covers event
      change setup.informationGraph.outputLayout event = .binding owner payload at layoutEq
      rw [layoutEq] at covered
      exact covered

omit [IExpr.ResultTypes L] in
/-- A typed initial value makes openable only a value of a binding field. -/
private theorem openable_of_candidateOfValue (owner : Player)
    (kind : EventGraph.EventField Player L) (value : kind.Value) (raw : Raw L)
    (found : State.candidateOfValue owner kind value = .openable raw) :
    ∃ (inputOwner : Player) (payload : L.Ty) (typed : L.Val payload),
      kind = .binding inputOwner payload ∧ raw = ⟨payload, typed⟩ := by
  cases kind with
  | publicData | publication | privateInput => cases found
  | binding inputOwner payload =>
      simp only [State.candidateOfValue] at found
      split_ifs at found
      cases value with
      | failure => cases found
      | success typed => cases found; exact ⟨inputOwner, payload, typed, rfl, rfl⟩

variable {leaks : MessageNetwork.ObservationRule Player (WitnessedPacket setup.informationGraph)}

variable {horizon : Nat}
  {scheduler : (application setup timeouts leaks).Scheduler}

/-- Every initial state of the supplied runtime has its openable candidates
within the bounds when the bounds cover the initial binding inputs. -/
theorem candidateValues_initial (covers : bounds.CoversInputValues)
    (state : EventGraphRuntime.State setup.informationGraph) (member : state ∈ (initialDistribution
      setup).support) :
    bounds.CandidateValues state := by
  rw [initialDistribution, serviceInitialDistribution, PMF.support_map] at member
  obtain ⟨initial, _, rfl⟩ := member
  rintro ⟨owner, slot⟩ raw found
  rw [EventGraphRuntime.State.initial_candidate] at found
  cases slot with
  | prepared serial => cases found
  | initial input =>
      obtain ⟨inputOwner, payload, typed, layoutEq, rfl⟩ :=
        openable_of_candidateOfValue owner _ _ raw found
      exact covers input inputOwner payload layoutEq typed

/-- A transposition of two values within the bounds keeps the bounds. -/
private theorem pairSwap_mem_values {pair : Option (Raw L × Raw L)}
    (within : ∀ left right, pair = some (left, right) →
      left ∈ bounds.values ∧ right ∈ bounds.values)
    {raw : Raw L} (member : raw ∈ bounds.values) :
    EventGraph.pairSwap pair raw ∈ bounds.values := by
  cases pair with
  | none => exact member
  | some pair =>
      rcases pair with ⟨left, right⟩
      obtain ⟨leftWithin, rightWithin⟩ := within left right rfl
      simp only [EventGraph.pairSwap]
      by_cases isLeft : raw = left
      · subst isLeft
        rw [@Equiv.swap_apply_left _ (fun a b => Classical.propDecidable (a = b))]
        exact rightWithin
      · by_cases isRight : raw = right
        · subst isRight
          rw [@Equiv.swap_apply_right _ (fun a b => Classical.propDecidable (a = b))]
          exact leftWithin
        · rw [@Equiv.swap_apply_of_ne_of_ne _ (fun a b => Classical.propDecidable (a = b)) _ _ _
            isLeft isRight]
          exact member

variable [Fintype Player]

variable (leaks bounds) in
/-- Openable candidates stay within the bounds along every one-packet response
and every environment step. -/
private theorem candidateValues_serviceInvariant :
    (bounds.onePacketMenu timeouts leaks).ServiceInvariant scheduler
      (fun execution => bounds.CandidateValues execution.application) where
  respond execution who action valid member :=
    bounds.candidateValues_respond timeouts leaks execution who action valid (by
      intro material transmitted
      have allowed := (bounds.menu_mem timeouts leaks who _ _ _).mp
        ((bounds.mem_onePacketActions timeouts leaks who _ _ _).mp member).1
      rw [transmitted] at allowed
      exact allowed.1.1.2)
  environment execution next command valid _ reached :=
    bounds.candidateValues_environment timeouts leaks execution next command valid reached

/-- **Openable candidates are within the bounds.** Along every history of the
one-packet game, every openable candidate of the catalogue is within the message
bounds, when the bounds cover every value of every initial binding input. -/
theorem candidate_mem_values_of_trace (covers : bounds.CoversInputValues)
    {control : (application setup timeouts leaks).Control}
    (trace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace (some control))
    {handle : Handle setup.informationGraph} {raw : Raw L}
    (found : control.execution.application.candidates.lookup handle = .openable raw) :
    raw ∈ bounds.values :=
  (candidateValues_serviceInvariant (timeouts := timeouts) bounds leaks).history
    (initialDistribution setup)
    horizon
    (fun state member => candidateValues_initial covers state member) trace handle raw found

variable [DecidableEq (CellTy Player L)]

omit [Fintype Player] in
/-- Two paired values of a commitment cell are values of its binding field. -/
private theorem commitmentRawPair_mem_values {p q : ProtocolState setup.program}
    (covered : BindingFieldsCovered bounds) (field : setup.informationGraph.Field)
    {left right : Raw L}
    (paired : commitmentRawPair setup p q (fieldCell setup field) = some (left, right)) :
    left ∈ bounds.values ∧ right ∈ bounds.values := by
  have layoutEq := layout_fieldCell setup field
  generalize fieldCell setup field = cell at layoutEq paired
  rcases cell with ⟨name, kind⟩
  cases kind with
  | publicData | privateInput | publication => cases paired
  | commitment owner payload =>
      have all := covered _ owner payload layoutEq
      simp only [commitmentRawPair] at paired
      split at paired
      · split_ifs at paired
        cases paired
        exact ⟨all _, all _⟩
      · cases paired

/-- **The site swap keeps the message bounds** when they cover every binding
field. -/
theorem siteSwap_bounded (covered : BindingFieldsCovered bounds) (who : Player)
    {first second : (application setup timeouts leaks).Control}
    (firstTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some first))
    (secondTrace : (onePacketProtocol setup timeouts leaks bounds horizon scheduler).Trace
      (some second)) {p q : ProtocolState setup.program}
    (publicAgree : PublicCellsAgree setup p q) (succeed : CommitmentCellsSucceed setup p q) :
    ∀ handle raw, raw ∈ bounds.values →
      (siteSwap who (first.execution.observe (application setup timeouts leaks) who).application
        (second.execution.observe (application setup timeouts leaks) who).application publicAgree
          succeed).raw handle raw ∈ bounds.values := by
  intro handle raw member
  have inputs : bounds.CoversInputValues := fun input => covered (.inl input)
  change EventGraph.pairSwap (siteHandlePairs who _ _ p q handle) raw ∈ _
  refine pairSwap_mem_values (fun left right paired => ?_) member
  unfold siteHandlePairs at paired
  split_ifs at paired with owned
  · unfold ownerHandlePairs at paired
    simp only [owned, ↓reduceIte] at paired
    split at paired
    · rename_i firstFound secondFound
      split_ifs at paired
      cases paired
      exact ⟨candidate_mem_values_of_trace (timeouts := timeouts) inputs firstTrace firstFound,
        candidate_mem_values_of_trace (timeouts := timeouts) inputs secondTrace secondFound⟩
    · cases paired
  · unfold betweenHandlePairs at paired
    split_ifs at paired with found
    exact commitmentRawPair_mem_values covered _ paired

end Vegas
