module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Information.Basic

@[expose] public section

/-! # Observation-local prevalidation

An owner can evaluate a proposed resolution using its own binding and public
data. It needs no foreign hidden binding. Thus checking whether an opening
would publish success can happen before sending that opening publicly.
These laws concern the ideal graph kernel; the public protocol must implement
the corresponding emission rule and preserve its information dependencies.
-/

noncomputable section

namespace Vegas.EventGraph

variable {Player : Type} [DecidableEq Player]
variable {L : IExpr} [R : IExpr.ResultTypes L]
variable {graph : Vegas.EventGraph Player L}

omit [DecidableEq Player] in
/-- Every store operand of a guard check is a public field. The current
proposal is a literal operand rather than a hidden store read. -/
theorem GuardOperand.field?_isPublic {currentPayload payload : L.Ty}
    (operand : GuardOperand graph.layout currentPayload payload)
    (field : graph.Field) (found : operand.field? = some field) :
    graph.fieldPublic field := by
  cases operand with
  | proposed => cases found
  | publicData ref =>
      have same : ref.field = field := Option.some.inj found
      subst field
      change (graph.layout ref.field).IsPublic
      rw [ref.layout_eq]
      trivial
  | publication ref =>
      have same : ref.field = field := Option.some.inj found
      subst field
      change (graph.layout ref.field).IsPublic
      rw [ref.layout_eq]
      trivial

omit [DecidableEq Player] in
/-- A check's decision on a proposal depends only on public store data and the
explicit proposal, irrespective of other players' hidden bindings. -/
theorem GuardCheck.eval?_publicStore {payload : L.Ty}
    (check : GuardCheck graph.layout payload)
    (store : Store graph.layout) (proposal : PublicationResult (L.Val payload)) :
    check.eval? (graph.publicStore store) proposal = check.eval? store proposal := by
  apply check.eval?_congr_reads
  · intro field found
    exact graph.publicStore_of_public store field
      (check.subjectRead.field?_isPublic field found)
  · intro name input ref read field found
    exact graph.publicStore_of_public store field
      ((check.reads ref read).field?_isPublic field found)

omit [DecidableEq Player] in
/-- Anyone can evaluate the deferred guards of an opening from the claimed value and the public
store. The check needs neither the hidden binding nor the strategy of the sender. -/
theorem GuardCheck.allAccepted?_publicStore {payload : L.Ty}
    (checks : List (GuardCheck graph.layout payload)) (store : Store graph.layout)
    (proposal : PublicationResult (L.Val payload)) :
    GuardCheck.allAccepted? checks (graph.publicStore store) proposal =
      GuardCheck.allAccepted? checks store proposal := by
  induction checks with
  | nil => rfl
  | cons check rest ih =>
      simp only [GuardCheck.allAccepted?, check.eval?_publicStore store proposal, ih]

theorem GuardCheck.eval?_playerStore {payload : L.Ty}
    (check : GuardCheck graph.layout payload) (who : Player)
    (store : Store graph.layout) (proposal : PublicationResult (L.Val payload)) :
    check.eval? (graph.playerStore who store) proposal = check.eval? store proposal := by
  have unchanged : ∀ field, graph.fieldPublic field →
      graph.playerStore who store field = store field := by
    intro field isPublic
    apply graph.playerStore_of_visible
    change (graph.layout field).VisibleTo who
    change (graph.layout field).IsPublic at isPublic
    cases kind : graph.layout field <;> simp_all [EventField.IsPublic, EventField.VisibleTo]
  apply check.eval?_congr_reads
  · intro field found
    exact unchanged field (check.subjectRead.field?_isPublic field found)
  · intro name input ref read field found
    exact unchanged field ((check.reads ref read).field?_isPublic field found)

theorem GuardCheck.allAccepted?_playerStore {payload : L.Ty}
    (checks : List (GuardCheck graph.layout payload)) (who : Player)
    (store : Store graph.layout) (proposal : PublicationResult (L.Val payload)) :
    GuardCheck.allAccepted? checks (graph.playerStore who store) proposal =
      GuardCheck.allAccepted? checks store proposal := by
  induction checks with
  | nil => rfl
  | cons check rest ih =>
      simp only [GuardCheck.allAccepted?, check.eval?_playerStore who store proposal, ih]

/-- Owner-local prevalidation computes the exact deterministic resolution
output.  Foreign private bindings are neither needed nor exposed. -/
theorem EventCode.resolveOutput?_playerStore {owner : Player} {payload : L.Ty}
    (binding : FieldRef graph.layout (.binding owner payload))
    (checks : List (GuardCheck graph.layout payload))
    (store : Store graph.layout) (disclose : Bool) :
    EventCode.resolveOutput? binding checks disclose (graph.playerStore owner store) =
      EventCode.resolveOutput? binding checks disclose store := by
  simp only [EventCode.resolveOutput?]
  rw [binding.get?_playerStore owner store rfl]
  congr 1
  funext bound
  rw [GuardCheck.allAccepted?_playerStore]

omit [DecidableEq Player] in
theorem PublicRead.field_isPublic {payload : L.Ty}
    (read : PublicRead graph.layout payload) : graph.fieldPublic read.field := by
  cases read with
  | publicData ref | publication ref =>
      change (graph.layout ref.field).IsPublic
      rw [ref.layout_eq]
      trivial

omit [DecidableEq Player] in
/-- Conservative dependency footprints do not expose otherwise unused hidden
fields to a public distribution. -/
theorem PublicDist.eval?_publicStore {payload : L.Ty}
    (law : PublicDist graph.layout payload) (store : Store graph.layout) :
    law.eval? (graph.publicStore store) = law.eval? store := by
  apply law.eval?_congr_reads
  intro name input ref _
  exact PublicRead.get?_congr (law.reads ref) _ _
    (graph.publicStore_of_public store _ (law.reads ref).field_isPublic)

end Vegas.EventGraph
