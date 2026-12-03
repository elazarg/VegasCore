module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.RevealBlockEndpoint

@[expose] public section

/-! # Reading the start of a block from its end

At the end of a block of concurrent reveals, the deviator's normalized view
determines its view at the start of the block and the output every honest
reveal pending at the start would publish if opened. A block is flat: every
predecessor of a block event precedes the block, so every block event pending
at the start is ready, and concurrently ready events have distinct owners.
-/

noncomputable section

namespace Vegas

open SourceProgram EventGraphRuntime EventGraph

section Generic

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {graph : Vegas.EventGraph Player L}

/-- A block is flat: every predecessor of a block event precedes the block. -/
def BlockFlat (start finish : Nat) : Prop :=
  ∀ event prior : graph.EventId, start ≤ event.val → event.val < finish →
    prior ∈ graph.order.predecessors event → prior.val < start

omit [DecidableEq Player] in
/-- In a flat block every pending block event is ready once every earlier
event has completed. -/
theorem BlockFlat.ready_of_earlier {start finish : Nat}
    (flat : BlockFlat (graph := graph) start finish) {config : graph.Config}
    (earlier : ∀ event : graph.EventId, event.val < start → event ∈ config.cut.completed)
    {event : graph.EventId} (early : start ≤ event.val) (late : event.val < finish)
    (pending : event ∉ config.cut.completed) : config.cut.Ready event :=
  ⟨pending, fun prior member => earlier prior (flat event prior early late member)⟩

end Generic

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]
  {setup : Setup (Player := Player) (L := L)}
  {deps : setup.dataflowGraph.Dependencies}

/-- The start of a block: every earlier event has completed, a later event only
once the block is done, and every block or later event completed so far was
completed silently, a block event exactly when its owner is defaulted. -/
structure BlockStart (start finish : Nat) (config : (serviceGraph setup deps).Config) :
    Prop where
  earlier : ∀ event : (serviceGraph setup deps).EventId, event.val < start →
    event ∈ config.cut.completed
  later : ∀ event : (serviceGraph setup deps).EventId, finish ≤ event.val →
    event ∈ config.cut.completed → BlockDone finish config
  beyond : ∀ event : (serviceGraph setup deps).EventId, finish ≤ event.val →
    event ∈ config.cut.completed → completionOf config event = some ⟨event, none, none⟩
  failed : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val →
    event.val < finish → event ∈ config.cut.completed →
      config.outputs event = failureOutput event
  drained : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val →
    event.val < finish → (event ∈ config.cut.completed ↔
      ∃ owner, (serviceGraph setup deps).actor? event = some owner ∧ owner ∈ config.defaulted)
  silent : ∀ event : (serviceGraph setup deps).EventId, start ≤ event.val →
    event.val < finish → event ∈ config.cut.completed →
      completionOf config event = some ⟨event, none, none⟩

/-- A block start whose block is unfinished lies inside the block. -/
theorem BlockStart.inside {start finish : Nat} {config : (serviceGraph setup deps).Config}
    (begin : BlockStart start finish config) (running : ¬ BlockDone finish config) :
    InBlock start finish config :=
  ⟨begin.earlier, fun event late done => running (begin.later event late done)⟩

end Vegas
