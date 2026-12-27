module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Structure.Code

@[expose] public section

/-! # The commitment field consumed by a resolution node -/

namespace Vegas.EventGraph.EventCode

variable {Player : Type} {L : IExpr} [IExpr.ResultTypes L] {Field : Type} [DecidableEq Field]
  {layout : Field → EventField Player L}

def resolutionField? : {output : EventField Player L} → EventCode layout output → Option Field
  | _, .resolve _ _ binding _ => some binding.field
  | _, .bind .. | _, .sample .. => none

@[simp] theorem resolutionField?_cast {first second : EventField Player L}
    (equal : first = second) (code : EventCode layout first) :
    (cast (congrArg (EventCode layout) equal) code).resolutionField? = code.resolutionField? := by
  cases equal
  rfl

/-- A resolution subject is among the node's declared reads. -/
theorem resolutionField?_mem_readFields {output : EventField Player L}
    (code : EventCode layout output) (field : Field)
    (resolved : code.resolutionField? = some field) : field ∈ code.readFields := by
  cases code with
  | bind => cases resolved
  | sample => cases resolved
  | resolve owner payload binding checks =>
      have same : binding.field = field := Option.some.inj resolved
      rw [← same]
      exact Finset.mem_insert_self _ _

end Vegas.EventGraph.EventCode
