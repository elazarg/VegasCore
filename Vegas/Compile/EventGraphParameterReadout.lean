module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.EventGraphReadoutComplete
public import Vegas.Source.InitialState
public import Vegas.Source.ValueBinding

@[expose] public section

/-! # Context agreement of decoded graph states

A source state decoded from a store agrees with that store on every context
reference (`Vegas.decodeState?_agrees`).
-/

noncomputable section

namespace Vegas

open SourceProgram

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L]

omit [DecidableEq Player] [IExpr.ResultTypes L] in
theorem decodeState?_agrees {Field : Type}
    {layout : Field → EventGraph.EventField Player L}
    {Γ : SourceCtx Player L} (refs : ContextRefs layout Γ)
    (store : EventGraph.Store layout) (source : State L Γ)
    (decoded : decodeState? refs store = some source) : refs.Agrees source store := by
  induction Γ with
  | nil => intro name cell ref; nomatch ref
  | cons entry Γ ih =>
      obtain ⟨name, cell⟩ := entry
      cases cell <;>
        cases head : (refs.get HasVar.here).get? store <;>
        cases tail : decodeState? refs.tail store <;>
        simp only [decodeState?, head, tail, bind, Option.bind, pure,
          Option.some.injEq, reduceCtorEq] at decoded
      all_goals
        subst source
        intro readName readCell ref
        cases ref with
        | here => exact head
        | there prior => exact ih refs.tail _ tail prior

end Vegas
