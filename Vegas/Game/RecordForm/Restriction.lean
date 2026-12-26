module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Protocol.MenuRestriction
public import Vegas.Game.RecordForm.Basic

@[expose] public section

/-! # Offering fewer actions

A protocol in record form stays in record form if it offers fewer actions.
-/

noncomputable section

namespace Vegas.RecordForm

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol

variable {ι : Type} {E : ExecutionProtocol ι} {M : InformationModel E}
  {available : (state : E.State) → (i : ι) → Set (E.Action i)}
  {included : ∀ state i, available state i ⊆ E.available state i}
  {progress : ∀ state, ¬ E.terminal state →
    ∃ joint, IsLegalJoint (E.active state) (available state) joint}

open restrictAvailable in
/-- The parts of the states are the same as before. -/
@[reducible] def restrict (R : RecordForm M)
    (menu : ∀ who, M.InfoState who → Set (Option (E.Action who)))
    (adequate : ∀ who {state}
      (trace : (E.restrictAvailable available included progress).Trace state)
      (choice : Option (E.Action who)),
      choice ∈ menu who (M.infoOf who (restrictAvailable.trace trace)) ↔
        LegalOption (E.restrictAvailable available included progress) state who choice) :
    RecordForm (M.restrictMenu menu adequate) where
  Public := R.Public
  Private := R.Private
  Action := R.Action
  shown := R.shown
  kept := R.kept
  name := R.name
  alone h := R.alone (history h)
  active_running h := R.active_running (history h)
  active_shown {h h'} := R.active_shown (h := history h) (h' := history h')
  terminal_shown {h h'} := R.terminal_shown (h := history h) (h' := history h')
  finite_available h i := (R.finite_available (history h) i).subset (included h.state i)
  name_injOn h _ acts := (R.name_injOn (history h) acts).mono (included h.state _)
  info_iff {h h'} i := by
    rw [M.restrictMenu_infoOf, M.restrictMenu_infoOf]
    exact R.info_iff (h := history h) (h' := history h')
  fresh {h} _ permitted := R.fresh (h := history h) (legal permitted)
  back {h h'} _ _ permitted permitted' :=
    R.back (h := history h) (h' := history h') (legal permitted) (legal permitted')
  start_idle := R.start_idle
  draw permitted := R.draw (legal permitted)
  other {h} _ permitted := R.other (h := history h) (legal permitted)
  own {h h'} _ _ permitted permitted' :=
    R.own (h := history h) (h' := history h') (legal permitted) (legal permitted')
  law {h h'} _ permitted permitted' :=
    R.law (h := history h) (h' := history h') (legal permitted) (legal permitted')
  law_idle {h h'} _ permitted permitted' :=
    R.law_idle (h := history h) (h' := history h') (legal permitted) (legal permitted')
  faithful {h} _ permitted := R.faithful (h := history h) (legal permitted)

end Vegas.RecordForm
