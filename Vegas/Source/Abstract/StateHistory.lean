module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Abstract.PublicPlay
public import Vegas.Source.Abstract.AuthenticOpening
public import Vegas.Source.Abstract.Game

@[expose] public section

/-! # A state of the game with disqualification determines its history

The state of a program contains every cell, the actions of every player and the record of
failures. So it determines the previous state and what was done there, and by induction the
whole history (`Vegas.SourceProgram.Setup.state_injective`).
-/

noncomputable section

namespace Vegas.SourceProgram

open GameTheory GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol
  GameTheory.Math.Probability

variable {Player : Type} [DecidableEq Player] {L : IExpr} [IExpr.ResultTypes L]

namespace ProtocolState

/-- A state determines the state before it, if the actions of the players do not differ. -/
theorem eq_of_step {Γ : SourceCtx Player L} {O : Finset VarId}
    {program : SourceProgram Player L Γ O} {registry : Registry Γ} {revelations : Revelations Γ}
    {before before' after : ProtocolState program}
    {joint joint' : Player → Option (OwnAction Player L)}
    (static : StaticAt program registry revelations before)
    (static' : StaticAt program registry revelations before')
    (level : remaining program before = remaining program before')
    (histories : ∀ who, ownHistory who program before = ownHistory who program before')
    (reached : after ∈ (step program before joint).support)
    (reached' : after ∈ (step program before' joint').support) : before = before' := by
  have configs {Γ : SourceCtx Player L} {registry : Registry Γ} {revelations : Revelations Γ}
      {first second : Config Player L Γ}
      (static : first.registry = registry ∧ @first.revelations = @revelations)
      (static' : second.registry = registry ∧ @second.revelations = @revelations)
      (histories : ∀ who, first.history who = second.history who)
      (cells : first.state = second.state)
      (failures : first.disqualifications = second.disqualifications) : first = second := by
    obtain ⟨_, _, _, history, _⟩ := first
    obtain ⟨_, _, _, history', _⟩ := second
    obtain ⟨rfl, rfl⟩ := static
    obtain ⟨rfl, rfl⟩ := static'
    obtain rfl : history = history' := funext histories
    cases cells
    cases failures
    rfl
  have tail {Γ : SourceCtx Player L} {x : VarId} {cell : CellTy Player L}
      {value value' : CellVal L cell} {first second : State L Γ}
      (same : (Env.cons value first : State L ((x, cell) :: Γ)) = Env.cons value' second) :
      first = second := funext fun _ => funext fun _ => funext fun member =>
    congrArg (fun env : State L ((x, cell) :: Γ) => env.get (.there member)) same
  have records {first second : Disqualifications Player} {event event' : Option Player}
      (same : first.record event = second.record event') : first = second :=
    congrArg Disqualifications.back same
  induction program with
  | ret =>
      exact ((PMF.mem_support_pure_iff _ _).mp reached).symm.trans
        ((PMF.mem_support_pure_iff _ _).mp reached')
  | sample _ _ _ next ih =>
      cases before <;> cases before'
      · obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        have same := entry_injective next (Sum.inr.inj same)
        exact congrArg Sum.inl (configs static static' histories
          (tail (congrArg Config.state same)).symm
            (records (congrArg Config.disqualifications same)).symm)
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne'
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne
      · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, possible', same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        obtain rfl := Sum.inr.inj same
        exact congrArg Sum.inr (ih static static' level histories possible possible')
  | commit _ _ _ _ next ih | reveal _ _ _ _ _ _ next ih =>
      cases before <;> cases before'
      · have same := ((PMF.mem_support_pure_iff _ _).mp reached).symm.trans
          ((PMF.mem_support_pure_iff _ _).mp reached')
        have same := entry_injective next (Sum.inr.inj same)
        exact congrArg Sum.inl (configs static static' histories
          (tail (congrArg Config.state same)) (records (congrArg Config.disqualifications same)))
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne'
      · exact absurd level (Nat.lt_succ_of_le (remaining_le next _)).ne
      · obtain ⟨_, possible, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
        obtain ⟨_, possible', same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
        obtain rfl := Sum.inr.inj same
        exact congrArg Sum.inr (ih static static' level histories possible possible')

end ProtocolState

namespace Setup

variable {setup : Setup (Player := Player) (L := L)}
  {admission : AdmissionRules setup.program}

/-- The states of a play carry the bookkeeping of the program. -/
theorem static_trace : ∀ {state}, (setup.disqualificationProtocol admission).Trace state →
    state.elim True (ProtocolState.StaticAt setup.program [] (Revelations.initial setup.context))
  | _, .start => trivial
  | _, .extend (source := source) prior joint _ reached => by
      have earlier := static_trace prior
      cases source with
      | none =>
          obtain ⟨_, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ProtocolState.staticAt_entry _ _ rfl rfl
      | some source =>
          obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
          exact ProtocolState.staticAt_step _ _ _ source joint _ earlier moved

private theorem not_none_of_step {before : setup.ProtocolState}
    {joint : Player → Option (OwnAction Player L)} :
    none ∉ (setup.protocolStep before joint).support := by
  intro reached
  cases before <;> obtain ⟨_, _, same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached <;>
    cases same

/-- **A state determines its history.** -/
theorem state_injective : Function.Injective
    fun history : (setup.disqualificationProtocol admission).History => history.state := by
  rintro ⟨state, trace⟩ ⟨_, trace'⟩ rfl
  induction trace with
  | start =>
      cases trace' with
      | start => rfl
      | extend _ _ _ reached => exact (not_none_of_step reached).elim
  | @extend source target prior joint legal reached ih =>
      cases trace' with
      | start => exact (not_none_of_step reached).elim
      | @extend source' _ prior' joint' legal' reached' =>
          have before := shown_back legal.1 legal'.1 reached reached' rfl
          have steps who := ownHistory_back who legal legal' reached reached' before rfl
          obtain rfl : joint = joint' := funext fun who => (steps who).2
          obtain rfl : source = source' := by
            cases source <;> cases source'
            · rfl
            · cases before
            · cases before
            · obtain ⟨_, moved, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp reached
              obtain ⟨_, moved', same⟩ := (PMF.mem_support_map_iff _ _ _).mp reached'
              obtain rfl := Option.some.inj same
              exact congrArg some (ProtocolState.eq_of_step (static_trace prior)
                (static_trace prior') (ProtocolState.remaining_shown (Option.some.inj before))
                (fun who => (steps who).1) moved moved')
          cases ih prior'
          rfl

/-- A state determines the history, whether players may omit an action or not. -/
theorem offered_state_injective {omits : Bool} : Function.Injective
    fun history : (setup.offeredProtocol omits).History => history.state := fun first second same =>
  restrictAvailable.history_injective
    (setup.state_injective (admission := .values setup.program)
      (a₁ := restrictAvailable.history first) (a₂ := restrictAvailable.history second) same)

end Setup

end Vegas.SourceProgram
