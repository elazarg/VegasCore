module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.ReactiveHistory

@[expose] public section

/-! # Responses and activations in the environment's recall -/

noncomputable section

namespace Interaction.ReactiveApplication

open GameTheory.Protocol GameTheory.Protocol.ExecutionProtocol GameTheory.Math.Probability

variable {Principal : Type} [DecidableEq Principal] (app : ReactiveApplication Principal)

theorem environmentStep_environmentRecall (execution next : app.Execution) (command : app.Command)
    (reached : next ∈ (execution.environmentStep app command).support) :
    next.environmentRecall = execution.environmentRecall ++
      [⟨execution.observeEnvironment app, command⟩] := by
  obtain ⟨updated, _, rfl⟩ := PMF.support_map .. ▸ reached
  rfl

/-- Between rounds, the turns at which a player saw a given public observation can be counted in
the environment's recall. -/
theorem public_response_count_eq_activations
    (localPublic : (app).LocalObservation → (app).PublicObservation)
    (agrees : ∀ state who, localPublic ((app).observePlayer state who) = (app).observePublic state)
    (test : (app).PublicObservation → Bool) (owner : Principal)
    (initial : PMF (app).State) (horizon : Nat) (scheduler : (app).Scheduler)
    {control : (app).Control}
    (trace : ((app).protocol initial horizon scheduler).Trace (some control))
    (boundary : control.actor = none) :
    (control.execution.logs owner).countP
        (fun entry => test (localPublic entry.beforeView.application)) =
      control.execution.environmentRecall.countP (fun entry => match entry.command with
        | .activate actor => if actor = owner then test entry.beforeView.application else false
        | _ => false) := by
  let responses := fun execution : (app).Execution => (execution.logs owner).countP
    (fun entry => test (localPublic entry.beforeView.application))
  let activations := fun execution : (app).Execution => execution.environmentRecall.countP
    (fun entry => match entry.command with
      | .activate actor => if actor = owner then test entry.beforeView.application else false
      | _ => false)
  let pending := fun current : (app).Control => if current.actor = some owner then
    if test ((app).observePublic current.execution.application) then 1 else 0 else 0
  let property := fun state : (app).ProtocolState => state.elim True
    (fun current => responses current.execution + pending current = activations current.execution)
  have responseCount (execution : (app).Execution) (actor : Principal) (response : (app).Action) :
      responses (execution.respond app actor response) = responses execution +
        if actor = owner then (if test ((app).observePublic execution.application) then 1 else 0)
          else 0 := by
    by_cases same : actor = owner
    · subst actor
      rcases response with ⟨_ | material⟩ <;>
        simp only [responses, Execution.respond, ite_true, List.countP_append,
          List.countP_singleton, agrees, Execution.observe]
    · have other : owner ≠ actor := Ne.symm same
      simp only [responses, (app).respond_recall_other execution actor owner other response,
        same, ite_false, Nat.add_zero]
  have accounting : ∀ {state} (_history : ((app).protocol initial horizon scheduler).Trace state),
      property state := by
    intro state history
    induction history with
    | start => trivial
    | @extend source target prior joint legal reached ih =>
        change target ∈ ((app).transition initial horizon scheduler source joint).support at reached
        cases source with
        | none =>
            obtain ⟨state, _, rfl⟩ := PMF.support_map .. ▸ reached
            simp only [property, Option.elim_some, responses, activations, pending,
              Execution.initial, List.countP_nil, reduceCtorEq, ite_false, Nat.add_zero]
        | some current =>
            rcases current with ⟨remaining, actor, execution⟩
            cases actor with
            | some actor =>
                cases (PMF.mem_support_pure_iff _ _).mp reached
                change responses (execution.respond app actor ((joint actor).getD ⟨none⟩)) + _ = _
                rw [responseCount]
                simpa only [property, Option.elim_some, pending, (app).respond_environmentRecall,
                  activations, Option.some.injEq, reduceCtorEq, ite_false, Nat.add_zero] using ih
            | none =>
                cases remaining with
                | zero => exact (legal.1 ⟨rfl, rfl⟩).elim
                | succ remaining =>
                    obtain ⟨command, _, moved⟩ :=
                      Set.mem_iUnion₂.mp (PMF.support_bind .. ▸ reached)
                    obtain ⟨next, supported, rfl⟩ := PMF.support_map .. ▸ moved
                    have counted : responses execution = activations execution := by
                      simpa only [property, Option.elim_some, pending, reduceCtorEq, ite_false,
                        Nat.add_zero] using ih
                    change responses next + pending ⟨remaining, command.actor? app, next⟩ =
                      activations next
                    apply (app).environmentStep_cases execution next command supported
                    · simpa only [responses, activations, pending, Command.actor?, reduceCtorEq,
                        ite_false, Nat.add_zero, List.countP_append, List.countP_singleton,
                        Bool.false_eq_true] using counted
                    · intro actor sample _
                      by_cases same : actor = owner
                      · simpa only [responses, activations, pending, Command.actor?,
                          Option.some.injEq, same, ite_true, List.countP_append,
                          List.countP_singleton, Execution.observeEnvironment] using congrArg
                            (fun value => value +
                              if test ((app).observePublic execution.application) then 1 else 0)
                            counted
                      · simpa only [responses, activations, pending, Command.actor?,
                          Option.some.injEq, same, ite_false, List.countP_append,
                          List.countP_singleton, Bool.false_eq_true, Nat.add_zero] using counted
                    · intro id
                      have kept : (execution.includePending app id).logs = execution.logs := by
                        cases found : (execution.network.includePending id).1 <;>
                          simp only [Execution.includePending, found]
                      simpa only [responses, activations, pending, Command.actor?, reduceCtorEq,
                        ite_false, Nat.add_zero, List.countP_append, List.countP_singleton,
                        Bool.false_eq_true, kept] using counted
                    · intro command native _
                      simpa only [responses, activations, pending, Command.actor?, reduceCtorEq,
                        ite_false, Nat.add_zero, List.countP_append, List.countP_singleton,
                        Bool.false_eq_true] using counted
  change responses control.execution = activations control.execution
  have final : responses control.execution + pending control = activations control.execution :=
    accounting trace
  have pendingZero : pending control = 0 := by
    simp only [pending, boundary, reduceCtorEq, ite_false]
  simpa only [pendingZero, Nat.add_zero] using final

end Interaction.ReactiveApplication
