module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.ClientRepresentability
meta import Vegas.Foundation.RationalSampling
meta import Vegas.Examples.ClientRepresentability

@[expose] public section

/-! # Exact executable activations on current and recalled pending observations -/

namespace VegasTests.RationalClient

open Interaction Vegas

noncomputable abbrev app : ReactiveApplication Unit where
  State := Unit
  Payload := Bool
  Submission := Bool
  EnvironmentCommand := Empty
  LocalObservation := Unit
  PublicObservation := Unit
  packet _ _ _ := id
  submit state _ _ := state
  handle state _ := some state
  environment _ cmd := nomatch cmd
  observePlayer _ _ := ()
  observePublic _ := ()
  observePending _ _ := PMF.pure ∅

private def silent : app.Action := ⟨none⟩
private def send : app.Action := ⟨some true⟩

open Classical in
private noncomputable def menu : app.ResponseMenu where
  actions _ _ _ := {silent, send}
  nonempty _ _ _ := ⟨send, by simp⟩

private def policy : RationalMenuPolicy menu () := fun past view =>
  let yes := (⟨send, by simp [menu]⟩ : {a // a ∈ menu.actions () past view})
  let no := (⟨silent, by simp [menu]⟩ : {a // a ∈ menu.actions () past view})
  if !view.messages.leaked.isEmpty || past.any (fun e => !e.beforeView.messages.leaked.isEmpty)
  then RationalDistribution.pure yes
  else ⟨[(yes, 0), (no, 1/2), (yes, 1/3), (yes, 1/6)], by norm_num⟩

private def seen : app.PlayerView := ⟨⟨[⟨((), 0), true⟩], []⟩, (), []⟩
private def clear : app.PlayerView := ⟨⟨[], []⟩, (), []⟩
private def past : List app.PlayerEntry := [⟨seen, silent, none⟩]

private def responses (sampler : RationalDistribution.Sampler app.Action) :=
  (List.finRange sampler.bound).map fun t => (sampler.sample t).transmission

private def ordinaryResponses (history : List app.PlayerEntry) (view : app.PlayerView) :=
  responses (policy.compile history view)

private def ledgerResponses (history : List app.PlayerEntry) (view : app.PlayerView) :=
  responses (policy.compileLedger history view)

#guard ordinaryResponses [] seen == [some true]
#guard ordinaryResponses past clear == [some true]
#guard ordinaryResponses [] clear == [none, none, none, some true, some true, some true]
#guard ledgerResponses past seen == ordinaryResponses [] clear

private def readSourceBias := BinarySampling.read Examples.ClientRepresentability.belowBias 0 1

#guard readSourceBias [true] == some false
#guard readSourceBias [false, false] == some true
#guard readSourceBias [false, true] == none

end VegasTests.RationalClient
