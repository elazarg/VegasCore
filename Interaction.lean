module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Commitment
public import Interaction.Network
public import Interaction.Game
public import Interaction.Invariant
public import Interaction.Recall
public import Interaction.Packet
public import Interaction.Policy
public import Interaction.Menu
public import Interaction.Trace
public import Interaction.Alias
public import Interaction.Audit
public import Interaction.Equilibrium

/-! # Players, packets and a builder

A network on which players send packets, a builder that activates players and includes packets,
and a contract that handles what is included. Everything here holds for any contract. A folder
imports only folders above it in this list.

* `Interaction.Commitment`: commitments as an ideal object.
* `Interaction.Network`: the network.
* `Interaction.Game`: the game of the players and the builder.
* `Interaction.Invariant`: invariants of a run.
* `Interaction.Recall`: what a player remembers.
* `Interaction.Packet`: the life of a packet.
* `Interaction.Policy`: policies built from other policies.
* `Interaction.Menu`: finite sets of responses.
* `Interaction.Trace`: histories and runs.
* `Interaction.Alias`: responses with the same effect.
* `Interaction.Audit`: evidence from the traffic.
* `Interaction.Equilibrium`: equilibria of the game.
-/
