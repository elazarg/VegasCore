module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Game.Program
public import Vegas.Game.RecordForm
public import Vegas.Game.Graph
public import Vegas.Game.Ledger
public import Vegas.Game.Replay
public import Vegas.Game.OnePacket
public import Vegas.Game.Client
public import Vegas.Game.Nash
public import Vegas.Game.Concurrent

/-! # Games

The games of a program, of its event graph and of the ledger, and which equilibria each step
keeps. A folder imports only folders above it in this list.

* `Vegas.Game.Program`: the game of a program.
* `Vegas.Game.RecordForm`: games in record form.
* `Vegas.Game.Graph`: the game of an event graph.
* `Vegas.Game.Ledger`: a compiled program on the ledger.
* `Vegas.Game.Replay`: the program point behind a history of the ledger.
* `Vegas.Game.OnePacket`: the one-packet game.
* `Vegas.Game.Client`: clients as compiled strategies.
* `Vegas.Game.Nash`: Nash equilibria on the ledger.
* `Vegas.Game.Concurrent`: Nash equilibria with concurrent events.
-/
