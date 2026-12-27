module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Contract
public import Vegas.Ledger.Execution
public import Vegas.Ledger.Builder
public import Vegas.Ledger.Response
public import Vegas.Ledger.Menu
public import Vegas.Ledger.Roster
public import Vegas.Ledger.Periodic
public import Vegas.Ledger.Outcome
public import Vegas.Ledger.Client
public import Vegas.Ledger.Event
public import Vegas.Ledger.Audit
public import Vegas.Ledger.View
public import Vegas.Ledger.ProgramOrder
public import Vegas.Ledger.Concurrent

/-! # The ledger

The contract of a compiled event graph, the network and the builder it runs under, and the clients
that play on it. Everything here holds for any event graph. A folder imports only folders above it
in this list.

* `Vegas.Ledger.Contract`: the contract.
* `Vegas.Ledger.Execution`: runs of the contract over the network.
* `Vegas.Ledger.Builder`: conditions on the builder.
* `Vegas.Ledger.Response`: what a player sends for a choice.
* `Vegas.Ledger.Menu`: finite sets of packets.
* `Vegas.Ledger.Roster`: builders that follow a roster.
* `Vegas.Ledger.Periodic`: a periodic builder for two players.
* `Vegas.Ledger.Outcome`: the outcome of the rest of the program.
* `Vegas.Ledger.Client`: clients of the ledger.
* `Vegas.Ledger.Event`: one event on the ledger.
* `Vegas.Ledger.Audit`: the audit of signed packets.
* `Vegas.Ledger.View`: what a player sees.
* `Vegas.Ledger.ProgramOrder`: events in program order.
* `Vegas.Ledger.Concurrent`: events that run concurrently.
-/
