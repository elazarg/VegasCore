module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Structure
public import Vegas.EventGraph.Execution
public import Vegas.EventGraph.Information
public import Vegas.EventGraph.Scheduler
public import Vegas.EventGraph.Relaxation
public import Vegas.EventGraph.Canonical
public import Vegas.EventGraph.Failure
public import Vegas.EventGraph.Prefix

/-! # Event graphs

A graph of events with dependencies, played by the owners of the events under a public scheduler
that picks the next ready event. A folder imports only folders above it in this list.

* `Vegas.EventGraph.Structure`: events and dependencies.
* `Vegas.EventGraph.Execution`: configurations and steps.
* `Vegas.EventGraph.Information`: what a player sees.
* `Vegas.EventGraph.Scheduler`: runs under a public scheduler.
* `Vegas.EventGraph.Relaxation`: fewer dependencies.
* `Vegas.EventGraph.Canonical`: runs in program order.
* `Vegas.EventGraph.Failure`: omitting and withholding.
* `Vegas.EventGraph.Prefix`: policies that see an earlier prefix.
-/
