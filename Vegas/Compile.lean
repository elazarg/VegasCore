module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Lowering
public import Vegas.Compile.State
public import Vegas.Compile.Policy
public import Vegas.Compile.Decoding
public import Vegas.Compile.Correctness
public import Vegas.Compile.Point

/-! # The compiler

From a program to an event graph, and from the states of the graph back to the program. A folder
imports only folders above it in this list.

* `Vegas.Compile.Lowering`: instructions become events.
* `Vegas.Compile.State`: states and views.
* `Vegas.Compile.Policy`: policies in both directions.
* `Vegas.Compile.Decoding`: reading a state of the graph.
* `Vegas.Compile.Correctness`: the compiler is correct.
* `Vegas.Compile.Point`: points of a program.
-/
