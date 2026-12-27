module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Compile.Correctness.Distribution
public import Vegas.Compile.Correctness.Canonical
public import Vegas.Compile.Correctness.PolicyAlignment
public import Vegas.Compile.Correctness.Scheduling
public import Vegas.Compile.Correctness.Deviation
public import Vegas.Compile.Correctness.PrescribedProfile

/-! # The compiler is correct

Program and graph have the same law of results, under every public scheduler and also when players
deviate.
-/
