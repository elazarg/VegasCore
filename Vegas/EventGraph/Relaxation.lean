module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.EventGraph.Relaxation.Barriers
public import Vegas.EventGraph.Relaxation.BarrierInformation
public import Vegas.EventGraph.Relaxation.Reveal
public import Vegas.EventGraph.Relaxation.Sequential
public import Vegas.EventGraph.Relaxation.Choice
public import Vegas.EventGraph.Relaxation.Rounds
public import Vegas.EventGraph.Relaxation.Intervals
public import Vegas.EventGraph.Relaxation.RevealScheduling
public import Vegas.EventGraph.Relaxation.FootprintIndependence
public import Vegas.EventGraph.Relaxation.SolitaryEvent

/-! # Fewer dependencies

Which dependencies of the program order may be dropped, and the runs of commitments and of reveals
that can then be concurrent.
-/
