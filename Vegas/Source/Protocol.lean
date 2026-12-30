module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Source.Protocol.State
public import Vegas.Source.Protocol.Basic
public import Vegas.Source.Protocol.Termination
public import Vegas.Source.Protocol.Evaluation
public import Vegas.Source.Protocol.BehavioralPolicy
public import Vegas.Source.Protocol.BehavioralEvaluation
public import Vegas.Source.Protocol.ObservationRecall
public import Vegas.Source.Protocol.VariableLookup
public import Vegas.Source.Protocol.Setup
public import Vegas.Source.Protocol.SetupEvaluation
public import Vegas.Source.Protocol.SetupRecall
public import Vegas.Source.Protocol.SetupBehavioral
public import Vegas.Source.Protocol.StateKernel
public import Vegas.Source.Protocol.PrefixState
public import Vegas.Source.Protocol.ChoiceFiniteness
public import Vegas.Source.Protocol.Disqualification
public import Vegas.Source.Protocol.PublicState

/-! # The program as a protocol

The game in which players can fail: its states, what players see and remember, and its agreement
with the execution of the program.
-/
