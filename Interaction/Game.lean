module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Interaction.Game.Application
public import Interaction.Game.EnvironmentStep
public import Interaction.Game.Protocol
public import Interaction.Game.Policy
public import Interaction.Game.Evaluation
public import Interaction.Game.Rounds
public import Interaction.Game.PendingProcessing
public import Interaction.Game.RationalExecution

/-! # The game of the players and the builder

One activation lets a player send at most one packet. The folder defines the game, its policies
and its runs by rounds of the builder.
-/
