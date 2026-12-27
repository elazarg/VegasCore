module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.GuessingGame.Blind
public import VegasExamples.GuessingGame.Calendar
public import VegasExamples.GuessingGame.Choices
public import VegasExamples.GuessingGame.Equilibrium
public import VegasExamples.GuessingGame.FirstBlock
public import VegasExamples.GuessingGame.Ledger
public import VegasExamples.GuessingGame.Nash
public import VegasExamples.GuessingGame.NoRisk
public import VegasExamples.GuessingGame.Plans
public import VegasExamples.GuessingGame.Program
public import VegasExamples.GuessingGame.Prompt
public import VegasExamples.GuessingGame.Results
public import VegasExamples.GuessingGame.Runs
public import VegasExamples.GuessingGame.Separation
public import VegasExamples.GuessingGame.Builder
public import VegasExamples.GuessingGame.Turns
public import VegasExamples.GuessingGame.Unread
public import VegasExamples.GuessingGame.Values

/-! # The guessing game

Two events run concurrently, and the builder leaves out a late packet with a small probability.
Every sequential equilibrium on the ledger publishes only right guesses, and its results are far
from those of every play of the program. If the probability is zero, some sequential equilibrium has
the results of the program.
-/
