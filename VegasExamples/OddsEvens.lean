module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OddsEvens.ClientAdmissibility
public import VegasExamples.OddsEvens.ClientExecution
public import VegasExamples.OddsEvens.ClientInput
public import VegasExamples.OddsEvens.ClientOpening
public import VegasExamples.OddsEvens.ClientOutput
public import VegasExamples.OddsEvens.ClientPosterior
public import VegasExamples.OddsEvens.ClientRecall
public import VegasExamples.OddsEvens.CommitmentObservation
public import VegasExamples.OddsEvens.CommitmentPayoff
public import VegasExamples.OddsEvens.ConcurrentGraph
public import VegasExamples.OddsEvens.ConcurrentLedger
public import VegasExamples.OddsEvens.Equilibrium
public import VegasExamples.OddsEvens.ExecutableClient
public import VegasExamples.OddsEvens.FairDecode
public import VegasExamples.OddsEvens.FairDistribution
public import VegasExamples.OddsEvens.FairProfile
public import VegasExamples.OddsEvens.FairSequential
public import VegasExamples.OddsEvens.FairValue
public import VegasExamples.OddsEvens.FirstActivation
public import VegasExamples.OddsEvens.FirstInclusion
public import VegasExamples.OddsEvens.FullSource
public import VegasExamples.OddsEvens.HonestCommitment
public import VegasExamples.OddsEvens.LedgerClient
public import VegasExamples.OddsEvens.LedgerValue
public import VegasExamples.OddsEvens.OnPathPosterior
public import VegasExamples.OddsEvens.RawEquilibrium
public import VegasExamples.OddsEvens.ReadyCommitment
public import VegasExamples.OddsEvens.Rounds
public import VegasExamples.OddsEvens.Security
public import VegasExamples.OddsEvens.Ledger
public import VegasExamples.OddsEvens.SettlementSelection
public import VegasExamples.OddsEvens.Setup
public import VegasExamples.OddsEvens.SilentPlay
public import VegasExamples.OddsEvens.TimedDelivery
public import VegasExamples.OddsEvens.Unaudited
public import VegasExamples.OddsEvens.UnauditedNash
public import VegasExamples.OddsEvens.ZeroDeposit

/-! # Odds and evens

Two players commit to a bit each and then open it. Even is paid more if the bits agree, and Odd if
they differ. The example runs in program order on the raw ledger and with concurrent events, and
it has an executable client.
-/
