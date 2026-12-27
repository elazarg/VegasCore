module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.OddsEvens.ClientAdmissibility
public import Vegas.Examples.OddsEvens.ClientExecution
public import Vegas.Examples.OddsEvens.ClientInput
public import Vegas.Examples.OddsEvens.ClientOpening
public import Vegas.Examples.OddsEvens.ClientOutput
public import Vegas.Examples.OddsEvens.ClientPosterior
public import Vegas.Examples.OddsEvens.ClientRecall
public import Vegas.Examples.OddsEvens.CommitmentObservation
public import Vegas.Examples.OddsEvens.CommitmentPayoff
public import Vegas.Examples.OddsEvens.ConcurrentGraph
public import Vegas.Examples.OddsEvens.ConcurrentLedger
public import Vegas.Examples.OddsEvens.Equilibrium
public import Vegas.Examples.OddsEvens.ExecutableClient
public import Vegas.Examples.OddsEvens.FairDecode
public import Vegas.Examples.OddsEvens.FairDistribution
public import Vegas.Examples.OddsEvens.FairProfile
public import Vegas.Examples.OddsEvens.FairSequential
public import Vegas.Examples.OddsEvens.FairValue
public import Vegas.Examples.OddsEvens.FirstActivation
public import Vegas.Examples.OddsEvens.FirstInclusion
public import Vegas.Examples.OddsEvens.FullSource
public import Vegas.Examples.OddsEvens.HonestCommitment
public import Vegas.Examples.OddsEvens.LedgerClient
public import Vegas.Examples.OddsEvens.LedgerValue
public import Vegas.Examples.OddsEvens.OnPathPosterior
public import Vegas.Examples.OddsEvens.RawEquilibrium
public import Vegas.Examples.OddsEvens.ReadyCommitment
public import Vegas.Examples.OddsEvens.Rounds
public import Vegas.Examples.OddsEvens.Security
public import Vegas.Examples.OddsEvens.Ledger
public import Vegas.Examples.OddsEvens.SettlementSelection
public import Vegas.Examples.OddsEvens.Setup
public import Vegas.Examples.OddsEvens.SilentDefault
public import Vegas.Examples.OddsEvens.TimedDelivery
public import Vegas.Examples.OddsEvens.Unaudited
public import Vegas.Examples.OddsEvens.UnauditedNash
public import Vegas.Examples.OddsEvens.ZeroDeposit

/-! # Odds and evens

Two players commit to a bit each and then open it. Even is paid more if the bits agree, and Odd if
they differ. The example runs in program order on the raw ledger and with concurrent events, and
it has an executable client.
-/
