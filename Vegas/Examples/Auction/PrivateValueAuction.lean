module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Examples.Auction.CommitRevealAuction
public import Vegas.Source.InitialState
public import Vegas.Compile.EventGraphLayout

@[expose] public section

/-! # An auction with persistent private valuations

The prior supplies two ordinary integer valuations. The only protocol events
bind and reveal bids. Reporting strategies can depend on the owner's valuation;
utilities read the retained true valuations jointly with the public result.
-/

noncomputable section

namespace Vegas.Examples.PrivateValueAuction

open SourceProgram GameTheory GameTheory.Math.Probability
open CommitRevealAuction (Player)

def context : SourceCtx Player simpleExpr :=
  [(4, .privateInput .alice .int), (5, .privateInput .bob .int)]

def acceptGuard {Γ : SourceCtx Player simpleExpr} (who : Player) (name : VarId) :
    SourceGuard simpleExpr Γ who name .int where
  schema := []
  schemaNames := by decide
  subjectFresh := by simp
  code := .constBool true
  reads := fun h => nomatch h

/-- Only bids are committed and revealed; valuations have no publication sites. -/
def program : SourceProgram Player simpleExpr context ∅ :=
  .commit 0 .alice (by decide) (acceptGuard .alice 0) <|
  .commit 1 .bob (by decide) (acceptGuard .bob 1) <|
  .reveal 2 .alice 0 (by decide) (.there .here) (by decide) <|
  .reveal 3 .bob 1 (by decide) (.there .here) (by decide) <|
  .ret []

def initial (values : Player → Int) : State simpleExpr context :=
  Env.cons (values .alice) (Env.cons (values .bob) (Env.empty (CellVal simpleExpr)))

end Vegas.Examples.PrivateValueAuction
