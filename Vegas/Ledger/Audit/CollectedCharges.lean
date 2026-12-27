module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import Vegas.Ledger.Audit.SettledVerdict
public import Interaction.Audit.TrafficState
public import GameTheoryExtensions.Analysis.Protocol.Enforcement.TerminalAudit

@[expose] public section

/-! # Collected charges for signed-traffic protocol violations

The audit judges authentic signed traffic against the settled
contract record. Omission and failed publication are source-game outcomes;
they retain their declared payoffs and carry no additional audit charge.
-/

noncomputable section

namespace Vegas.Ledger

open Interaction GameTheory.Math.Probability GameTheory.Enforcement

variable {Player : Type} [DecidableEq Player]
  {L : IExpr} [IExpr.ResultTypes L] {graph : Vegas.EventGraph Player L}

/-- The contract's settled record at an execution: its public view and the
receipts of every inclusion. -/
def settledRecord (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (execution : (reactiveApplication deadlines leaks).Execution) : SettledRecord graph :=
  ⟨execution.application.publicView, execution.receipts⟩

/-- The actual traffic history and the settled record. No private value,
player response representation or unsampled absence is used. -/
def auditObservation (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (state : (reactiveApplication deadlines leaks).ProtocolState) :=
  ((reactiveApplication deadlines leaks).stateTraffic state,
    state.map fun control => settledRecord deadlines leaks control.execution)

/-- One collected verdict, with arbitrary correlation between players and
arbitrary sampling inside the supplied authentic traffic audit, which may read
the settled record. Before initialization nothing is collected. -/
def settledAudit (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (trafficAudit : SettledRecord graph →
      List (reactiveApplication deadlines leaks).TrafficRecord → PMF (Player → Bool))
    (observed : List (reactiveApplication deadlines leaks).TrafficRecord ×
      Option (SettledRecord graph)) :
    PMF (Player → Bool) :=
  match observed.2 with
  | none => PMF.pure fun _ => false
  | some record => trafficAudit record observed.1

/-- Collection is exactly the supplied signed-traffic verdict probability.
Public source disqualifications introduce no additional audit charge. -/
theorem settledAudit_charge (deadlines : EventDeadlines graph)
    (leaks : MessageNetwork.LeakRule Player (EnvelopeContent graph))
    (trafficAudit : SettledRecord graph →
      List (reactiveApplication deadlines leaks).TrafficRecord → PMF (Player → Bool))
    (control : (reactiveApplication deadlines leaks).Control) (who : Player) :
    TerminalAudit.charge (auditObservation deadlines leaks)
        (settledAudit deadlines leaks trafficAudit) (some control) who =
      ((((trafficAudit (settledRecord deadlines leaks control.execution)
        ((reactiveApplication deadlines leaks).executionTraffic control.execution)).map
          (fun verdict => verdict who)) true).toReal) := rfl

end Vegas.Ledger
