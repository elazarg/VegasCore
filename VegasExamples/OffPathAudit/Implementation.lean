module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import VegasExamples.OffPathAudit.Equilibrium
public import Vegas.Game.Client.Implementation

@[expose] public section

/-! # Faithful implementation and rational rows on the funded ledger -/

noncomputable section

namespace Vegas.Examples.OffPathAudit

open Interaction GameTheory

/-- The funded ledger faithfully implements the exhibited abstract assessment.
Rational menu rows cannot represent any faithful implementation of that law. -/
theorem faithful_implementation_without_rational_rows :
    let law := (setup.abstractImplementationProblem (fun _ => ()) (fun _ _ => 0)
      (fun _ => 0)).observe assessment
    let problem := auditedSpec.game.implementationProblem
    let faithful := auditedSpec.game.AssessmentFaithful assessment
    problem.Implements law faithful ∧
      ¬ problem.Implements law (fun candidate => faithful candidate ∧
        ∃ rows : ∀ i, RationalMenuPolicy raw i,
          (fun i => (rows i).behavioral (initialDistribution setup) horizon builder) =
            candidate.strategy) := by
  dsimp only
  constructor
  · exact (auditedSpec.implements_iff_nonempty_compilation assessment).mpr ledger_equilibrium_exists
  · intro represented
    obtain ⟨compiled, rows⟩ := (auditedSpec.implements_with_iff assessment _).mp represented
    exact no_rational_completion compiled rows

end Vegas.Examples.OffPathAudit
