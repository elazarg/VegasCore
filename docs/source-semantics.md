# Source semantics

[Source programs](../Vegas/Source/Language/Basic.lean) are finite typed descriptions of
public sampling, owner-private commitment, guarded reveal and return. The
initial state can contain public data and persistent owner-private inputs drawn
from a joint initial law. Owners and instruction order are fixed by the
program; the language has no branching or loops.

The tower is abstract game -> game with disqualification -> dependency graph -> ledger model.
Each level has one executor. The abstract game restricts the source menus;
source, graph and ledger execution share the same absorbing disqualifications.
[Compiler correctness](compiler-correctness.md) describes the lower levels.

## Execution

[Semantics](../Vegas/Source/Language/Semantics.lean) defines the recursive evaluator
`SourceProgram.runFrom` over `Config`. The source protocol uses the same sample,
binding and revelation successors. Execution returns the complete terminal
configuration, including typed variables, guard metadata, revelations, actual own
actions and the record of disqualifications.

A binding decision is `Option (PublicationResult payload)`:

- `none` omits the binding and publicly disqualifies its owner immediately.
- `some (.success value)` accepts an ordinary opaque binding.
- `some .failure` accepts an opaque but unopenable binding. Its owner remains
  active until public opening fails, unless another disqualification occurs.

Equal hidden failed variables therefore need not imply equal public status.
At a reveal, withholding, an unopenable binding or guard rejection produces
public failure and disqualifies the owner. Every later instruction owned by that
player completes automatically with failure. It queries no policy activation and
adds no invented own action. Other players and public samples continue.
Automatic openings still resolve their binding and retain guard bookkeeping.

A guard is a list of clauses, which read permitted public data and their author's
commitments. Each clause is checked at the reveal that publishes the last of its
inputs, and a failed input discharges only the clauses that read it.

## What players observe

[Disqualifications](../Vegas/Foundation/Disqualifications.lean) is the authoritative
public record. Every completed instruction contributes an entry, newest first:
a newly disqualified player or `none`. `Vegas.SourceProgram.Config.disqualified` is
derived from this record. An empty set of disqualified players does not imply an empty record.
The initialized record is empty regardless of hidden input binding values.

Views retain this entire public record and actual own actions. Players can
observe when a disqualification happened, even when two histories have the same final
failed variables and set of disqualified players. [ObservationRecall](../Vegas/Source/Protocol/ObservationRecall.lean)
reconstructs earlier views by removing the last variable, its public entry and,
only when the player was active, its own action.
[Protocol/SetupRecall](../Vegas/Source/Protocol/SetupRecall.lean) proves perfect
and decision recall. Active-only activations impose no restriction on an active
player's action law and avoid arbitrary inactive responses.

[Protocol/BehavioralPolicy](../Vegas/Source/Protocol/BehavioralPolicy.lean) and
[Protocol/SetupBehavioral](../Vegas/Source/Protocol/SetupBehavioral.lean) identify
source policies with legal protocol policies and their continuation laws.
[Metadata](../Vegas/Source/Language/Metadata.lean) reconstructs syntax-determined guard
registries and revelations on actual supported terminal configurations.

## Policy transformations

[AttemptBehavioral](../Vegas/Source/Choice/AttemptBehavioral.lean) suppresses
openings that are unopenable or whose retained guards reject publication. This
preserves the joint law of typed state and the record of disqualifications for arbitrary profiles
and initial laws. Private intention lists can differ, so the transformation
does not assert full configuration equality. Authentic openings remain legal
even when a guard rejects them.

[BindingNormalization](../Vegas/Source/Choice/BindingNormalization.lean) replaces
accepted unusable bindings with values and withholds their openings, while
retaining public omission and its exact public outcome law.
[ValueBinding](../Vegas/Source/Choice/ValueBinding.lean) excludes accepted unusability
without excluding omission. [Honest](../Vegas/Source/Abstract/Honest.lean) instead
requires successful admission at every active binding and an attempt at every
active reveal. [Abstract/Play](../Vegas/Source/Abstract/Play.lean) proves that
abstract play has successful variables and no disqualifications.

## Utility

[Utility](../Vegas/Source/Language/Utility.lean) reads disqualification membership. A
disqualified player receives its declared disqualification utility; surviving players can value
all typed variables and the complete public history. Failed-reveal counts are
diagnostics of publication variables, not the controller. Optional count-penalty
results use the same execution with another payoff rule. Executable transfers
and an external valuation are separate utility components, so disqualification transfer and
total disqualification utility are distinct when a valuation is present.
