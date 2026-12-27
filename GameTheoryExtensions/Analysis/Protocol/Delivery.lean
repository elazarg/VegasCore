module

/- Copyright (c) 2026 VegasCore contributors. Released under the MIT license (see LICENSE). -/

public import GameTheoryExtensions.Analysis.Protocol.Delivery.Basic
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Beliefs
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Client
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Consistency
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Decision
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Deviation
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Equilibrium
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Outline
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Preservation
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Reach
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Results
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Trembles
public import GameTheoryExtensions.Analysis.Protocol.Delivery.Values

/-! # Games played through a delivery process

* `Delivery.Decision`: sending now or keeping silent, for a player that may omit its choice
* `Delivery.Outline`: what matters of a history of the program
* `Delivery.Basic`: delivered games, their laws, and one step of play
* `Delivery.Beliefs`: the probability of a place factors
* `Delivery.Values`: what a place and a choice are worth
* `Delivery.Trembles`: play with small mistakes
* `Delivery.Consistency`: the limit belief at a turn is a product
* `Delivery.Equilibrium`: no choice at a turn is a gain
* `Delivery.Preservation`: sequential equilibria survive delivery
* `Delivery.Results`: the results are those of the program
* `Delivery.Reach`: every history of the program is played
* `Delivery.Client`: the profiles that follow the rules, as clients with holes
* `Delivery.Deviation`: Nash equilibria of clients do not depend on how the holes are filled
-/
