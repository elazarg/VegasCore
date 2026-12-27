"""Construct the finite equilibrium and fidelity formulas from tabulated history products."""

from math import prod

import sympy as sp

from .cad import System, conjunction, forced_rationals, ration, relation, root_constraint
from .fidelity import add_client_fidelity


def lookup(items, index):
    if type(index) is not int or not 0 <= index < len(items):
        raise ValueError(f"invalid finite index {index!r} for table of size {len(items)}")
    return items[index]


def from_cumulative(cuts):
    points = [sp.S.Zero, *cuts, sp.S.One]
    return [hi - lo for lo, hi in zip(points, points[1:])]


class Game:
    def __init__(self, data, system, constants):
        self.constants = constants
        self.rows = data["rows"]
        self.reach = data["reach"]
        self.runs = data["runs"]
        self.payoffs = data["payoffs"]
        n = len(self.reach)
        if not n or len(self.runs) != n or any(len(u) != n for u in self.payoffs):
            raise ValueError("run and payoff tables must cover every history")
        for edges in self.runs:
            seen = set()
            for end, _ in edges:
                lookup(self.reach, end)
                if end in seen:
                    raise ValueError("duplicate continuation endpoint")
                seen.add(end)
        self.cuts, self.actions, self.beliefs = [], [], []
        self.equilibrium = data["equilibrium"]
        common_posteriors = {}
        for row in self.rows:
            lookup(self.payoffs, row["player"])
            histories = row["histories"]
            if row["choices"] < 1 or not histories or len(set(histories)) != len(histories):
                raise ValueError("each row needs choices and a nonempty history fiber")
            for h in histories:
                lookup(self.reach, h)
            cuts = [system.variable(system.free) for _ in range(row["choices"] - 1)]
            self.cuts.append(cuts)
            self.actions.append(from_cumulative(cuts))
            key = tuple(histories)
            if self.equilibrium and key in common_posteriors:
                self.beliefs.append(common_posteriors[key])
            else:
                beliefs = from_cumulative([system.variable(system.free) for _ in histories[1:]])
                common_posteriors[key] = beliefs
                self.beliefs.append(beliefs)
        for row in self.actions + self.beliefs:
            system.conditions.extend(relation(0, "<=", v) for v in row)
        self.completeness(system)
        if self.equilibrium:
            self.consistency(system)
            self.rationality(system)

    def monomial(self, factors, rows):
        def atom(f):
            if len(f) == 2 and f[0] == "c":
                return lookup(self.constants, f[1])
            if len(f) == 3 and f[0] == "a":
                return lookup(lookup(rows, f[1]), f[2])
            raise ValueError(f"unknown history factor {f!r}")
        return prod((atom(f) for f in factors), start=sp.S.One)

    def scalar(self, term):
        if isinstance(term, list) and len(term) == 2 and term[0] == "c":
            return lookup(self.constants, term[1])
        return ration(term)

    def run(self, start, final, rows):
        lookup(self.reach, final)
        for end, factors in lookup(self.runs, start):
            if end == final:
                return self.monomial(factors, rows)
        return sp.S.Zero

    def completeness(self, system):
        """The continuations listed for a history have mass one, whatever the players do."""
        cuts = [x for row in self.cuts for x in row]
        for start, edges in enumerate(self.runs):
            excess = sum(self.monomial(factors, self.actions) for _, factors in edges) - 1
            for coefficient in sp.Poly(excess, *cuts).coeffs() if cuts else [sp.expand(excess)]:
                balanced = relation(coefficient, "=", 0)
                if balanced is sp.false:
                    raise ValueError(f"the continuations of history {start} do not have mass one")
                system.conditions.append(balanced)

    def consistency(self, system):
        fibers = [(row["histories"], y) for row, y in zip(self.rows, self.beliefs)
                  if len(y) > 1]
        if not fibers:
            return
        eps = system.variable(system.universal)
        trial = []
        conditions = []
        for actual in self.actions:
            row = from_cumulative([system.variable(system.witness) for _ in actual[1:]])
            trial.append(row)
            for v, base in zip(row, actual):
                conditions.extend((relation(0, "<", v), relation(v - base, "<", eps),
                                   relation(base - v, "<", eps)))
        for histories, posterior in fibers:
            atoms = [self.monomial(self.reach[h], trial) for h in histories]
            mass = sum(atoms)
            conditions.append(relation(0, "<", mass))
            for atom, y in zip(atoms, posterior):
                # The trial Bayes coordinate equals atom / mass. Clearing
                # this positive denominator removes one quantified real per atom.
                conditions.extend((relation(atom - y * mass, "<", eps * mass),
                                   relation(y * mass - atom, "<", eps * mass)))
        system.conditions.append(sp.Or(relation(eps, "<=", 0), conjunction(conditions)))

    def rationality(self, system):
        for player, payoff in enumerate(self.payoffs):
            alternate = list(self.actions)
            domain = []
            for r, row in enumerate(self.rows):
                if row["player"] == player:
                    alternate[r] = from_cumulative(
                        [system.variable(system.universal) for _ in self.cuts[r]])
                    domain.extend(relation(0, "<=", x) for x in alternate[r])
            for row, belief in zip(self.rows, self.beliefs):
                if row["player"] != player:
                    continue

                def score(actions):
                    return sum(y * sum(self.monomial(factors, actions) * self.scalar(payoff[end])
                                       for end, factors in self.runs[start])
                               for start, y in zip(row["histories"], belief))

                optimal = relation(score(alternate), "<=", score(self.actions))
                if optimal is not sp.true:
                    system.conditions.append(sp.Implies(conjunction(domain), optimal))


def compile_tables(data, executable="qepcad", timeout=None, *, rational_witness=False):
    system = System()
    constants = []
    for value in data["constants"]:
        if isinstance(value, dict):
            if rational_witness:
                raise ValueError("rational witnesses require rational input constants")
            x = system.variable(system.free)
            system.conditions.append(root_constraint(x, value))
            constants.append(x)
        else:
            constants.append(ration(value))
    games = [Game(g, system, constants) for g in data["games"]]

    def term(expr):
        if not isinstance(expr, list):
            return ration(expr)
        op, *args = expr
        if op == "+":
            return sum(map(term, args), sp.S.Zero)
        if op == "*":
            return prod(map(term, args), start=sp.S.One)
        if op == "c" and len(args) == 1:
            return lookup(constants, args[0])
        if len(args) != 3:
            raise ValueError(f"invalid fidelity term {expr!r}")
        g = lookup(games, args[0])
        u, v = args[1:]
        if op in ("action", "belief"):
            return lookup(lookup(g.actions if op == "action" else g.beliefs, u), v)
        if op == "run":
            return g.run(u, v, g.actions)
        raise ValueError(f"unknown fidelity operation {op!r}")

    if "fidelity" in data:
        add_client_fidelity(system, games, data["fidelity"])
    for left, right in data.get("equalities", []):
        system.conditions.append(relation(term(left), "=", term(right)))
    if "clients" in data:
        clients = data["clients"]
    else:
        raw = data["fidelity"]["raw"]
        clients = [[raw, r] for r in range(len(lookup(games, raw).rows))]
    requested = [lookup(lookup(games, g).cuts, r) for g, r in clients]
    pinned, sampled = [], {}
    coordinates = [x for row in requested for x in row]
    if rational_witness:
        coordinates.extend(system.free)
    forced = forced_rationals(conjunction(system.conditions), set(system.free))
    for x in dict.fromkeys(coordinates):
        cut = str(forced[x]) if x in forced else system.sample(x, pinned, executable, timeout)
        pinned.append(root_constraint(x, cut))
        sampled[x] = cut
    # Check the complete selected tuple, including deterministic-only requests.
    dummy = system.variable(system.free)
    system.conditions.append(relation(dummy, "=", 0))
    system.sample(dummy, pinned, executable, timeout)
    selected = [[sampled[x] for x in row] for row in requested]
    if not rational_witness:
        return selected
    from .witness import game_witness, rational_sample
    assignment = {v: rational_sample(cut) for v, cut in sampled.items()}
    return {"clients": selected, "games": [
        game_witness(game, spec, assignment, executable, timeout)
        for game, spec in zip(games, data["games"])
    ]}
