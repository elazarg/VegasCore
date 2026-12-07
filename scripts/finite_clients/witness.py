"""Find common monomial trembles for rational action and posterior rows."""


import sympy as sp

from .cad import System, ration, relation


def rational_sample(sample):
    if isinstance(sample, dict):
        raise ValueError("the selected witness coordinate is algebraic but not encoded as a rational")
    return ration(sample)


def game_witness(game, data, assignment, executable, timeout):
    actions = [[p.xreplace(assignment) for p in row] for row in game.actions]
    beliefs = [[p.xreplace(assignment) for p in row] for row in game.beliefs]
    rows = [{"action": list(map(str, a)), "belief": list(map(str, b))}
            for a, b in zip(actions, beliefs)]
    if not game.equilibrium:
        return rows

    orders = data.get("trembleOrders", [[int(p == 0) for p in row] for row in actions])
    if len(orders) != len(actions):
        raise ValueError("trembleOrders must cover all decision rows")
    rates = System()
    weights = []
    for probs, exponents in zip(actions, orders):
        if len(probs) != len(exponents) or any(type(k) is not int or k < 0 or
                (k == 0) != (p > 0) for k, p in zip(exponents, probs)):
            raise ValueError("tremble orders must be natural and vanish exactly on positive actions")
        weights.append([p if p else rates.variable(rates.free) for p in probs])

    rates.conditions.extend(relation(0, "<", w) for w in rates.free)
    for r, row in enumerate(game.rows):
        terms = []
        for history in row["histories"]:
            path = game.reach[history]
            degree = sum(orders[f[1]][f[2]] for f in path if f[0] == "a")
            coefficient = game.monomial(path, weights)
            terms.append((degree, coefficient))
        minimum = min(k for k, _ in terms)
        leading = [c if k == minimum else sp.S.Zero for k, c in terms]
        mass = sum(leading)
        rates.conditions.append(relation(0, "<", mass))
        rates.conditions.extend(relation(b * mass, "=", c) for b, c in zip(beliefs[r], leading))
        rows[r].update(order=orders[r], minimum=minimum)

    fixed = {v: sp.S.One for v in rates.free}
    if not all(c.xreplace(fixed) is sp.true for c in rates.conditions):
        pinned = []
        try:
            for v in rates.free:
                fixed[v] = rational_sample(rates.sample(v, pinned, executable, timeout))
                pinned.append(relation(v, "=", fixed[v]))
        except ValueError as err:
            raise ValueError(f"could not certify these selected rows with the supplied orders: {err}") from err
        if not all(c.xreplace(fixed) is sp.true for c in rates.conditions):
            raise ValueError("selected tremble weights fail the finite posterior equations")
    for row, w in zip(rows, weights):
        row["weight"] = [str(x.xreplace(fixed)) for x in w]
    return rows
