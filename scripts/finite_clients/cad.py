"""Project feasible cumulative probabilities one at a time with QEPCAD B."""

import re
import subprocess
from fractions import Fraction

import sympy as sp


def ration(value):
    if type(value) not in (int, str):
        raise ValueError("use integers or exact rational strings for scalars")
    return sp.Rational(str(Fraction(value)))


def root_constraint(x, cut):
    if not isinstance(cut, dict):
        return relation(x, "=", ration(cut))
    coeffs = [ration(v) for v in cut["coefficients"]]
    lo, hi = ration(cut["lower"]), ration(cut["upper"])
    t = sp.Symbol("t")
    poly = sp.Poly.from_list(list(reversed(coeffs)), t)
    if not (lo < hi and poly.eval(lo) * poly.eval(hi) < 0
            and poly.count_roots(lo, hi) == 1):
        raise ValueError("expected a sign-changing interval isolating one root")
    return conjunction([relation(poly.as_expr().subs(t, x), "=", 0),
                        relation(lo, "<", x), relation(x, "<", hi)])


def conjunction(parts):
    return sp.And(*parts)


def relation(left, op, right):
    return {"=": sp.Eq, "<": sp.Lt, "<=": sp.Le}[op](sp.expand(left - right), 0)


def render(condition):
    if condition is sp.true:
        return "0 = 0"
    if condition is sp.false:
        return "1 = 0"
    if condition.func in (sp.And, sp.Or, sp.Implies):
        joiner = {sp.And: " /\\ ", sp.Or: " \\/ ", sp.Implies: " ==> "}[condition.func]
        return "[ " + joiner.join(render(part) for part in condition.args) + " ]"
    if condition.func is sp.Not:
        return "[ ~ " + render(condition.args[0]) + " ]"
    op = {sp.Eq: "=", sp.Lt: "<", sp.Le: "<=", sp.Ge: ">=", sp.Gt: ">",
          sp.Ne: "/="}[condition.func]
    expr = sp.expand(condition.lhs - condition.rhs)
    variables = sorted(expr.free_symbols, key=str)
    poly = sp.Poly(expr, *variables, domain=sp.QQ).clear_denoms()[1].as_expr()
    return f"{str(poly).replace('**', '^').replace('*', ' ')} {op} 0"


def forced_rationals(condition, candidates):
    """Propagate exact one-variable linear equations and coincident rational bounds."""
    fixed = {}
    while True:
        lower, upper = {}, {}
        for part in sp.And.make_args(condition.xreplace(fixed)):
            if part.func not in (sp.Eq, sp.Le, sp.Ge) or len(part.free_symbols) != 1:
                continue
            v, = part.free_symbols
            if v not in candidates:
                continue
            poly = sp.Poly(part.lhs - part.rhs, v)
            if poly.degree() != 1:
                continue
            slope = poly.nth(1)
            endpoint = -poly.nth(0) / slope
            lower_bound = (part.func is sp.Ge and slope > 0) or (part.func is sp.Le and slope < 0)
            if part.func is sp.Eq or lower_bound:
                lower[v] = max(lower.get(v, endpoint), endpoint)
            if part.func is sp.Eq or not lower_bound:
                upper[v] = min(upper.get(v, endpoint), endpoint)
        new = {v: lo for v, lo in lower.items() if upper.get(v) == lo}
        if not new:
            return fixed
        fixed.update(new)


class System:
    def __init__(self):
        self.free = []
        self.universal = []
        self.witness = []
        self.conditions = []

    def variable(self, block):
        index = len(self.free) + len(self.universal) + len(self.witness)
        var = sp.Symbol(f"v{index}")
        block.append(var)
        return var

    def sample(self, selected, pinned, executable, timeout):
        # The other free coordinates can be chosen anew, but must satisfy every
        # earlier isolating constraint. Thus the final rows belong to one model.
        groups = [("E", [v for v in self.free if v != selected]),
                  ("A", self.universal), ("E", self.witness)]
        formula = conjunction(self.conditions + pinned)
        formula = formula.xreplace(forced_rationals(formula, set(self.free) - {selected}))
        body = render(formula)
        # Omitting unused bound variables keeps simple and singleton rows cheap.
        used = {str(v) for v in formula.free_symbols}
        bound = [(q, str(v)) for q, variables in groups for v in variables if str(v) in used]
        names = [str(selected)] + [name for _, name in bound]
        quantifiers = "".join(f"({q} {v})" for q, v in bound)
        commands = ["[finite client]", "(" + ",".join(names) + ")", "1", quantifiers + body + "."]
        if bound:
            commands.append("proj-operator (" + ",".join("c" for _ in bound) + ")")
        commands.extend(["go", "go", "go", "d-true-cells", "finish"])
        result = subprocess.run(
            [executable, "-noecho", "+N10000000"], input="\n".join(commands) + "\n",
            capture_output=True, text=True, timeout=timeout,
        )
        output = result.stdout
        diagnostic = re.search(r"error|failure|warning", output, re.I)
        if result.returncode or "The End" not in output or diagnostic:
            details = (output + result.stderr)[-2000:]
            raise RuntimeError("QEPCAD could not certify the projection\n" + details)
        if re.search(r"equivalent quantifier-free formula:\s*FALSE\s", output):
            raise ValueError("the finite constraints have no solution")
        # At one free coordinate QEPCAD's primitive sample is rational or
        # the isolated generator itself. Never read the printed decimal.
        cells = output.split("Information about the cell ")[1:]
        cell = next((part for part in cells
                     if re.search(r"^Level\s+: 1$", part, re.M)
                     and re.search(r"^Truth value\s+: T\b", part, re.M)), "")
        atom = re.search(r"^Coordinate 1 = ([^\n]+)", cell, re.M)
        if not atom:
            if re.search(r"equivalent quantifier-free formula:\s*TRUE\s", output):
                return "0"
            raise RuntimeError("missing exact sample from the projected feasible set")
        number = atom[1].strip()
        if number != "alpha":
            return str(Fraction(number))
        root = re.search(r"alpha = the unique root of (.+?) between (\S+) and (\S+)",
                         cell[:atom.start()])
        if not root:
            raise RuntimeError("missing algebraic isolating interval")
        # Only accept univariate integer polynomial syntax from the solver.
        text, lower, upper = root.groups()
        if not re.fullmatch(r"[x\d\s+^\-]+", text):
            raise RuntimeError("unexpected univariate polynomial in QEPCAD sample")
        t = sp.Symbol("x")
        expr = re.sub(r"(\d)\s+x", r"\1*x", text).replace("^", "**")
        coeffs = list(reversed(sp.Poly(sp.sympify(expr, locals={"x": t}), t).all_coeffs()))
        cut = {"coefficients": [str(v) for v in coeffs], "lower": lower, "upper": upper}
        root_constraint(selected, cut)
        return cut
