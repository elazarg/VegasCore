"""Runtime for a finite row of exact cumulative probabilities. Standard library only."""

from fractions import Fraction


def evaluate(coefficients, x):
    value = Fraction(0)
    for coefficient in reversed(coefficients):
        value = value * x + Fraction(coefficient)
    return value


def compare(q, cut):
    """Sign of q minus an exact cut, using rational arithmetic."""
    if isinstance(cut, str):
        delta = q - Fraction(cut)
        return (delta > 0) - (delta < 0)
    lo, hi = Fraction(cut["lower"]), Fraction(cut["upper"])
    if q <= lo:
        return -1
    if hi <= q:
        return 1
    polynomial = cut["coefficients"]
    oriented = evaluate(polynomial, q) * evaluate(polynomial, lo)
    return (oriented < 0) - (oriented > 0)


def below(q, cut):
    return compare(q, cut) < 0


def read(cuts, bits):
    """Index of the chosen action, or None if more shared fair bits are needed."""
    lo, hi = Fraction(0), Fraction(1)

    def resolved():
        # The current dyadic interval includes lo and excludes hi.
        left = sum(compare(lo, cut) >= 0 for cut in cuts)
        right = sum(compare(hi, cut) > 0 for cut in cuts)
        return left if left == right else None

    answer = resolved()
    if answer is not None:
        return answer
    for bit in bits:
        if bit not in (0, 1):
            raise ValueError("fair bits must be zero or one")
        mid = (lo + hi) / 2
        if bit:
            lo = mid
        else:
            hi = mid
        answer = resolved()
        if answer is not None:
            return answer
    return None
