"""Exact cotangent lifts of unit triangular source substitutions.

Use Chart and Poly below, the same finite-source convention as
source_jets.py. List base coordinates in dependency order. Supply only the
additions G in Q=q+G; a target's G may use earlier base coordinates.
pull(f) is f in the new coordinates expressed in the old ones.
"""
from pathlib import Path
from runpy import run_path

jets = run_path(str(Path(__file__).with_name("source_jets.py")))
Chart, Poly = jets["Chart"], jets["Poly"]


def _parity(f, expected, size):
    if any(mask.bit_count() % 2 != expected or mask >> size or len(p) != size
           for mask, p in f):
        raise ValueError("inhomogeneous parity or wrong chart size")


def evaluate(chart, f, changes=None, cotangents=None):
    """Simultaneous substitution of homogeneous polynomials, in odd order."""
    x = chart.b | (changes or {})
    y = chart.star | (cotangents or {})
    if set(x) != set(chart.b) or set(y) != set(chart.star):
        raise KeyError("unknown coordinate")
    odd, even = [], []
    for k, p in chart.parity.items():
        _parity(x[k], p, chart.size)
        _parity(y[k], 1-p, chart.size)
        odd.append(x[k] if p else y[k])
        even.append(y[k] if p else x[k])
    out = Poly()
    for (mask, powers), coeff in f.items():
        if mask >> chart.size or len(powers) != chart.size:
            raise ValueError("wrong input chart")
        term = chart.one
        while mask:
            bit = mask & -mask
            term = term*odd[bit.bit_length()-1]
            mask ^= bit
        for v, n in zip(even, powers, strict=True):
            for _ in range(n):
                term = term*v
        out = out+coeff*term
    return out


def bracket(chart, f, g):
    """The bracket computed from the Laplacian, admitting mixed parity."""
    result = Poly()
    dg = chart.laplacian(g)
    for p in (0, 1):
        h = Poly((k, c) for k, c in f.items() if k[0].bit_count() % 2 == p)
        if h:
            result = result+(-1)**p*(chart.laplacian(h*g)-chart.laplacian(h)*g)-h*dg
    return result


class CotangentMap:
    def __init__(self, chart, additions):
        self.chart = chart
        if not set(additions) <= set(chart.b):
            raise KeyError("unknown target")
        self.shears = []
        for k, p in chart.parity.items():
            g = additions.get(k)
            if not g:
                continue
            _parity(g, p, chart.size)
            grad = {}
            for i in chart.parity:
                if chart.deriv(g, i, True):
                    raise ValueError("antifield in a base coordinate")
                d = chart.deriv(g, i)
                if d:
                    if chart.index[i] >= chart.index[k]:
                        raise ValueError("nontriangular substitution")
                    grad[i] = d
            self.shears.append((k, g, grad))

    def pull(self, f, inverse=False):
        c = self.chart
        # Reverse of the point transformation order, for pullbacks.
        sign = -1 if inverse else 1
        for k, g, grad in (reversed(self.shears) if inverse else self.shears):
            x = {k: c.b[k]+sign*g}
            y = {i: c.star[i]-sign*(d*c.star[k]) for i, d in grad.items()}
            f = evaluate(c, f, x, y)
        return f

    def differential(self, old):
        """The conjugated odd derivation on independent base coordinates."""
        c = self.chart
        ans = {}
        for i, x in c.b.items():
            d = self.pull(c.act(old, self.pull(x, inverse=True)))
            if d:
                ans[i] = d
        return ans
