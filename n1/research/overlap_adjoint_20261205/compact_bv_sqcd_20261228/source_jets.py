"""Exact finite source BV algebras of finite_source_bv.md.

Supply generator polynomials by writing them on the input jets, with one
step for each SUSY action and two for translation. A dictionary keyed by
(name, multiplicity, step) also permits different subspaces at each step.
The BV variables are independent, with one pair of opposite parity per key.
This is a reference implementation for small finite systems.
"""
from pathlib import Path
from runpy import run_path


_alg = run_path(str(Path(__file__).with_name("graded.py")))
Poly = _alg["Poly"]


class Jet:
    """Bivariate truncated series of graded.Poly, with explicit step shift."""

    def __init__(self, limits, entries):
        m, k = limits
        if m < 0 or k < 0:
            raise ValueError("negative truncation")
        self.limits = limits
        if any(not 0 <= i <= m or not 0 <= j <= k for i, j in entries):
            raise ValueError("coefficient outside truncation")
        self.data = {key: val for key, val in entries.items() if val}

    def __getitem__(self, key):
        return self.data.get(key, Poly())

    def __add__(self, other):
        if self.limits != other.limits:
            raise ValueError("incompatible truncations")
        return Jet(self.limits, {i: self[i]+other[i] for i in self.data.keys() | other.data.keys()})

    def __neg__(self):
        return Jet(self.limits, {i: -p for i, p in self.data.items()})

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if self.limits != other.limits:
            raise ValueError("incompatible truncations")
        M, K = self.limits
        out = {}
        for (i, a), f in self.data.items():
            for (j, b), g in other.data.items():
                if i+j <= M and a+b <= K:
                    key = i+j, a+b
                    out[key] = out.get(key, Poly()) + f*g
        return Jet(self.limits, out)

    def times(self, left, steps=0):
        """Multiply from the left by a scalar or ghost, then by u**steps."""
        if steps < 0:
            raise ValueError("negative step")
        return Jet(self.limits, {(i, a+steps): left*f for (i, a), f in self.data.items()
                                 if a+steps <= self.limits[1]})


class Chart:
    """Flat BV pairs indexed by any ordered dictionary of key -> parity."""

    def __init__(self, parity):
        self.parity = dict(parity)
        self.index = {key: i for i, key in enumerate(parity)}
        self.size = n = len(parity)
        if not all(p in (0, 1) for p in parity.values()):
            raise ValueError("parities must be 0 or 1")
        odd, even = _alg["variables"](n, n)
        self.one = _alg["unit"](n)
        self.b = {k: (even, odd)[parity[k]][i] for k, i in self.index.items()}
        self.star = {k: (odd, even)[parity[k]][i] for k, i in self.index.items()}

    def jet(self, name, M, K):
        """Read b[name,m,k] for every present source coordinate."""
        return Jet((M, K), {(i, j): self.b[name, i, j] for i in range(1, M+1)
                            for j in range(K+1) if (name, i, j) in self.b})

    def deriv(self, f, key, star=False):
        i = self.index[key]
        return f.odd(i) if self.parity[key] ^ star else f.even(i)

    def act(self, differential, f):
        return sum((g*self.deriv(f, key) for key, g in differential.items() if g), Poly())

    def action(self, differential, W):
        if any(mask.bit_count() % 2 for mask, _ in W):
            raise ValueError("odd term in W")
        for key, g in differential.items():
            if any(mask.bit_count() % 2 == self.parity[key] for mask, _ in g):
                raise ValueError(f"wrong parity for variation of {key}")
        return W + sum(((-1)**self.parity[k] * (self.star[k]*g)
                        for k, g in differential.items() if g), Poly())

    def laplacian(self, f):
        return sum(((-1)**p * self.deriv(self.deriv(f, k, True), k)
                    for k, p in self.parity.items()), Poly())

    def half_square(self, even_action):
        return sum(((-1)**p * (self.deriv(even_action, k)*self.deriv(even_action, k, True))
                    for k, p in self.parity.items()), Poly())
