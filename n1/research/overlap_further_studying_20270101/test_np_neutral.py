"""Positive spectral-kernel checks and exact cofactor identities."""
from fractions import Fraction as F
from pathlib import Path
import sys
from itertools import combinations
from math import factorial

sys.path.insert(0, str(Path(__file__).resolve().parent))
from neutral_bounds import bounds


def det2(x, y):
    return x[0]*y[1]-x[1]*y[0]


def minors():
    # Real quaternion entries suffice for the row deletion example.
    for t in range(-13, 14):
        rows = [(1, 0), (1, t), (0, 2), (2, -3)]
        weights = {(i, j): det2(rows[i], rows[j])**2
                   for i, j in combinations(range(4), 2)}
        def gram(w):
            a, b, d = (sum(z*x[i]*x[j] for z, x in zip(w, rows))
                       for i, j in [(0, 0), (0, 1), (1, 1)])
            return a*d-b*b
        assert sum(weights.values()) == gram([1]*4)
        if not t:
            assert weights[0, 1] == 0 and weights[0, 2] > 0
        for p in [1, 2, 4]:
            for n in [1, 5, 7]:
                # p counts a positive hole, n an occupied negative line.
                assert p*p*gram([F(1, p), F(1, p), n, n]) == (
                    weights[0, 1]+p*n*sum(weights[i, j]
                                          for i in [0, 1] for j in [2, 3])
                    +(p*n)**2*weights[2, 3])


def secants():
    # Finite positive sums in the Laplace representation for t G(sqrt t).
    for xi in [F(0), F(1, 13), F(5)]:
        for atom in [0, 2]:
            def g(t):
                return xi+(atom+F(3, 4)**t+F(1, 2)**t)/t
            for b in [2, 3, 5]:
                last = F(0)
                for t in [1, 2, 5, 11, 17]:
                    x, y = g(t), g(b*b*t)
                    lo, hi = bounds(b, (x, x), (y, y))
                    assert last <= lo <= xi <= hi
                    last = lo
                    l, h = bounds(b, (x, x+1), (y/2, y))
                    assert l <= lo <= hi <= h
    assert bounds(2, (7, 8), (1, 2), (1, 4, 36))[0] == F(255, 256)
    for invalid in [(1, (1, 2), (3, 4)), (2, (1, 2), (3, 4)),
                    (3, (1, 2), (0, 1), (1, 3, 0))]:
        try:
            bounds(*invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)
    assert sum(F(2**i, factorial(i)) for i in range(7)) > 7
    assert 48*7*F(7, 16)*F(1, 4) > 36
    for i in range(1, 101):
        y = F(1)+F(i, 17)
        assert (y+1)**3-8*y == (y-1)*(y*y+4*y-1) > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    minors()
    secants()
    print("Neutral minor, spectral secant and anomaly factor tests passed")
