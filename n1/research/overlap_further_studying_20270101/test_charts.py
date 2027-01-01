"""First-order two-chart construction on absolute SU(2) jets, with exact arithmetic."""

from fractions import Fraction as F
from functools import lru_cache
from math import factorial
from collections import defaultdict
import quantum_q as Q
from secondary import B, prep, mul, one, sub, q
from separated_square import calculate, translate

S, a, *_ = prep()


def powers(p, t):
    z = defaultdict(F)
    for w, c in p.items():
        for u, d in translate(w, t):
            k, s = Q.canonical(u)
            if s:
                z[k] += c * s * d
    return {w: c for w, c in z.items() if c}


@lru_cache(None)
def overlap(v):
    """Sum the pole coefficients y[-r,0] against translated S[r,0]."""
    name, i, j = v
    z = defaultdict(F)
    for w, c in S.items():
        for k, (lab, h, g) in enumerate(w):
            if lab[1:] != name[1:]:
                continue
            scale = c * (-1) ** (h + g + k) * factorial(i + h) * factorial(j + g)
            other, l, r = w[1 - k]
            for t in range(i + h + 1):
                power = 1 + i + h - t
                coef = scale / F(factorial(t) * factorial(1 + j + g))
                u = (other, l + t, r + 1 + j + g)
                for s, d in powers(S, power).items():
                    key, sg = Q.canonical((u,) + s)
                    if sg:
                        z[key] += sg * d * coef
    return {w: c for w, c in z.items() if c}


@lru_cache(None)
def chart(v, which):
    """Chart one, with the correction from the comparison to chart two."""
    left = S if which == 0 else a
    u = calculate(1, left, {(v,): F(1)})
    return u if which == 0 else Q.plus((1, u), (4, overlap(v)))


def deriv(p, which):
    z = defaultdict(F)
    for w, c in p.items():
        for i, v in enumerate(w):
            if v[0][0] != "b":
                continue
            for new, d in chart(v, which).items():
                key, s = Q.canonical(w[:i] + new + w[i + 1 :])
                if s:
                    z[key] += c * d * s
    return {w: c for w, c in z.items() if c}


def test(v):
    p = {(v,): 1}
    d0 = lambda z: Q.fan(0, z)
    d1 = lambda z: Q.plus((-2, Q.fan(1, z)))
    theta = lambda z: deriv(z, 0)
    eta = lambda z: deriv(z, 1)
    first = Q.plus((1, d0(theta(p))), (-1, theta(d0(p))), (1, d1(mul(S, p))), (-1, mul(S, d1(p))))
    two = Q.plus(
        (1, d0(eta(p))),
        (1, eta(d0(p))),
        (1, d1(mul(a, p))),
        (1, mul(a, d1(p))),
        (-2, mul(S, theta(p))),
    )
    assert not first, (v, "one", len(first))
    assert not two, (v, "two", len(two), list(two.items())[:1])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for h in range(5):
        for i in range(h + 1):
            for col in Q.COLORS:
                test(("b" + col, i, h - i))
    print("absolute first-order Ward equations on 45 even jets through degree four PASS")
    # At zero weight the maximum spin here is three, so Q.scalar suffices.
    assert all(Q.grade(w) == (3, 3, 2) for w in deriv(B, 0))
    assert all(Q.grade(w) == (4, 4, 3) for w in deriv(B, 1))
    T = Q.scalar(deriv(B, 0))
    U = Q.scalar(deriv(B, 1))
    assert Q.partner_dual(mul(S, U)) == (-F(64, 15), 0)
    print("chart projections on B", len(T), len(U), "Cartan pairing", Q.partner_dual(mul(S, U))[0])
    assert T == Q.plus((F(2, 3), sub(one(2), B)))
    assert q(0, U) == Q.plus((2, mul(S, T)), (-1, q(1, mul(a, B))), (-1, mul(a, q(1, B))))
