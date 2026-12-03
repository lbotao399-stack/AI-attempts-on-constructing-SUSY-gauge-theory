"""Exact rational checks of the signed length, overlap gate, and mass bridge."""

from fractions import Fraction as F
from itertools import product
from math import prod

import sympy as sp


def values(m):
    return 1-m, m


def norm(rows):
    return sum(map(abs, rows))/2


def signed_distance(u, v):
    return norm([x/norm(u) - y/norm(v) for x, y in zip(u, v)])


def check_log_integrals():
    t, lam = sp.symbols("t lam", positive=True)
    # Fold the singularity onto (0,1). The odd Taylor coefficients of
    # the logarithm integrate to four times the odd reciprocal-square sum.
    log_ratio = sp.log((1+t)/(1-t))
    assert sp.simplify(sp.diff(log_ratio, t) - 2/(1-t**2)) == 0
    assert 4 * (1-sp.Rational(1, 4)) * sp.zeta(2) == sp.pi**2/2
    primitive = -((lam-t)*sp.log(lam-t) + t*sp.log(t))
    assert sp.simplify(sp.diff(primitive, t) - sp.log(lam-t) + sp.log(t)) == 0
    difference = primitive.subs(t, lam/2) - sp.limit(primitive, t, 0, dir="+")
    assert sp.simplify(difference - lam*sp.log(2)) == 0


def check_bridge():
    # Two fields, including changes of orientation and zero densities at 0, 1.
    masses = ([F(-1)+F(i, 24) for i in range(24)]
              + [F(i, 24) for i in range(24)]
              + [1+F(i, 32) for i in range(17)])
    nodes = [values(m) for m in masses]
    steps = list(zip(nodes, nodes[1:]))
    # On the three sign intervals both normalized coordinates are monotone.
    assert sum(signed_distance(u, v) for u, v in steps) == F(19, 6)
    ratios = []
    for i, (u, v) in enumerate(steps):
        lu, lv = norm(u), norm(v)
        # A coarse rational candidate; the single-integral gate below is
        # computed from raw rows alone and certifies this scale for the step.
        scale = lu/lv * (1 + F((-1)**i, 128))
        raw_distance = norm([x-scale*y for x, y in zip(u, v)])
        assert raw_distance < (lu+scale*lv)/16
        accept = []
        for first, second, multiplier in ((u, v, scale), (v, u, 1/scale)):
            prob = [abs(x)/(2*norm(first)) for x in first]
            reading = [min(1, multiplier*abs(y/x)) if x else F(0)
                       for x, y in zip(first, second)]
            mean = sum(p*x for p, x in zip(prob, reading))
            second_moment = sum(p*x*x for p, x in zip(prob, reading))
            assert mean > F(15, 17)
            assert second_moment/mean**2-1 <= (1-mean)/mean < F(2, 15)
            accept.append(mean)
        ratios.append(accept[0]/(scale*accept[1]))
        assert ratios[-1] == lv/lu
        common_marked = sum(min(abs(x)/lu, abs(y)/lv) / 2
                            for x, y in zip(u, v) if x*y > 0)
        assert 1-common_marked == signed_distance(u, v)/2
    assert prod(ratios) == norm(nodes[-1])/norm(nodes[0]) == F(2, 3)
    # Nonzero projections at the nodes. The linear polynomial has ≤1 sign flip.
    for a, b in product(range(-4, 5), repeat=2):
        projected = [a*x+b*y for x, y in nodes]
        if all(projected):
            assert sum(x*y < 0 for x, y in zip(projected, projected[1:])) <= 1
    return len(steps)


def check_waiting_times():
    t, q = sp.symbols("t q", positive=True)
    generating = q*t/(1-(1-q)*t)
    for n in (1, 2, 5, 9):
        total = generating**n
        mean = sp.diff(total, t).subs(t, 1)
        variance = sp.diff(total, t, 2).subs(t, 1) + mean - mean**2
        assert sp.simplify(mean - n/q) == 0
        assert sp.simplify(variance/mean**2 - (1-q)/n) == 0
    # log(4/3)≥1/3−(1/3)²/2, so the n=J relative variance is <1/3.
    assert F(2, 15)+F(2, 17) < F(1, 3)-F(1, 18)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_log_integrals()
    edges = check_bridge()
    check_waiting_times()
    print(f"Signed length 19/6, {edges} certified bridge steps, partition ratio 2/3,"
          " sign-sheet overlap and four geometric waiting-time moment checks passed.")
