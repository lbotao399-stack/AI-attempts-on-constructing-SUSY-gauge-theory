"""Exact patch arithmetic and an independent Haar check on S^3.

All box and sphere calculations use fractions. The cap formula uses
high-precision arithmetic. No Monte Carlo estimate enters a proof.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import floor

from mpmath import mp


def require(ok, note):
    if not ok:
        raise SystemExit("FAIL " + str(note))


def project(a):
    t = sum(x*x for x in a)
    p = ((1-t)/(1+t),) + tuple(2*x/(1+t) for x in a)
    require(sum(x*x for x in p) == 1, "unit sphere")
    return p


def code(p, delta):
    return tuple(floor((x+1)*8/delta) for x in p[1:])


def diameter(delta, points):
    bins = defaultdict(list)
    width = 1 + floor(16/delta)
    require(width*delta <= 17, "code range")
    for u in points:
        if u[0] > F(1, 2):
            key = code(u, delta)
            require(all(0 <= j < width for j in key), (key, width))
            bins[key].append(u)
    hits = 0
    for group in bins.values():
        for p, q in combinations(group, 2):
            hits += 1
            diff = [abs(x-y) for x, y in zip(p, q)]
            require(8*max(diff[1:]) < delta, "coordinate diameter")
            require(8*diff[0] <= 6*delta, "scalar diameter")
            d2 = sum(x*x for x in diff)
            require(d2 == 2-2*sum(x*y for x, y in zip(p, q)), "chord identity")
            require(64*d2 <= 39*delta**2, "patch chord bound")
    require(hits > 0, ("no collisions", delta))
    return hits


def mass(theta):
    return (theta-mp.sin(theta)*mp.cos(theta))/mp.pi


def main():
    grid = set(project(tuple(F(x, 12) for x in t))
               for t in product(range(-7, 8), repeat=3))
    total = 0
    for delta in [F(1), F(2, 3), F(1, 8), F(1, 50429952), F(1, 10**30)]:
        cluster = {project(tuple(F(x, 512)*delta for x in t))
                   for t in product(range(3), repeat=3)}
        total += diameter(delta, grid | cluster)
    u, v = project((F(0),)*3), (F(-1), F(0), F(0), F(0))
    require(code(u, F(1)) == code(v, F(1)) and u[0]-v[0] > 1,
            "control without positive cap")
    mp.dps = 120
    cap = mass(mp.pi/3)
    require(abs(cap-(mp.mpf(1)/3-mp.sqrt(3)/(4*mp.pi))) < mp.mpf("1e-110"),
            "normalized cap")
    require(abs(mass(mp.pi)-1) < mp.mpf("1e-110"), "total mass")
    for k in range(121):
        r = mp.power(10, -mp.mpf(k)/4)
        theta = 2*mp.asin(r/2)
        value = mass(theta)
        require(cap*(r/17)**3 <= value <= r**3, ("Haar mass", k))
    require(abs(value/r**3-2/(3*mp.pi)) < mp.mpf("1e-55"), "local dimension")
    print("PASS", total, "rational pairs, antipode control and 121 Haar balls")


if __name__ == "__main__":
    main()
