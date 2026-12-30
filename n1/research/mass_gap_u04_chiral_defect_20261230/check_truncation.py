"""Exact tests of the finite-degree comparison. Python standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, prod
from random import Random

stats = Counter()
rng = Random(305810)


def check(key, ok):
    if not ok:
        raise AssertionError(key)
    stats[key] += 1


def convolution(a, b):
    out = [0]*(len(a)+len(b)-1)
    for j, y in enumerate(b):
        for i, x in enumerate(a):
            out[i+j] += x*y
    return out


def lifted(levels, b2, q):
    # All arguments are squared. Choose among actual indices, including ties.
    order = sorted(range(len(levels)), key=levels.__getitem__)
    indices = set(i for i in order[:q] if levels[i] < b2)
    return prod(b2 if i in indices else x for i, x in enumerate(levels))


def polynomial(levels, b2, p):
    c = [1]
    for x in levels:
        c = convolution(c, [x**p, b2**p])
    return c


def interpolate(levels, b2, p):
    # Independent Lagrange reconstruction at the exact integer probes.
    n = len(levels)
    nodes = [i**(2*p) for i in range(n+1)]
    c = [0]*(n+1)
    for i, y in enumerate(nodes):
        sample = prod(x**p+(i*i*b2)**p for x in levels)
        val = [sample]
        for z in nodes:
            if y != z:
                val = convolution(val, [Q(-z, y-z), Q(1, y-z)])
        c = [a+b for a, b in zip(c, val)]
    return c


def spectral():
    for case in [[], [0], [0, 0], [1, 1], [1, 4, 9, 16], [0, 4, 4, 4, 4, 9, 9]]:
        for p in (1, 2, 4):
            for b2 in (1, 4, 10):
                c = polynomial(case, b2, p)
                check("integer probes", c == interpolate(case, b2, p))
                check("constant term", c[0] == prod(case)**p)
                for q in range(len(case)+3):
                    r = sum(c[:q+1])
                    check("closed vs full", r <= prod(x**p+b2**p for x in case))
                    check("zero support", (r == 0) == (case.count(0) > q))
    for n in range(11):
        for _ in range(24):
            levels = [rng.randrange(10) for _ in range(n)]
            b2, p = rng.randrange(1, 11), rng.choice([1, 2, 3, 4])
            c = polynomial(levels, b2, p)
            check("random probes", c == interpolate(levels, b2, p))
            maximum = 0
            for q in range(n+1):
                direct = [b2**q*prod(levels[i] for i in range(n) if i not in u)
                          for u in combinations(range(n), q)]
                maximum = max(maximum, max(direct))
                check("subset expansion", c[q] == sum(x**p for x in direct))
                check("tie order", maximum == lifted(levels, b2, q))
                check("soft retained", maximum**p <= sum(c[:q+1]))
                if levels.count(0) <= q:
                    # In the squared threshold variable use positive candidates.
                    ys = {x for x in levels if 0 < x <= b2} | {b2}
                    t = min(Q(b2, y)**q*prod(max(y, z) for z in levels) for y in ys)
                    check("optimized value", maximum == t)
    for q in range(1, 40):
        for n in range(q, 4*q+10):
            check("binomial", n**q <= q**q*comb(n, q))
    # The degree budget really excludes the product over the rest.
    for n in (16, 64, 128):
        for q in (0, 1, 3, 8):
            c = polynomial([1]*n, 16, 2)
            check("pressure gap", sum(c[:q+1]) < sum(c))
            check("soft polynomial", sum(c[:q+1]) <= (q+1)*(n*16**2)**q)


def populations():
    for n in (0, 1, 2, 3, 4, 8, 11, 16, 24, 40, 64, 97):
        for p in (1, 2, 4):
            for h, b in ((1, 4), (2, 8), (1, 17), (7, 8)):
                for levels in [[h*h]*n, [rng.randrange(b*b+1) for _ in range(n)],
                               [rng.randrange(1, b*b+1) for _ in range(n)]]:
                    count = sum(x <= h*h for x in levels)
                    c = polynomial(levels, b*b, p)
                    for k in (1, 2, 3):
                        q = k*4*p
                        retained = sum(c[:q+1])
                        for d in sorted({0, min(q, 4), q, min(q, count)}):
                            if d <= count:
                                lhs = count**(4*p*k)*c[0]*b**(2*p*d)
                                rhs = q**(4*p*k)*h**(2*p*d)*retained
                                check("fixed moment", lhs <= rhs)
                                check("low subsets", comb(count, d)*c[0]*b**(2*p*d)
                                      <= h**(2*p*d)*retained)
                    if 4*h <= b and count >= 4:
                        lhs = count**(8*p)*c[0]*b**(8*p)
                        rhs = 16**(4*p)*h**(8*p)*sum(c[:8*p+1])
                        check("sharp second", lhs <= rhs)
    # A degree less than 8p cannot dominate all multiplicities at fixed h/b.
    for p in (1, 2, 4):
        q, r = 8*p-1, 4**(2*p)
        n = 2*(q+1)*r**q
        check("insufficient degree", n**(8*p) > sum(comb(n, k)*r**k for k in range(q+1)))
        # Four equal low modes approach 16 as h/b decreases to zero.
        b = 10**4
        z = (1+b**(2*p))**4
        check("sharp 16", (16*b*b)**(4*p) > Q(15999, 1000)**(4*p)*z)


def probes():
    for x in [Q(0), Q(1, 4), Q(3, 4), Q(1), Q(5, 4), Q(9)]:
        for p in (1, 2, 4, 8, 16, 32, 64, 256):
            wide = 2/(x**p+2)
            base = 1/(x**p+1)
            gate = 3*wide-2*base
            if x == 1:
                check("closed tie", gate == 1 and base == Q(1, 2))
            if p == 256:
                check("probe separation", abs(gate-int(x <= 1)) < Q(1, 10**20))
            check("probe rational identity", gate == (4*x**p+2)/((x**p+2)*(x**p+1)))


if __name__ == "__main__":
    spectral()
    populations()
    probes()
    print("PASS", sum(stats.values()), "exact checks and witnesses", dict(sorted(stats.items())))
