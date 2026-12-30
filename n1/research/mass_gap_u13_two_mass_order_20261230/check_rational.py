"""Exact tests for one slot, transport, interpolation and the two-law order test."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
from random import Random

counts = Counter()


def check(tag, ok):
    if not ok:
        raise ArithmeticError(tag)
    counts[tag] += 1


def slots():
    for d in range(1, 53):
        for j in range(-d, d+1):
            x = F(j, d)
            t = (x-x*x/8)/2
            check("positive", 1+t >= 0)
            check("strict gain", (1+t)**2 >= 1+x)
            if 2*x*x <= 1:
                check("reverse product", (1-x*x)*(1+2*x*x) >= 1)
    for y, z in product(range(-24, 25), repeat=2):
        a, b = F(y,9), F(z,5)
        r = (a**4-b**4)**2+2*(a*a*b*b-b**4)**2+4*(a*b**3-b**4)**2
        check("three squares", r == 7*b**8+a**8-8*b**7*a and r >= 0)


def pile():
    rng = Random(470)
    for iteration in range(420):
        v = F(1, rng.randrange(2, 64))
        h = F(rng.randrange(-16, 17), 32)
        d = rng.randrange(3, 20)
        row = [F(0), F(1)] + [F(rng.randrange(d+1),d) for _ in range(iteration % 13)]
        def bend(a, w=v):
            return a+(1-a)*w
        score = [h*v*(1-a)/bend(a) for a in row]
        check("cap", all(abs(x) <= F(1,2) for x in score))
        check("endpoints", (score[0],score[1]) == (h,0))
        check("zero", sum(x*x for x in score) >= h*h*row.count(0))
        central = prod(bend(a) for a in row)
        sides = []
        for s in (1,-1):
            step = (1+s*h)*v
            total = prod(bend(a,step) for a in row)
            check("transport", total == central*prod(1+s*x for x in score))
            sides.append(total)
        check("geometric", prod(sides) == central**2*prod(1-x*x for x in score))


def ranks():
    # Unnormalized density squares on all small laws. Supports can differ.
    values = [t for t in product(range(3), repeat=3) if any(t)]
    orders = ((0,1,2),(2,1,0),(2,2,1),(1,1,1),(2,0,1))
    for a, b in product(values, repeat=2):
        p, q = [x*x for x in a], [y*y for y in b]
        D = sum(p)*sum(q)
        H = sum(x*y for x,y in zip(a,b))
        check("affinity", H*H <= D)
        for f in orders:
            def hit(c):
                return sum(p[i]*q[j] for i,j in product(range(3), repeat=2)
                           if f[i]+c >= f[j])
            C = hit(0)
            check("order", H**4 <= 4*C*D)
            check("ties", C <= hit(1) <= hit(2) == D)
            for t in (F(-3),F(0),F(1,8),F(2*D,max(1,H*H))):
                check("tangent", t*H**2 <= t*t*C+D)
            # Exact exponential via integer scores in log(2) units.
            left = sum(p[i]*F(2)**f[i] for i in range(3))
            right = sum(q[i]*F(2)**(-f[i]) for i in range(3))
            for c in (-1,0,1,2):
                check("factorize", hit(c) <= F(2)**c * left * right)
            check("tie mass", hit(0) + sum(p[i]*q[j] for i,j in product(range(3), repeat=2) if f[i] < f[j]) == D)


if __name__ == "__main__":
    slots()
    pile()
    ranks()
    print("PASS", sum(counts.values()), "exact checks", dict(counts))
