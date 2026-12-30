"""Finite probability and mass-polynomial tests of the moving-ray proof.

All checks are rational. The products represent finite test laws, with no
claim that they have the spectral distribution of a particular lattice.
"""

from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import prod
import random


COUNT = Counter()
RNG = random.Random(103305)


def require(test, key):
    if not test:
        raise ArithmeticError(key)
    COUNT[key] += 1


def poly(rows, x):
    # Coefficient of z^k in prod_i (1 + row_i*x*z).
    a = [Q(1)]
    for v in rows:
        a = [u + v*x*w for u, w in zip([*a, Q(0)], [Q(0), *a])]
    return a


def distribution(plus, minus, m):
    a, b = poly(plus, m*m), poly(minus, m*m)
    p = defaultdict(Q)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            p[4*(i-j)] += u*v
    z = sum(p.values())
    return {i: v/z for i, v in p.items()}


def check_mass(plus, minus, mixed, m):
    # The probe mass is 1. Every coefficient is allowed to be asymmetric.
    def split(x, y):
        return (prod(1 + x*x*u for u in plus) * prod(1 + y*y*u for u in minus)
                * prod(1 + x*y*u for u in mixed))

    p = distribution(plus, minus, m)
    require(sum(p.values()) == 1 and min(p.values()) >= 0, "probability")
    # Move exactly to the edge of the probe box. Mixed terms remain fixed.
    a, b = split(1, m*m), split(m*m, 1)
    z = split(m, m)
    require(sum(v / m**(q//2) for q, v in p.items()) == a/z, "right ray")
    require(sum(v * m**(q//2) for q, v in p.items()) == b/z, "left ray")
    w = sum(v / m**(abs(q)//2) for q, v in p.items())
    require(w*z <= a+b, "fold real rays")
    price = prod(1+u for u in plus) + prod(1+u for u in minus)
    require((a+b)/z <= price, "one probe price")
    for n in range(4*(max(len(plus), len(minus)) + 1)):
        tail = sum(v for q, v in p.items() if abs(q) > n)
        require(tail**2 <= price**2 * m**(n+1), "integer tail")
        if n % 4 == 3:
            require(tail <= price * (m*m)**(n//4+1), "four-sector tail")
    for k in range(1, max(len(plus), len(minus))+1):
        # Verify all radial pure coefficients without a small-mass limit.
        u = p.get(4*k, 0) + p.get(-4*k, 0)
        require(u <= price * (m*m)**k, "individual charge")
    return p


def region():
    for _ in range(2000):
        a = Q(RNG.randint(-1000, 1000), RNG.randint(1, 40))
        b = Q(RNG.randint(-1000, 1000), RNG.randint(1, 40))
        h = max(0, b/2-a, a/2-b)
        k = max(0, a+b)
        c = k + 2*h
        require(max(abs(a), abs(b)) <= c, "separate real parts")
        m = Q(RNG.randint(1, 100), 100)
        x = 1 + Q(RNG.randrange(100), 100)*(1/m-1)
        for t in (x, 1/x):
            require(m*m*(a*(t**2-1) + b*(1/t**2-1)) <= 2*c, "scaled edge")
    # Removing the location or one ray can leave a coefficient unbounded.
    for n in [11, 100, 10**4]:
        a, b = Q(n), Q(-n)
        require(a+b == 0 and a-b/2 >= 0 and b-a/2 < -n, "lost ray")
        require(a > 10 and a+b == 0, "sum alone")
        require(Q(1, 2)**n < Q(1, 100), "one atom far from origin")


def main():
    region()
    for _ in range(36):
        plus = [Q(RNG.randrange(10), 13) for _ in range(RNG.randrange(9))]
        minus = [Q(RNG.randrange(15), 17) for _ in range(RNG.randrange(7))]
        mixed = [Q(10)**30, Q(RNG.randrange(100), 11), Q(23)]
        for m in (Q(1), Q(7, 8), Q(1, 2), Q(4, 101), Q(1, 10**10)):
            check_mass(plus, minus, mixed, m)
    # The fourth power for |nu| >= 8 cannot in general be raised.
    for m in (Q(1, 10), Q(1, 1000), Q(1, 10**20)):
        p = check_mass([Q(1), Q(1)], [], [Q(10**60)], m)
        require(p[8] == m**4/(1+m*m)**2, "two equal positive charges")
        require(p[8] > m**4/2 and p[8]/m**6 > 1/m, "sharp mass power")
    print(f"PASS {sum(COUNT.values())} rational tests in {len(COUNT)} groups")


if __name__ == "__main__":
    main()
