"""Rational spectral, mesh and regulator-size checks for the comparison.

With multiplicities 4p, each species contributes just d^(2p)+t^(2p)
to the pressure. This permits a direct exact check including mixtures
with positive weight on configurations with a kernel.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod

checks = Counter()


def require(key, ok):
    if not ok:
        raise AssertionError(key)
    checks[key] += 1


def single_tests():
    for p, x, s, t in product(range(1, 9), [Q(0), Q(1, 7), Q(1, 2), Q(1), Q(3)],
                              range(11), [Q(1, 97), Q(1, 2), Q(3)]):
        r = Q(s, 10)
        u = t*r*r
        b = x**(2*p)+t**(2*p)
        z = t**(2*p)/b
        require("cut", max(x, t)**(2*p) <= b)
        require("exact fraction", 1-(x**(2*p)+u**(2*p))/b == (1-r**(4*p))*z)
        require("convex root", (1-(1-r)*z)**(4*p) <= (x**(2*p)+u**(2*p))/b)
        v = t*t/(x*x+t*t)
        q = t**8/(x**8+t**8)
        require("filter", v**4 <= q <= 8*v**4)
        require("Riesz shift", (1+t*t)*(1-(x*x+t*t)/(1+t*t)) == 1-x*x)
        if x == t:
            require("sharp eight", q == 8*v**4)


def pressure(spec, p, t):
    return prod(d**(2*p)+t**(2*p) for d in spec)


def trace(spec, p, t):
    return 4*p*sum(t**(2*p)/(d**(2*p)+t**(2*p)) for d in spec)


samples = [(3, (Q(0), Q(1), Q(1, 5))), (2, (Q(1), Q(1, 3), Q(2, 3))),
           (1, (Q(0), Q(0), Q(1))), (5, (Q(1, 10), Q(2, 5), Q(7, 10)))]


def partition(p, t):
    return sum(w*pressure(spec, p, t) for w, spec in samples)


def moment(p, t):
    return sum(w*pressure(spec, p, t)*trace(spec, p, t) for w, spec in samples)


def mixtures():
    for p, r, a in product(range(1, 6), (1, 2, 5), [Q(1, 30), Q(1, 6)]):
        z0 = partition(p, Q(0))
        z1 = partition(p, a)
        # Each term of moment(t) is t^(2p) times a polynomial in
        # t^(2p) with nonnegative coefficients. Evaluate at a to
        # get a valid M for this example, including t down to zero.
        M = moment(p, a)/z0
        require("endpoint positive", z0 > 0)
        require("direct exponential bound", z1 <= (1+r*M/2)*z0)
        require("actual vs tilted", moment(p, a)*z0 != z1*sum(
            w*pressure(spec, p, Q(0))*trace(spec, p, a) for w, spec in samples))
        for j in range(1, 17):
            y = Q(j, 16)
            t = a*y**(2*r)
            z, h = partition(p, t), moment(p, t)
            require("profile", h <= M*y*y*z)
            require("endpoint", h <= y**(4*r*p)*moment(p, a))
            for i in range(j+1):
                x = Q(i, 16)
                u = a*x**(2*r)
                d = z-partition(p, u)
                require("radius increment", 0 <= d <= (1-(x/y)**r)*h)
                require("linear slope", d <= r*M*(y-x)*y*z)


def controls():
    for d, b, N in product((Q(0), Q(1, 5), Q(1), Q(4)), (Q(1, 3), Q(2), Q(5)), (4, 32, 64)):
        if d*(1+b/N) > b:
            continue
        v = Q(1)
        for j in range(1, N+1):
            y = Q(j, N)
            u, v = v, v/(1-d*y/N)
            require("worst radial step", v <= (1+b*y/N)*u)
        require("radial sum", sum(b*j/N**2 for j in range(1, N+1)) == b*(1+Q(1, N))/2)
    for n in range(2, 60, 2):
        # At fixed side the number of unit modes grows like n^4.
        a = Q(1, n)
        for p in range(1, 6):
            cost = 12*n**4*a**(2*p)/(1+a**(2*p))
            require("ultraviolet scaling", 6 <= cost*a**(4-2*p) <= 12)
            require("filter threshold", (cost > 12) == (p == 1))
        # An extensive zero sector violates the profile at every power.
        y = Q(1, n)
        count0 = 12*n**4
        require("no uniform zero atom", count0 > 12*y)
        require("physical units", count0*a**4 == 12)


if __name__ == "__main__":
    single_tests()
    mixtures()
    controls()
    print("PASS", sum(checks.values()), "exact checks", dict(sorted(checks.items())))
