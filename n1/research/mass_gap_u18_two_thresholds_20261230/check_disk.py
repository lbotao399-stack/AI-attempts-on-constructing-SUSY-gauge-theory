"""Rational tests for the subtracted complex A/P moment enclosures.

No external numerics. The degree calculation encloses Euler's number
and verifies the ceiling by exponentiating both sides monotonically.
These are synthetic measures; no continuum estimate is inferred.
"""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import factorial


def require(test, case):
    if not test:
        raise ValueError(f"disk regression in {case}")


def times(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def scale(t, z):
    return t*z[0], t*z[1]


def plus(*values):
    return tuple(sum(v, Q(0)) for v in zip((Q(0), Q(0)), *values))


def sq(z):
    return z[0]**2 + z[1]**2


def remainder(x, n):
    require(0 <= x < n+1, "reference radius")
    return x**n / factorial(n) / (1-x/(n+1))


def real_exp(x, n):
    t = Q(1)
    p = Q(0)
    for j in range(n):
        p += t
        t *= x/(j+1)
    return p, p + remainder(x, n)


lo, hi = real_exp(Q(1), 24)
e0 = Q(2718281828459045, 10**15)
e1 = e0 + Q(1, 10**15)
require(e0 < lo < hi < e1, "Euler enclosure")


@lru_cache(None)
def tilt(L):
    return real_exp(e0*L, 72)[0], real_exp(e1*L, 72)[1]


def count(L, V, eps):
    require(L >= 0 and V >= 0 and eps > 0, "budget signs")
    a, b = tilt(L)
    target = 1+V/eps
    m = 0
    while e0**m < b*target:
        m += 1
    require(not m or e1**(m-1) < a*target, "ambiguous ceiling")
    return m


@lru_cache(None)
def polynomial(z, n):
    term = Q(1), Q(0)
    out = Q(0), Q(0)
    for j in range(n):
        out = plus(out, term)
        term = scale(Q(1, j+1), times(term, z))
    return out


def value(y, weights, beta, a, m):
    t = Q(1), Q(0)
    p = Q(0), Q(0)
    for j in range(m):
        raw = sum(w*r**j for w, r in zip(weights, y))
        p = plus(p, scale(raw, t))
        t = scale(Q(1, j+1), times(t, beta))
    return times(a, p)


def reference(y, weights, beta, a, n):
    return times(a, plus(*(scale(w, polynomial(scale(r, beta), n))
                           for w, r in zip(weights, y) if w)))


def disk():
    y = (-Q(1), Q(1), Q(1, 3), Q(60000))
    betas = [(Q(0), Q(0), Q(0)), (Q(-1), Q(0), Q(1)), (Q(0), Q(2), Q(2)),
             (Q(3, 5), Q(-4, 5), Q(1)), (Q(-9, 5), Q(12, 5), Q(3))]
    scales = [(Q(0), Q(0), Q(0)), (Q(1), Q(0), Q(1)), (Q(-4), Q(3), Q(5)),
              (Q(0), Q(-1024), Q(1024))]
    laws = [(Q(0),)*4, (Q(1), Q(2), Q(3), Q(0)), (Q(0), Q(1, 97), Q(0), Q(0))]
    orders = set()
    cases = 0
    for (b, c, L), (d, e, scale_abs), w, eps in product(
            betas, scales, laws, (Q(1), Q(1, 4), Q(1, 10**6), Q(1, 2**40))):
        beta, a = (b, c), (d, e)
        require(sq(beta) == L**2 and sq(a) == scale_abs**2, "rational magnitudes")
        require(all(not weight or abs(r) <= 1 for r, weight in zip(y, w)), "support")
        V = sum(w)*scale_abs
        m = count(L, V, eps)
        orders.add(m)
        p = value(y, w, beta, a, m)
        require(p == reference(y, w, beta, a, m), "Taylor moments")
        z = reference(y, w, beta, a, 80)
        rem = V * remainder(L, 80)
        require(0 <= rem <= eps and sq(plus(z, scale(-1, p))) <= (eps-rem)**2,
                "absolute error after subtraction")
        cases += 1
    require(0 in orders and max(orders) > 32, "zero and high orders")
    # Dropping the common prefactor from the degree is unsound.
    m = count(Q(1), Q(1), Q(1))
    p = polynomial((Q(1), Q(0)), m)[0]
    require(1024*(e0-p) > 1, "amplification control")
    return cases, len(orders)


def mesh():
    cells = 0
    for N in (0, 1, 3, 7, 31, 127, 1023):
        h = Q(1, N+1)
        for k in range(N+1):
            x, y = k*h, (k+1)*h
            f = lambda u: u*u - u*Q(1, 2)
            for s, t in product((-1, 1), repeat=2):
                # The chord bound is sharp even at a zero real part.
                slope = (f(y)+s*h*h-f(x)-t*h*h)/h
                require(abs(slope-(x+y-Q(1, 2))) == abs(s-t)*h, "mesh error")
                cells += 1
        require((h-(-h))/h == 2, "first-order errors do not suffice")
    return cells


if __name__ == "__main__":
    cases, orders = disk()
    print(f"PASS {cases} exact complex enclosures at {orders} orders, "
          f"{mesh()} chord perturbations and two negative controls")
