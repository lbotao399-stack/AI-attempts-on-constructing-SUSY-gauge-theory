"""Exact audits for the zero-list and scalar transfer formulas.

Rational complex numbers, including non-real points, repeated zeros,
the last allowed radius and the empty product. No floating comparisons.
These checks neither locate nor count physical zeros.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import comb, factorial, prod


def check(condition, case):
    if not condition:
        raise ArithmeticError(f"zero-list regression in {case}")


@dataclass(frozen=True)
class C:
    re: Q
    im: Q = Q()

    def __add__(self, z):
        return C(self.re+z.re, self.im+z.im)

    def __sub__(self, z):
        return C(self.re-z.re, self.im-z.im)

    def __mul__(self, z):
        return C(self.re*z.re-self.im*z.im, self.im*z.re+self.re*z.im)

    def __truediv__(self, z):
        return self * z.bar() * C(1/z.sq())

    def bar(self):
        return C(self.re, -self.im)

    def sq(self):
        return self.re**2 + self.im**2


ONE = C(Q(1))
ZERO = C(Q(0))


def monic(roots, z):
    return prod((z-a for a in roots), start=ONE)


def blaschke(roots, z):
    out = ONE
    for a in roots:
        d = ONE-a.bar()*z
        check(d.sq() - (z-a).sq() == (1-z.sq())*(1-a.sq()), "disk identity")
        check(a.sq() <= Q(4, 9) and z.sq() < 1 and d.sq() > 0, "strict denominator")
        out *= (z-a)/d
    return out


def grid(roots):
    n = len(roots)
    h = Q(1, 16*n) if n else Q(0)
    points = [C(k*h) for k in range(n+1)]
    values = [monic(roots, z) for z in points]
    check(all(0 <= z.re <= Q(1, 16) for z in points), "node radii")
    d = sum((C(Q((-1)**(n-k) * comb(n, k))) * f for k, f in enumerate(values)), ZERO)
    check(d == C(factorial(n)*h**n), "leading forward difference")
    i = max(range(n+1), key=lambda k: values[k].sq())
    check(d.sq() <= 4**n * values[i].sq(), "difference to one witness")
    b = blaschke(roots, points[i]).sq()
    check(values[i].sq() <= b * 4**n, "monic denominator cost")
    # 1+1+1/2!+1/3!+1/4! > 8/3, so 3/8 exceeds 1/e.
    check(Q(3, 8*64)**(2*n) <= b, "anchor at winning node")
    for z in points:
        check(blaschke(roots, z).sq() <= Q(4, 5)**(2*n), "anchor upper")
    return len(points)


def product_audit(roots):
    n = len(roots)
    count = 0
    for z in (C(Q(a, 24), Q(b, 24)) for a, b in
              [(0, 0), (1, -1), (3, 0), (-1, 2), (8, -5), (-6, 9), (0, 12)]):
        b = blaschke(roots, z)
        check(b.sq() <= 1, "Schur bound")
        if z.sq() <= Q(1, 64):
            check(b.sq() <= Q(19, 22)**(2*n), "doubled-disk count")
        if z.sq() <= Q(1, 256):
            check(b.sq() <= Q(4, 5)**(2*n), "inner count")
        count += 1
    return count


def relative():
    # The omitted analytic factor is a polynomial with no zeros in
    # the working disk. The price has modulus |H| for this real family.
    a = C(Q(1, 6), Q(1, 5))
    roots = (a, a, a.bar(), a.bar())
    points = [a, a.bar(), ZERO, C(Q(-1, 3)), C(Q(1, 12), Q(-1, 4))]
    points += [a+C(Q(1, 2**j)) for j in range(3, 15)]
    count = 0
    for z in points:
        b = blaschke(roots, z)
        c = blaschke(roots, z.bar())
        h = C(Q(2)) + z
        A = h * b
        check(c == b.bar(), "reflection of conjugate multiset")
        check((A/h).sq() == b.sq(), "corrected absolute value")
        for P in (ONE, h, C(Q(2))*h, C(Q(5))*h):
            lhs = b.sq()*P.sq()
            rhs = 4*A.sq()
            raw = (P/h).sq() <= 4
            if b.sq():
                check((lhs <= rhs) == raw, "uncancelled relative comparison")
            elif P == C(Q(5))*h:
                check(lhs == rhs and not raw, "isolated-point negative control")
            count += 1
    check(blaschke(roots[:-1], a.bar()).sq() == 0, "a root alone misses multiplicity")
    z = a.bar()+C(Q(1, 100))
    check(blaschke(roots, z) != blaschke(roots[:-1], z), "lost multiplicity detected")
    return count


def chord():
    # Unit-free cross with a common analytic multiplier on both sectors.
    # Branch changes, vacuum terms and weighted differences have distinct roles.
    n = 0
    for u, v in [(Q(1, 16), Q(1, 11)), (Q(2), Q(5)), (Q(9, 2), Q(1, 3))]:
        for r, s in [(Q(-2), Q(1)), (Q(0), Q(4)), (Q(3), Q(3)), (Q(1), Q(-2))]:
            a, b = u*r, v*s
            for f, g in [(Q(1), Q(1)), (Q(3), Q(4)), (Q(5), Q(1, 6))]:
                B, D = u*f, v*g
                P, Qp = a*f, b*g
                check(B*Qp-D*P == f*g*(u*b-v*a) == B*D*(s-r), "cross scaling")
                check(a/u == P/B and b/v == Qp/D, "pointwise quotient")
                if r and f != g:
                    check(B*Qp-D*a != B*D*(s-r), "a single uncancelled multiplier")
                n += 1
    return n


def harnack():
    R = Q(2, 3)
    h = lambda t: (R+t)/(R-t)
    check(h(Q(1, 8)) == Q(19, 13) and h(Q(1, 2)) == 7, "two radii")
    check(h(Q(1, 8))*h(Q(1, 2)) == Q(133, 13), "two-stage transfer")
    # Positive harmonic real part of (R+z)/(R-z), tested in opposite directions.
    u = lambda z: ((C(R)+z)/(C(R)-z)).re
    x = C(Q(-1, 8))
    z = C(Q(1, 2))
    check(u(z) == Q(133, 13)*u(x), "sharp Harnack product")
    check(u(z) > 10*u(x), "insufficient Harnack cost")


seed = [C(Q(-2, 3)), C(Q(1, 32)), C(Q(1, 3), Q(-1, 4)),
        C(Q(-1, 5), Q(3, 5)), C(Q(1, 32)), ZERO]
cases = [tuple(seed[k % len(seed)] for k in range(n)) for n in range(18)]
cases += [(C(Q(1, 64)),)*n for n in range(1, 13)]
cases += [tuple(C(Q(k, 16*n)) for k in range(n)) for n in range(1, 13)]
nodes = sum(grid(roots) for roots in cases)
samples = sum(product_audit(roots) for roots in cases)
harnack()
print(f"PASS {nodes} real nodes, {samples} disk samples, {relative()} relative and "
      f"{chord()} common multiplier checks, sharp two-radius Harnack price")
