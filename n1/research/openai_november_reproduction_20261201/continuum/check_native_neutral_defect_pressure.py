"""Rational two-level repeated-projection and neutral-defect checks."""

from fractions import Fraction as Q


def mm(a, b):
    return [[sum(a[i][r] * b[r][j] for r in (0, 1)) for j in (0, 1)] for i in (0, 1)]


def mp(a, n):
    x = [[Q(1), Q(0)], [Q(0), Q(1)]]
    for _ in range(n):
        x = mm(x, a)
    return x


def tr(a):
    return a[0][0] + a[1][1]


checks = 0
for z in (Q(1, 5), Q(1, 2), Q(4, 5)):
    # Rational rank-one projection, not commuting with unequal X.
    w = (1-z*z)/(1+z*z)
    v = 2*z/(1+z*z)
    for x in (Q(1, 9), Q(1, 3), Q(4, 5), Q(1)):
        for n in (6, 12, 18, 24):
            den = 1+x**n
            q = (w*w+v*v*x**n)/den
            for k in (1, 2, 3, 6):
                ell = n//k
                for t in (Q(0), Q(1, 3), Q(2, 3), Q(1)):
                    # Cyclic trace avoids fractional powers of the diagonal.
                    m = [[1-t*w*w, -t*w*v*x**ell],
                         [-t*w*v, (1-t*v*v)*x**ell]]
                    ratio = tr(mp(m, k))/den
                    assert (1-t*q)**k <= ratio <= 1-(1-(1-t)**k)*q
                    checks += 2
                    if t == 1:
                        assert ratio == ((v*v+w*w*x**ell)**k)/den
                        checks += 1
print(f"{checks} exact neutral-defect pressure inequalities passed")
