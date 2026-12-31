"""Exact arithmetic checks; not a Lean replay or a lattice simulation."""
from fractions import Fraction as F
from math import isqrt

checks = 0


def check(statement):
    global checks
    assert statement
    checks += 1


def minimum_square_cutoff(t):
    """Smallest positive integer n with n*n > the nonnegative rational t."""
    n = isqrt(t.numerator // t.denominator) + 1
    check(F(n*n) > t and F((n-1)**2) <= t)
    return n


# Normalize sqrt(d) to one: a=Amax/sqrt(d), t=tau/sqrt(d).
check(F(4, 9) - F(1, 4) == F(7, 36))
check(2 * (F(2, 9) + F(1, 32)) == F(73, 144))
check(F(73, 144) - F(1, 4) == F(37, 144))
check(F(9, 8) < 2)
check(F(27, 32) < 2)
for cap_top in (F(1), F(9, 8), F(3)):
    for cap_below in (F(1, 100), F(1, 2), F(2)):
        for allowance in (F(1, 1000), F(1, 4), F(3)):
            a = 2 * (cap_top + cap_below) * (1 + allowance)
            check(a > 2)
            old = (32 * a).numerator // (32 * a).denominator + 1
            check(old >= 65 and F(old) > 32 * a)
            for t in (F(1, 10**6), F(1, 32), F(1)):
                check(2*(a/9+t) > F(4, 9) > F(1, 4))
            sharp = minimum_square_cutoff(32*a/3)
            check(sharp >= 5)
for a in (F(1, 100), F(3, 32), F(27, 32), F(1), F(9, 8), F(2), F(201, 100), F(100)):
    fixed = minimum_square_cutoff(32*a/3)
    for L in range(1, 70):
        fine_fixed = 2*(a/(L*L)+F(1, 32)) < F(1, 4)
        check(fine_fixed == (F(L*L) > 32*a/3))
        check(fine_fixed == (L >= fixed))
        slack = F(1, 8) - a/(L*L)
        check((slack > 0) == (F(L*L) > 8*a))
        if slack > 0:
            t = slack/2
            check(t > 0 and 2*(a/(L*L)+t) < F(1, 4))
# Negative controls: strict endpoint excluded; abstract smaller A can work.
check(2*(F(27, 32)/9+F(1, 32)) == F(1, 4))
check(F(1, 8)-F(9, 8)/9 == 0)
a = F(1)
t = (F(1, 8)-a/9)/2
check(2*(a/9+t) < F(1, 4))
print(f'PASS: {checks} exact integer/rational checks')
print('Constructed witness: Amax/sqrt(d) > 2')
print('L=3, arbitrary positive tau: fine lhs > 4/9; margin above 1/4 = 7/36')
print('L=3, source tau=sqrt(d)/32: fine lhs > 73/144; margin = 37/144')
print('Source linear cutoff >= 65; sharpened fine-only cutoff >= 5')
print('No claim of physical impossibility, Cash admission, or Lean compilation.')
