"""Exact algebra for the source-conditioned supplier exclusion.

This is not a lattice simulation, Haar integration, or proof of source asymptotics.
Run: python -I -B outputs/verify_negative_supplier.py
Only Python's standard library is used; no files are written.
"""

from fractions import Fraction as F
from itertools import product


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


checks = 0


def check(condition):
    global checks
    assert condition
    checks += 1


# Source normalization: C = 4 b0; the older numerator coefficients are
# (32 mu + 336) b0^2 and 32 b0^2, divided here by C^2.
check(F(336, 16) == 21)
check(F(32, 16) == 2)
check(F(336, 32) == F(21, 2))

# PhysicalWard d = s + 2 tau gives exactly the original signed numerator.
# The examples check arithmetic only, not realizability by a Wilson ensemble.
for entries in product((F(-2), F(0), F(1, 3)), repeat=6):
    c, tau, s = entries[:2], entries[2:4], entries[4:]
    d = tuple(s[i] + 2 * tau[i] for i in range(2))
    p = s[1] * tau[0] - s[0] * tau[1]
    check(det(tau, d) == p)
    for z in (F(1, 3), F(2)):
        sh = tuple(z * v for v in s)
        th = tuple(z * v for v in tau)
        ch = tuple(z * v for v in c)
        check(sh[1] * th[0] - sh[0] * th[1] == z * z * p)
        check(det(ch, th) == z * z * det(c, tau))
    if det(c, tau):
        mass = p / det(c, tau)
        check(p == det(c, tau) * mass)

# The numerator product is multiaffine in D, M and r, so its extrema
# over this box occur at vertices. These are exact interval endpoints.
eta = F(1, 4)
q = F(1, 4)
lower = (2 - eta) * (F(21, 2) - eta - q)
upper = (2 + eta) * (F(21, 2) + eta)
check(lower == F(35, 2))
check(upper == F(387, 16))
for D, M, r in product((2 - eta, 2 + eta),
                       (F(21, 2) - eta, F(21, 2) + eta), (-q, F(0))):
    check(lower <= D * (M + r) <= upper)
    check(M + r >= 10)

# General enclosure and its sharp vertices, with nonnegative error budgets.
for ed, em, qm in product((F(0), F(1, 8), F(1, 4)), repeat=3):
    lo = (2 - ed) * (F(21, 2) - em - qm)
    hi = (2 + ed) * (F(21, 2) + em)
    for D, M, r in product((2-ed, 2+ed),
                           (F(21, 2)-em, F(21, 2)+em), (-qm, F(0))):
        check(lo <= D * (M + r) <= hi)

# 4 g^2 C = 18/(beta pi^2), since g^2=4/beta and C=9/(8 pi^2).
amplitude = 4 * 4 * F(9, 8)
check(amplitude == 18)
check(amplitude**2 * lower == 5670)
check(amplitude**2 * upper == F(31347, 4))
check(amplitude**2 * F(7, 4) == 567)

# Clock assumptions: R=o(beta^(1/56)) implies R^4/beta -> 0.
# R^4/beta = (R/beta^(1/56))^4 beta^(-13/14).
check(4 * F(1, 56) - 1 == -F(13, 14))
check(8 * F(1, 64) == F(1, 8))

# The fixed lower face m=-1/2592 is outside every allowed strip once
# beta >= 49896/25, equivalently log N >= 12474/25.
check(F(77, 100) * 2592 == F(49896, 25))
check(F(49896, 25) / 4 == F(12474, 25))

print(f"PASS: {checks} exact rational checks; no floats or external dependencies")
print("P/Z^2 scale limit: 21; certified enclosure: [35/2, 387/16]")
print("Scope: supplier's shrinking mass strip and mesoscopic clocks only")
print("Physical fixed-negative endpoint at R=N/3: NOT certified")
