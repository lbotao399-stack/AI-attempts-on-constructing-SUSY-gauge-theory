"""Exact rational normalized-quotient fixture; not a physical W5 certificate."""
from fractions import Fraction as Q

P = [Q(1, 6), Q(1, 3), Q(1, 2)]
MASK = [1, 0, 0]
F = [(2, 5, -2, 3), (11, 4, 7, 9), (-4, 5, 5, 2)]  # value, a, b, ab
K = [-1, 1, 0]  # ordered YX with W=(i*sigma_z,-i*sigma_z,I)


def mean(x):
    return sum(p * v for p, v in zip(P, x))


def cov(x, y):
    return mean([u * v for u, v in zip(x, y)]) - mean(x) * mean(y)


def normalized_jets(sa, sb, k):
    g, ga, gb, gab = ([row[j] * mask for row, mask in zip(F, MASK)] for j in range(4))
    mixed_density = [a * b + c for a, b, c in zip(sa, sb, k)]
    da, db, dab = mean(sa), mean(sb), mean(mixed_density)
    # Explicit polynomial division modulo a²=b²=0.
    n0 = mean(g)
    na = mean([u + x * a for u, x, a in zip(ga, g, sa)])
    nb = mean([u + x * b for u, x, b in zip(gb, g, sb)])
    nab = mean([u + a1 * b + b1 * a + x * c
                for u, a1, b1, a, b, x, c in zip(gab, ga, gb, sa, sb, g, mixed_density)])
    quotient = nab - da * nb - db * na + (2 * da * db - dab) * n0
    centered = [c + (a - da) * (b - db) for a, b, c in zip(sa, sb, k)]
    cumulants = mean(gab) + cov(ga, sb) + cov(gb, sa) + cov(g, centered)
    assert quotient == cumulants
    return quotient


z = [0, 0, 0]
assert normalized_jets(z, z, K) == Q(1, 9)
assert normalized_jets(z, z, z) == Q(1, 2)
assert normalized_jets(z, z, [-x for x in K]) == Q(8, 9)
general = normalized_jets([2, -1, 3], [-2, 4, -1], K)
assert general != normalized_jets([2, -1, 3], [-2, 4, -1], z)
print("ordered_SU2_score_contact = 1/9; omitted = 1/2; interchanged = 8/9")
print("nonzero_score_quotient_equals_cumulants =", general)
