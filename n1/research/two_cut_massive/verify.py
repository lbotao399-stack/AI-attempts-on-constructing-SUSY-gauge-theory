"""Exact finite-chain check of a double-cut Majorana partition ratio with sources."""

from fractions import Fraction as F
from functools import lru_cache


N = 8  # Four sites, two ordered Majorana components per site.
FULL = (1 << N) - 1


def chain(cut_left, cut_right):
    """D = M tensor I_2. Switch off edges 0--1 and 2--3 independently."""
    active_edges = [not cut_left, True, not cut_right]
    d = [[4 * int(i == j) for j in range(N)] for i in range(N)]
    for site, active in enumerate(active_edges):
        if active:
            for spin in range(2):
                i = 2 * site + spin
                d[i][i + 2] = d[i + 2][i] = -1
    # Real symmetric D has Gershgorin lower bound 2 in every cut configuration.
    assert all(d[i][i] - sum(abs(x) for j, x in enumerate(d[i]) if j != i) >= 2
               for i in range(N))
    # C = I_4 tensor [[0,1],[-1,0]]. Multiplication by C exchanges adjacent rows.
    a = [[(-1) ** (i % 2) * d[i ^ 1][j] for j in range(N)] for i in range(N)]
    assert all(a[i][j] == -a[j][i] for i in range(N) for j in range(N))
    return a


def inverse_and_det(a):
    n = len(a)
    rows = [[F(x) for x in row] + [F(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    det = F(1)
    for col in range(n):
        pivot = next(i for i in range(col, n) if rows[i][col])
        if pivot != col:
            rows[pivot], rows[col] = rows[col], rows[pivot]
            det = -det
        scale = rows[col][col]
        det *= scale
        rows[col] = [x / scale for x in rows[col]]
        for i in range(n):
            if i != col and rows[i][col]:
                factor = rows[i][col]
                rows[i] = [x - factor * y for x, y in zip(rows[i], rows[col])]
    return [row[n:] for row in rows], det


def wedge_sign(left, right):
    """Sign sorting the concatenation of two ascending disjoint index sets."""
    inversions = sum(bin(right & ((1 << i) - 1)).count("1")
                     for i in range(N) if left & (1 << i))
    return (-1) ** inversions


def multiply(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if not a & b:
                result[a | b] = result.get(a | b, 0) + wedge_sign(a, b) * x * y
    return {mask: x for mask, x in result.items() if x}


def berezin_coefficients(a):
    """Integrate exp(psi A psi / 2 + sum eta_i psi_i), ordered psi_0 ... psi_7."""
    @lru_cache(None)
    def pfaffian(indices):
        if not indices:
            return 1
        i, *tail = indices
        return sum((-1) ** p * a[i][j] * pfaffian(tuple(tail[:p] + tail[p + 1:]))
                   for p, j in enumerate(tail))

    coefficients = {}
    for mask in range(FULL + 1):
        degree = bin(mask).count("1")
        if degree % 2:
            continue
        rest = FULL ^ mask
        indices = tuple(i for i in range(N) if rest & (1 << i))
        value = (-1) ** (degree // 2) * wedge_sign(mask, rest) * pfaffian(indices)
        if value:
            coefficients[mask] = value
    return coefficients


def check():
    keys = [(0, 0), (1, 0), (0, 1), (1, 1)]
    sources, inverse = {}, {}
    for key in keys:
        a = chain(*key)
        sources[key] = berezin_coefficients(a)
        inverse[key], determinant = inverse_and_det(a)
        pf = sources[key][0]
        assert pf > 0 and pf * pf == determinant

    # Z11 Z00 / (Z10 Z01) = r exp(sum_{i<j} eta_i Delta(A^-1)_ij eta_j).
    weights = (1, -1, -1, 1)
    prefactor = F(sources[1, 1][0] * sources[0, 0][0],
                  sources[1, 0][0] * sources[0, 1][0])
    ratio = {0: prefactor}
    for i in range(N):
        for j in range(i + 1, N):
            entry = sum(w * inverse[k][i][j] for w, k in zip(weights, keys))
            if entry:
                ratio = multiply(ratio, {0: 1, (1 << i) | (1 << j): entry})
    # The denominator has a nonzero constant term, so this checks the unique quotient.
    direct = multiply(sources[1, 1], sources[0, 0])
    denominator = multiply(sources[1, 0], sources[0, 1])
    assert multiply(ratio, denominator) == direct
    quartics = [x for mask, x in ratio.items() if bin(mask).count("1") == 4]
    assert prefactor != 1 and quartics
    print(f"PASS: {FULL + 1} coefficients, source-free ratio {prefactor}, "
          f"{len(quartics)} nonzero quartics; four positive Pfaffians verified.")


def check_averaging():
    """Two equiprobable backgrounds. At each, the two cut weights factor exactly."""
    values = (1, 2)
    mean_weight = F(sum(values), 2)
    joint_weight = F(sum(x * x for x in values), 2)
    covariance = joint_weight - mean_weight ** 2
    averaged_ratio = joint_weight / mean_weight ** 2
    assert covariance == F(1, 4) and averaged_ratio == F(10, 9)
    print(f"PASS: toy background covariance {covariance}, "
          f"ratio of averaged partition functions {averaged_ratio}.")


if __name__ == "__main__":
    check()
    check_averaging()
