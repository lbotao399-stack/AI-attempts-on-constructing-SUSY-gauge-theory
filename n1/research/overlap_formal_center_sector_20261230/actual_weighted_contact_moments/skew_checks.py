"""Run python3 -I -B skew_checks.py.  All arithmetic is exact.

At main 2132234d97c878a75827fbc268fe8642d228f42d the ordinary
source atom is in overlap_d11_nonexact_center_flux_20261226/sources.md
after (16), with the projection estimate (21) and separate pressure clip.
The skew splitting uses overlap_adjoint_20261205/overlap_clover_bands_dec23.md
(2).  The raw mass polynomial is the single oriented spectral product of
actual_spectral_mass/Power.lean and Factor.lean, with q = sigma squared.

The fixtures are finite skew normal forms, without an assertion that any
particular link field realizes a listed spectrum. The quadratures exercise
the weighted inequalities and do not estimate Haar probabilities.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
import json

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

zero, one = F(0), F(1)
counts = Counter()


def spectrum(r, interior, edge):
    """One zero per kernel skew pair and two slots per interior doublet."""
    assert all(0 < s < 1 for s in interior)
    slots = (zero,) * r + tuple(sorted(interior * 2)) + (one,) * edge
    c = [zero] * r + [one]
    for s in interior:
        q = s * s
        out = [zero] * (len(c) + 2)
        for j, v in enumerate(c):
            out[j] += q * v
            out[j + 2] += (1 - q) * v
        c = out
    assert sum(c) == 1 and min(c) >= 0
    assert c[r] == prod(s**2 for s in interior)
    assert all(v == 0 for j, v in enumerate(c) if j < r or (j - r) % 2)
    # The square is the restored determinant, also at m=0 and m<0.
    for m in (zero, one, F(-2, 3), F(5, 11), F(7, 3)):
        p = sum(v * m**j for j, v in enumerate(c))
        assert p**2 == prod(s**2 + (1 - s**2) * m**2 for s in slots)
    return slots, dict(enumerate(c))


def selections(n, t):
    return combinations(range(n), t)


def check_omissions(r, interior, edge, u):
    slots, c = spectrum(r, interior, edge)
    n = len(slots)
    assert 0 < u <= F(1, 2)
    clip = F(1, 17)
    clipped = prod(max(s, clip) for s in slots)
    for t in range(n + 1):
        for chosen in selections(n, t):
            low = sum(slots[i] <= u for i in chosen)
            omitted = prod(s for i, s in enumerate(slots) if i not in chosen)
            assert omitted * clip**t <= clipped
            counts["subsets"] += 1
            if any(i not in chosen for i in range(r)):
                assert omitted == 0
                counts["missing_zero"] += 1
                continue
            assert 0 < omitted and r <= low <= t
            first = prod(slots[low:])
            assert omitted * u**(t - low) <= first
            power = low - r
            if power % 2:
                # A partially removed doublet leaves exactly one sigma.
                assert slots[low - 1] == slots[low] <= u
                assert first**2 == prod(slots[low - 1:]) * prod(slots[low + 1:])
                assert c.get(low, zero) == 0
                rhs = c[low - 1] * c[low + 1]
                counts["adjacent"] += 1
            else:
                rhs = c[low] ** 2
                counts["same_degree"] += 1
            assert first**2 * (1 - u*u)**power <= rhs
            assert omitted**2 * u**(2*(t - low)) * (1 - u*u)**power <= rhs


def determinant(rows):
    """Exact elimination with row swaps."""
    a = [list(row) for row in rows]
    d = one
    for j in range(len(a)):
        pivot = next((i for i in range(j, len(a)) if a[i][j]), None)
        if pivot is None:
            return zero
        if pivot != j:
            a[pivot], a[j] = a[j], a[pivot]
            d = -d
        d *= a[j][j]
        for i in range(j + 1, len(a)):
            q = a[i][j] / a[j][j]
            for k in range(j + 1, len(a)):
                a[i][k] -= q * a[j][k]
    return d


def pfaffian(a):
    """First-row matching recursion independent of the slot expansion."""
    @lru_cache(None)
    def pf(idx):
        if not idx:
            return one
        i = idx[0]
        return sum(((-1)**(j + 1) * a[i][idx[j]] * pf(idx[1:j] + idx[j+1:])
                    for j in range(1, len(idx)) if a[i][idx[j]]), zero)
    return pf(tuple(range(len(a))))


def orientation(slots):
    """Reverse one kernel coordinate only at a vacuum zero."""
    return -1 if slots[0] == 0 else 1


def bordered(slots, rows, root_a):
    """A reflected kernel basis tests the cancellation of its determinant."""
    n, k = len(slots), len(rows)
    sign = orientation(slots)
    a = [[zero] * (2*n + k) for _ in range(2*n + k)]
    for j, s in enumerate(slots):
        v = sign*s if j == 0 else s
        a[2*j][2*j+1], a[2*j+1][2*j] = v, -v
    for i, row in enumerate(rows):
        for j, x in enumerate(row):
            v = root_a * (sign*x if j == 0 else x)
            a[j][2*n+i], a[2*n+i][j] = v, -v
    return pfaffian(a)


def adjacent_witness():
    u = F(1, 3)
    slots, c = spectrum(1, (u,), 1)
    # The first four columns select the kernel pair and half a doublet.
    rows = [[F(i == j) for j in range(8)] for i in range(4)]
    atom = abs(bordered(slots, rows, one))
    assert atom == u and c[2] == 0 and c[1] == F(1, 9) and c[3] == F(8, 9)
    assert atom**2 * (1 - u**2) == c[1] * c[3] < atom**2
    return {"t": 2, "low": 2, "atom": str(atom),
            "adjacent_and_middle": [str(c[j]) for j in (1, 2, 3)]}


def check_quadrature(fixtures):
    """Cauchy bounds on an unnormalized atomic measure, separated by parity."""
    u, root_gap, delta, root_a = F(5, 13), F(12, 13), F(1, 4), F(1, 3)
    assert root_gap**2 == 1 - u**2
    a = root_a**2
    n = 4
    z = defaultdict(F)
    totals = defaultdict(F)
    for weight, r, interior, edge in fixtures:
        slots, c = spectrum(r, interior, edge)
        assert weight >= 0 and len(slots) == n
        for k, value in c.items():
            z[k] += weight * value
        for t in range(n + 1):
            # Dense signed Cauchy rows in the skew coordinates V * conjugate(Q).
            rows = [[(-1)**(j // 2 if j % 2 else 0)
                     * (delta if slots[j//2] <= u else one) / (i + j + 2)
                     for j in range(2*n)] for i in range(2*t)]
            for row in rows:
                assert sum(x*x for x in row) <= 1
                assert sum(x*x for j, x in enumerate(row)
                           if slots[j//2] <= u) <= delta**2
            energy = [sum(row[2*j]**2 + row[2*j+1]**2 for row in rows) / F(2)
                      for j in range(n)]
            paired = defaultdict(F)
            grouped = defaultdict(F)
            absolute = defaultdict(F)
            for chosen in selections(n, t):
                labels = tuple(slots[i] for i in chosen)
                low = sum(s <= u for s in labels)
                cols = [j for i in chosen for j in (2*i, 2*i+1)]
                d = determinant([[row[j] for j in cols] for row in rows])
                assert abs(d) <= prod(energy[i] for i in chosen)
                paired[low] += abs(d)
                complement = prod(s for i, s in enumerate(slots) if i not in chosen)
                atom = orientation(slots) * (-a)**t * d * complement
                grouped[labels] += atom
                absolute[low] += abs(atom)
            check = bordered(slots, rows, root_a)
            assert sum(grouped.values()) == check
            if t == 0:
                assert check == c[0]
            assert sum(map(abs, grouped.values())) <= sum(absolute.values())
            counts["bordered_pfaffians"] += 1
            for low in range(t + 1):
                bound = F(t**t, factorial(low)*factorial(t-low)) * delta**(2*low)
                assert paired[low] <= bound
                totals[t, low, (low-r) % 2] += weight * absolute[low]
                counts["column_sums"] += 1
    # Checking the two nonnegative pieces separately also bounds their sum.
    for t in range(n + 1):
        for low in range(t + 1):
            scale = (F(t**t, factorial(low)*factorial(t-low))
                     * delta**(2*low) * (a/u)**(t-low) / root_gap**low)
            assert totals[t, low, 0] <= scale * a**low * z[low]
            if low == 0:
                assert totals[t, low, 1] == 0
            else:
                assert totals[t, low, 1]**2 <= (scale**2 * a**(low-1) * z[low-1]
                                               * a**(low+1) * z[low+1])
            counts["moment_cells"] += 1


def main():
    mixed = (F(1, 31), F(1, 5), F(1, 3), F(4, 5))
    for case in [(0, (), 0), (0, (), 4), (4, (), 0), (1, (), 3),
                 (0, mixed, 2), (1, mixed, 1), (2, mixed, 0),
                 (3, (F(1, 2), F(1, 2), F(5, 6)), 1)]:
        for u in (F(1, 2), F(1, 3), F(1, 7), F(1, 32)):
            check_omissions(*case, u)
    even = [(F(2, 7), 0, (F(1, 6), F(3, 4)), 0),
            (F(3, 4), 0, (F(1, 7), F(5, 13)), 0),
            (F(9, 5), 2, (F(1, 9),), 0)]
    odd = [(F(5, 11), 1, (F(1, 8),), 1), (F(8, 7), 1, (F(1, 3),), 1),
           (F(1, 6), 3, (), 1)]
    for group in (even, odd, even + odd, [(zero, 2, (F(5, 13),), 0)]):
        check_quadrature(group)
    print(json.dumps({"counts": counts, "witness": adjacent_witness()}, sort_keys=True))


if __name__ == "__main__":
    main()
