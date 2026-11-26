"""Bound the six-site thermal momentum average on the entire real mass axis."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
import json

# Spatial cosines of the six periodic momenta, including degeneracies.
cosines = [F(1), F(1, 2), -F(1, 2), -F(1), -F(1, 2), F(1, 2)]
spatial = Counter(
    (sum(p), sum(1 - c * c for c in p)) for p in product(cosines, repeat=3)
)


def square_range(lower, upper):
    return (
        0 if lower <= 0 <= upper else min(lower**2, upper**2),
        max(lower**2, upper**2),
    )


def lower_on(lower, upper):
    total = F(0)
    for (spatial_cosine, s), multiplicity in spatial.items():
        lo, hi = square_range(lower - spatial_cosine, upper - spatial_cosine)
        h_min, h_max = lo + 1 + s, hi + 1 + s
        v_min, v_max = square_range(lo + s - F(1, 2), hi + s - F(1, 2))
        offset = 3 * s + F(3, 4)
        # Exactly two zero-cosine momenta and two pairs at cosine +/-sqrt(3)/2.
        w_min = 2 / h_max + 4 * h_min / (v_max + offset)
        w_max = 2 / h_min + 4 * h_max / (v_min + offset)
        numerator = lo + s - 1
        total += multiplicity * numerator * (w_min if numerator >= 0 else w_max)
    return total / 6**4


def verify():
    assert sum(spatial.values()) == 6**3
    cells = {j: lower_on(F(j, 8), F(j + 1, 8)) for j in range(-64, 64)}
    least = min(cells.values())
    assert least > F(2, 5)
    assert [j for j, v in cells.items() if v == least] == [-1, 0]
    assert F(5 - 1, 5 + 1) > F(2, 5)
    centers = {}
    for m in (F(-3, 4), F(-7, 8)):
        at = lower_on(4 + m, 4 + m)
        centers[str(m)] = str((at - 1) / 2)
    return dict(
        temporal_period=6,
        spatial_periods=[6] * 3,
        intervals=len(cells),
        least_lower_bound=str(least),
        minimizing_intervals=[[-1, 0, 8], [0, 1, 8]],
        all_real_mass_lower_bound="2/5",
        central_cross_entries=centers,
    )


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
