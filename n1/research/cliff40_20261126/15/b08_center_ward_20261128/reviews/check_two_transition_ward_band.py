"""Exact two-history shift inequalities with signed off-diagonal open kernels."""

from fractions import Fraction
from itertools import product


def variation(eigenvalues, sink, source, time, period, padding):
    """Return the signed contributions and their individual transfer ratios."""
    return [
        (left / right,
         sink[i][j] * source[j][i] * left ** (period - 2 * padding - time)
         * right ** time)
        for i, left in enumerate(eigenvalues)
        for j, right in enumerate(eigenvalues)
    ]


eigenvalues = [Fraction(5, 6), Fraction(2, 3), Fraction(1, 5)]
first_sink = [[2, -1, 3], [3, 1, -2], [-3, -4, 2]]
second_sink = [[-2, 1, 1], [-1, 2, 3], [1, 0, -1]]
source = [[1, 3, -1], [-2, 2, 1], [2, -1, 4]]
cutoff = Fraction(4)
tested = 0
for period in (36, 39):
    center = period // 3
    shift = period // 6
    for offsets in product((-1, 0, 1), repeat=2):
        times = [center + offset for offset in offsets]
        pair = [variation(eigenvalues, sink, source, time, period, padding)
                for sink, time, padding in zip([first_sink, second_sink], times, [1, 2])]
        discarded = Fraction()
        bound = Fraction()
        for directions in product((-1, 1), repeat=2):
            shifted = [
                variation(eigenvalues, sink, source, time + direction * shift, period, padding)
                for sink, time, padding, direction in
                zip([first_sink, second_sink], times, [1, 2], directions)
            ]
            bound += cutoff ** (-shift) * (
                sum(abs(value) for _, value in shifted[0])
                * sum(abs(value) for _, value in shifted[1])
            )
            for i, (first_ratio, first_value) in enumerate(pair[0]):
                for j, (second_ratio, second_value) in enumerate(pair[1]):
                    ratios = (first_ratio, second_ratio)
                    if directions != tuple(-1 if ratio >= 1 else 1 for ratio in ratios):
                        continue
                    joint_ratio = max(first_ratio, 1 / first_ratio) * max(second_ratio, 1 / second_ratio)
                    if joint_ratio <= cutoff:
                        continue
                    weighted = first_value * second_value
                    shifted_weighted = shifted[0][i][1] * shifted[1][j][1]
                    assert weighted * joint_ratio ** shift == shifted_weighted
                    discarded += weighted
                    tested += 1
        assert abs(discarded) <= bound

print(f"Verified {tested} discarded signed transition pairs across two thermal "
      "periods, all nine centered-difference shifts and both source paddings.")
