"""Integer checks for the half-line character kernel, its minors and fusion."""

from collections import Counter
from itertools import combinations
from math import comb


def walks(start, order, neighbors):
    rows = [Counter({start: 1})]
    for _ in range(order):
        counts = Counter()
        for vertex, count in rows[-1].items():
            for other in neighbors(vertex):
                counts[other] += count
        rows.append(counts)
    return rows


def single_neighbors(p):
    return [q for q in (p - 1, p + 1) if q > 0]


def ordered_neighbors(pair):
    i, j = pair
    return (new for new in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1))
            if 0 < new[0] < new[1])


def reflected_walks(p, d, order):
    def unconstrained(displacement):
        if abs(displacement) > order or (order - displacement) % 2:
            return 0
        return comb(order, (order + displacement) // 2)
    return unconstrained(d - p) - unconstrained(d + p)


def check_characters():
    dimensions = range(1, 9)
    pairs = list(combinations(dimensions, 2))
    order = 10
    rows = {p: walks(p, order, single_neighbors) for p in dimensions}
    for p in dimensions:
        for d in dimensions:
            for k in range(order + 1):
                assert rows[p][k][d] == reflected_walks(p, d, k)
                # Multiplying chi_p by chi_d gives each indicated character once.
                sectors = range(abs(p - d) + 1, p + d, 2)
                assert sum(rows[1][k][q] for q in sectors) == rows[p][k][d]

    count = 0
    for i, j in pairs:
        ordered = walks((i, j), order, ordered_neighbors)
        for p, d in pairs:
            for k in range(order + 1):
                coefficient = sum(comb(k, l) * (
                    rows[i][l][p] * rows[j][k-l][d] - rows[i][l][d] * rows[j][k-l][p])
                    for l in range(k + 1))
                assert coefficient == ordered[k][p, d] >= 0
                count += 1
    print("Ordered two-color Taylor coefficients:", count)


if __name__ == "__main__":
    check_characters()
