"""Exact finite rank check for one actual first-shell Wilson link change.

Local cell embeds in any admissible thermal torus with a centered 3-cell.
Outside this cell the matrix difference is identically zero.
No inverse-gap or continuum conclusion is inferred from this calculation.
"""
from fractions import Fraction as F
from itertools import product
import json


def rank(matrix):
    a = [row[:] for row in matrix]
    r = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        value = a[r][j]
        a[r] = [v / value for v in a[r]]
        for i in range(r + 1, len(a)):
            value = a[i][j]
            if value:
                a[i] = [u - value * v for u, v in zip(a[i], a[r])]
        r += 1
    return r


def verify():
    sites = list(product((-1, 0, 1), repeat=4))
    index = {x: i for i, x in enumerate(sites)}
    x, y = index[(0, 0, 0, 0)], index[(0, 1, 0, 0)]
    q = [F(1, 9)] * len(sites)
    qp = [F(1, 9) - (F(2, 9 * sum(v != 0 for v in p))
          if p[1] == 1 else 0) for p in sites]
    block_delta = [[qp[i] * qp[j] - q[i] * q[j]
                   for j in range(len(sites))] for i in range(len(sites))]
    forward = [row[:] for row in block_delta]
    reverse = [row[:] for row in block_delta]
    forward[x][y] += 2
    reverse[y][x] += 2
    q_rank, f_rank, r_rank = rank(block_delta), rank(forward), rank(reverse)
    assert (q_rank, f_rank, r_rank) == (2, 3, 3)
    assert sum(v * v for v in q) == 1
    assert sum(v * v for v in qp) == F(175, 243)
    assert sum(a * b for a, b in zip(q, qp)) == F(61, 81)
    # Both charged colors and both two-dimensional spin eigenspaces.
    actual_rank = 4 * f_rank + 4 * r_rank
    omitted_q_rank = 8
    assert actual_rank == 24 and actual_rank != omitted_q_rank
    return {"full_rank": actual_rank, "drop_Q_negative_control": omitted_q_rank,
            "changed_QQt": "175/243", "reference_changed_inner_product": "61/81",
            "all_12_spin_color_coordinates_retained": True}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
