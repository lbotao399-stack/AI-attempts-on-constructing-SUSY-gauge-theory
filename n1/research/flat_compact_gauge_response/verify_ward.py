"""Exact coefficient reconstruction from the midpoint Ward constraints."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial
from pathlib import Path
import runpy

probes_module = runpy.run_path(str(Path(__file__).with_name("verify.py")))
directions = probes_module["probes"]()
AXES = range(4)
PAIRS = tuple(combinations_with_replacement(AXES, 2))
TRIPLES = tuple(combinations_with_replacement(AXES, 3))
COLUMNS = tuple((a, b) for a in PAIRS for b in PAIRS)
WARD_ROWS = tuple((a, j) for a in TRIPLES for j in AXES)


def constraints_matrix():
    rows = [[p[a] * p[b] * v[i] * v[j] for (a, b), (i, j) in COLUMNS]
            for p, v in directions]
    rows.extend([[0] * len(COLUMNS) for _ in WARD_ROWS])
    index = {key: k + len(directions) for k, key in enumerate(WARD_ROWS)}
    for col, (pair, (i, j)) in enumerate(COLUMNS):
        # Both derivative terms are present even when i == j.
        rows[index[tuple(sorted(pair + (i,))), j]][col] += 1
        rows[index[tuple(sorted(pair + (j,))), i]][col] += 1
    return rows


def invert(matrix):
    size = len(matrix)
    work = [list(map(Fraction, row)) + [Fraction(i == j) for j in range(size)]
            for i, row in enumerate(matrix)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if work[i][col])
        work[col], work[pivot] = work[pivot], work[col]
        divisor = work[col][col]
        work[col] = [x / divisor for x in work[col]]
        for i in range(size):
            if i != col and work[i][col]:
                multiplier = work[i][col]
                work[i] = [a - multiplier * b for a, b in zip(work[i], work[col])]
    assert all(row[:size] == [int(i == j) for j in range(size)]
               for i, row in enumerate(work))
    return [row[size:] for row in work]


def check_winding_example(period):
    # The Hessian of a scalar function of one periodic Polyakov angle is
    # constant on a line. Its nonzero zero-mode and all boundary lifts survive.
    response = defaultdict(Fraction)
    for residue in range(period):
        reps = probes_module["lifts"]((0,), (residue,), (period,))
        for (r,) in reps:
            response[r] += Fraction(1, len(reps))
    defect = {z: response.get(z - 1, 0) - response.get(z, 0)
              for z in range(min(response), max(response) + 2)}
    assert any(defect.values())
    assert all(sum(value for z, value in defect.items() if z % period == k) == 0
               for k in range(period))
    # D(k) = exp(-ik/2) sum d(z) exp(ikz) = H(k) 2i sin(k/2).
    # Write expansions using the formal variable u = ik.
    h0 = sum(response.values())
    h2 = sum(n * r**2 for r, n in response.items()) / 2
    d1, d3 = [sum(n * (z - Fraction(1, 2))**k for z, n in defect.items()) / factorial(k)
              for k in (1, 3)]
    assert h0 == period and d1 == h0
    assert d3 == h2 + h0 / 24 and d3 != h2



def main():
    matrix = constraints_matrix()
    assert len(matrix) == 100 and len(COLUMNS) == 100
    inverse = invert(matrix)
    # Verify the inverse against each Ward unit column using the original matrix.
    for j in range(20, 100):
        image = [sum(a * inverse[k][j] for k, a in enumerate(row) if a)
                 for row in matrix]
        assert image == [int(j == i) for i in range(100)]
    ward_norm = max(sum(abs(row[j]) for row in inverse) for j in range(20, 100))
    assert ward_norm == Fraction(19, 2)
    for period in (3, 4, 5, 6, 7):
        check_winding_example(period)
    print("Five winding Hessians verified, including the cubic zero-mode term")
    print("100 x 100 matrix has exact rank 100; all 80 Ward inverse columns verified")
    print("Ward-column inverse l1 norm =", ward_norm)


if __name__ == "__main__":
    main()
