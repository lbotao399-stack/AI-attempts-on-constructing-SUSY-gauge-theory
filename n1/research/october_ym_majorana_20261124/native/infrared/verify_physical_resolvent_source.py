"""Exact bordered-Pfaffian check of the finite source Gaussian factor."""

from functools import lru_cache
from itertools import combinations

import sympy as s


def pfaffian(matrix):
    @lru_cache(None)
    def pf(indices):
        if not indices:
            return s.Integer(1)
        return sum(
            (-1) ** (position + 1) * matrix[indices[0], indices[position]]
            * pf(indices[1:position] + indices[position + 1:])
            for position in range(1, len(indices))
        )

    return s.expand(pf(tuple(range(matrix.rows))))


def coefficient(operator, rows, indices):
    selected = rows[list(indices), :] if indices else s.zeros(0, rows.cols)
    bordered = operator.row_join(selected.T).col_join(
        (-selected).row_join(s.zeros(len(indices)))
    )
    return pfaffian(bordered)


def indices_of_even_degree(rank):
    return [
        indices
        for degree in range(0, rank + 1, 2)
        for indices in combinations(range(rank), degree)
    ]


def check(operator, rows, mu):
    full = indices_of_even_degree(rows.rows)
    identity = s.eye(operator.rows)
    filt = (mu**2 * (operator.H * operator + mu**2 * identity).inv()).applyfunc(s.expand)
    contact = ((identity - filt**2) * operator.pinv()).applyfunc(s.simplify)
    assert contact.T == -contact
    filtered = (rows * filt).applyfunc(s.expand)
    source_contact = (rows * contact * rows.T).applyfunc(s.expand)
    gaussian = {indices: pfaffian(source_contact.extract(indices, indices)) for indices in full}
    low = {indices: coefficient(operator, filtered, indices) for indices in full}
    original = {indices: coefficient(operator, rows, indices) for indices in full}
    for indices in full:
        value = 0
        for left in full:
            if not set(left).issubset(indices):
                continue
            right = tuple(index for index in indices if index not in left)
            inversions = sum(i > j for i in left for j in right)
            value += (-1)**inversions * gaussian[left] * low[right]
        assert s.simplify(original[indices] - value) == 0
        sign = (-1) ** (len(indices) // 2)
        left_source_value = 0
        for left in full:
            if not set(left).issubset(indices):
                continue
            right = tuple(index for index in indices if index not in left)
            inversions = sum(i > j for i in left for j in right)
            gaussian_sign = (-1) ** (len(left) // 2)
            filtered_sign = (-1) ** (len(right) // 2)
            left_source_value += (
                (-1)**inversions * gaussian_sign * gaussian[left]
                * filtered_sign * low[right]
            )
        assert s.simplify(sign * original[indices] - left_source_value) == 0
    return len(full), sum(value != 0 for value in original.values())


if __name__ == "__main__":
    spin = s.Matrix([[0, 1], [-1, 0]])
    unitary = s.eye(6)
    for a, b in ((0, 4), (1, 2), (2, 5), (3, 4)):
        phase = s.eye(6)
        phase[a, a] = phase[b, b] = s.Rational(3, 5)
        phase[a, b] = phase[b, a] = s.I * s.Rational(4, 5)
        unitary = unitary * phase
    rows = s.Matrix(6, 6, lambda i, j: int(i + 1 == j) * s.I + int(i == j) + int(j == 0))
    totals = []
    for singular_pair in (2, 0):
        operator = unitary.T * s.diag(spin, 3 * spin, singular_pair * spin) * unitary
        totals.append(check(operator.applyfunc(s.expand), rows, s.Rational(3, 2)))
    print("invertible and saturated (coefficients checked, nonzero)", totals)
    assert totals[1][1] > 0
