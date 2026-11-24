"""Replay the complete path gradient and the lifted zero-mode Ward cancellation."""

from collections import Counter
from itertools import product
from sympy import Matrix, Rational, eye, ones, zeros


def check_paths():
    coarse_periods = (2, 3, 2, 1)
    fine_periods = tuple(3 * n for n in coarse_periods)
    offsets = list(product(range(3), repeat=4))
    for cell in product(*map(range, coarse_periods)):
        for mu in range(4):
            accumulated = Counter()
            coarse_gradient = Counter()
            for r in offsets:
                x = tuple(3 * t + s for t, s in zip(cell, r))
                y = x
                for _ in range(3):
                    z = list(y)
                    z[mu] = (z[mu] + 1) % fine_periods[mu]
                    z = tuple(z)
                    accumulated[y] -= 1
                    accumulated[z] += 1
                    y = z
                next_cell = list(cell)
                next_cell[mu] = (next_cell[mu] + 1) % coarse_periods[mu]
                coarse_gradient[x] -= 1
                coarse_gradient[tuple(3 * t + s for t, s in zip(next_cell, r))] += 1
            assert accumulated == coarse_gradient


def main():
    check_paths()
    d = Matrix([[1, -1, 0, 0], [0, 1, -1, 0], [0, 0, 1, -1], [-1, 0, 0, 1]])
    p = Matrix.diag(ones(2) * Rational(1, 2), ones(2) * Rational(1, 2))
    xi = Matrix.diag(2, -2, 3, -3)
    col = ones(4, 1)
    g = (d + p).inv()
    v = Matrix([[0, 2, 1, -3], [1, 0, 4, 2], [3, 1, 1, 0], [2, 0, 3, 4]])
    delta = d * xi - xi * d
    assert d * col == zeros(4, 1) and col.T * d == zeros(1, 4)
    assert p * xi * col == zeros(4, 1)
    assert g * d * xi * col == xi * col and col.T * xi * d * g == col.T * xi
    assert col.T * (
        (v + delta) * g * (v + delta) - v * g * v - v * xi + xi * v + xi * d * xi
    ) * col == zeros(1)
    print(
        "PASS: all 81-path coarse gradients on anisotropic seams, and exact "
        "zero-cell-average Ward cancellation with the full nonnormal lifted inverse."
    )


if __name__ == "__main__":
    main()
