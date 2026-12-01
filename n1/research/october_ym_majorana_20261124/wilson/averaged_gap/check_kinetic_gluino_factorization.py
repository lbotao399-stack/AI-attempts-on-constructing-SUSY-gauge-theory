"""Independent exact checks for the kinetic charge and CAR factorization."""

from fractions import Fraction as Q
from itertools import product


def det3(a):
    return sum(
        a[0][i]
        * (
            a[1][(i + 1) % 3] * a[2][(i + 2) % 3]
            - a[1][(i + 2) % 3] * a[2][(i + 1) % 3]
        )
        for i in range(3)
    )


def main():
    # Off-diagonal dephasing on two different dimension bands.
    circle = [(Q(1), Q(0)), (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13)), (Q(0), Q(1))]
    for (u, v), (s, t) in product(circle, repeat=2):
        assert u * s + v * t - 1 == -((u - s) ** 2 + (v - t) ** 2) / 2

    for p, q in product((Q(0), Q(1, 3), Q(1, 2), Q(1)), repeat=2):
        r, s = 3 * p * (1 - p), 3 * q * (1 - q)
        weights = ((1 - r) * (1 - s) + r * s / 9, r + s - 5 * r * s / 3, 5 * r * s / 9)
        assert min(weights) >= 0 and sum(weights) == 1
        assert 2 * weights[1] + 6 * weights[2] == 2 * (r + s)

    covariance = [
        [Q(1, 2), Q(1, 6), -Q(1, 9)],
        [Q(1, 6), Q(1, 2), Q(1, 10)],
        [-Q(1, 9), Q(1, 10), Q(1, 2)],
    ]
    for z in (Q(1, 2), Q(2, 3), Q(5, 6), Q(1)):
        scaled = [
            [(i == j) + (1 - z) * ((i == j) - covariance[i][j]) / z for j in range(3)]
            for i in range(3)
        ]
        direct = [
            [(i == j) - (1 - z) * covariance[i][j] for j in range(3)] for i in range(3)
        ]
        assert z**3 * det3(scaled) == det3(direct)
    for c in (Q(1, 30), Q(1, 11)):
        star = [[c for j in range(6)] for i in range(6)]
        for i in range(6):
            star[i][i] = Q(1, 2)
            star[i][i ^ 1] = Q(1, 2) - 4 * c
        modes = [(Q(1), [1] * 6)]
        for i in range(3):
            mode = [0] * 6
            mode[2 * i : 2 * i + 2] = [1, -1]
            modes.append((4 * c, mode))
        for i in range(2):
            mode = [0] * 6
            mode[2 * i : 2 * i + 2] = [1, 1]
            mode[-2:] = [-1, -1]
            modes.append((1 - 6 * c, mode))
        for eigenvalue, mode in modes:
            assert all(
                sum(entry * x for entry, x in zip(row, mode)) == eigenvalue * y
                for row, y in zip(star, mode)
            )
    print(
        "16 off-diagonal pinching identities, 16 free spin-weight tables, 4 determinant comparisons, and 12 six-face eigenvector checks passed"
    )


if __name__ == "__main__":
    main()
