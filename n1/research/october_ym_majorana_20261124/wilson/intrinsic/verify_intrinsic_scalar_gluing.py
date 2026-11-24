"""Exact finite center-plaquette and temporal Wilson precision controls."""
from fractions import Fraction
from itertools import combinations, product


def count_clamped_plaquettes():
    side = 4
    origin = (0,) * 4
    def link(x, mu):
        return -1 if x == origin and mu == 0 else 1
    def shift(x, mu):
        return tuple((v + (i == mu)) % side for i, v in enumerate(x))
    negative = 0
    for x in product(range(side), repeat=4):
        for mu, nu in combinations(range(4), 2):
            sign = (link(x, mu) * link(shift(x, mu), nu)
                    * link(shift(x, nu), mu) * link(x, nu))
            negative += sign == -1
    assert negative == 6
    print('One clamped center link: 6 negative plaquettes; action increment 12 beta')


def determinant(matrix):
    a = [row[:] for row in matrix]
    value = Fraction(1)
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return 0
        if i != pivot:
            a[pivot], a[i] = a[i], a[pivot]
            value *= -1
        diag = a[i][i]
        value *= diag
        for j in range(i + 1, len(a)):
            if not a[j][i]:
                continue
            weight = a[j][i] / diag
            for k in range(i + 1, len(a)):
                a[j][k] -= weight * a[i][k]
            a[j][i] = 0
    return value


def periodic_precision(size, scalar, diagonal, sign):
    matrix = [[Fraction(0) for _ in range(size)] for _ in range(size)]
    for i in range(size):
        matrix[i][i] += diagonal
        j = (i + 1) % size
        coupling = -scalar * (sign if j == 0 else 1)
        matrix[i][j] += coupling
        matrix[j][i] += coupling
    return determinant(matrix)


def check_precision():
    checked = 0
    zero_modes = 0
    for size, mass, momenta in product(range(2, 8),
                                       (Fraction(0), Fraction(1, 5), Fraction(2)),
                                       product(range(4), repeat=3)):
        cosines = [(1, 0, -1, 0)[j] for j in momenta]
        scalar = 1 + mass + sum(1 - c for c in cosines)
        diagonal = scalar ** 2 + 1 + sum(1 - c * c for c in cosines)
        cosine_h = diagonal / (2 * scalar)
        previous, current = Fraction(1), cosine_h
        for _ in range(2, size + 1):
            previous, current = current, 2 * cosine_h * current - previous
        values = {}
        for sign in (-1, 1):
            actual = periodic_precision(size, scalar, diagonal, sign)
            assert actual == 2 * scalar ** size * (current - sign)
            values[sign] = actual
            checked += 1
        assert values[-1] > 0
        if values[1] == 0:
            assert mass == 0 and momenta == (0, 0, 0)
            zero_modes += 1
        if momenta == (0, 0, 0):
            expected = ((scalar ** size - 1) / (scalar ** size + 1)) ** 4
            assert (values[1] / values[-1]) ** 2 == expected
    assert zero_modes == 6
    print(f'{checked} exact precision determinants on 6 time lengths, '
          '3 masses and all 64 spatial modes')
    print('Two-color Majorana zero-momentum ratio verified; '
          'only periodic-time, mass-zero, spatial-zero determinants vanish')


if __name__ == '__main__':
    count_clamped_plaquettes()
    check_precision()
