"""Exact shell majorant for changing the October minimizing bond predictor."""

from fractions import Fraction
from itertools import permutations, product

from certify_bloch_gap import bessel_bounds


def paths(endpoint):
    for order in permutations(i for i, x in enumerate(endpoint) if x):
        point = [0] * 4
        path = []
        for axis in order:
            path.append((tuple(point), axis, endpoint[axis]))
            point[axis] += endpoint[axis]
        yield path


def paired_edges(left, right):
    common = set(left).intersection(right)
    prefix = 0
    for a, b in zip(left, right):
        if a != b:
            break
        prefix += 1
    singles = len(left) + len(right) - 2 * len(common)
    return singles, len(common) - prefix


def shell_counts(shared_price):
    counts = [[[Fraction(0) for _ in range(9)] for _ in range(5)] for _ in range(5)]
    for depth in range(5):
        first = next(paths((1,) * depth + (0,) * (4 - depth)))
        for endpoint in product((-1, 0, 1), repeat=4):
            second = list(paths(endpoint))
            target = sum(abs(x) for x in endpoint)
            for path in second:
                singles, repeated = paired_edges(first, path)
                counts[depth][target][singles] += Fraction(singles + shared_price * repeated,
                                                           81 * len(second))
    sizes = (1, 8, 24, 32, 16)
    for i, row in enumerate(counts):
        for j, coefficients in enumerate(row):
            assert all(sizes[i] * c == sizes[j] * other
                       for c, other in zip(coefficients, counts[j][i]))
            assert coefficients[0] == 0
    return counts


def bound(counts, noise):
    matrix = [[sum(c * noise**k for k, c in enumerate(coefficients))
               for coefficients in row] for row in counts]
    vector = [1] * 5
    # A positive shell weight gives a rational row-sum upper bound.
    for _ in range(5):
        new = [sum(x * y for x, y in zip(row, vector)) for row in matrix]
        if not any(new):
            return 0
        vector = new
    return max(sum(x * y for x, y in zip(row, vector)) / v for row, v in zip(matrix, vector))


if __name__ == "__main__":
    stiffness = Fraction(91, 25)
    lower = bessel_bounds(1, stiffness)[0]
    def upward(value):
        return Fraction(-(-value.numerator * 10000 // value.denominator), 10000)
    spin_one = upward(bessel_bounds(3, stiffness)[1] / lower)
    spin_two = upward(bessel_bounds(5, stiffness)[1] / lower)
    for name, b, d in (("Haar", 0, 0), ("91/25", spin_one, spin_two),
                       ("all stiffnesses", 1, 1)):
        factor = upward(2 * Fraction(bound(shell_counts(b + 3 * d), b)))
        print(name, "b <=", b, "d <=", d, "Gram factor in (1-r²) units <=", factor)
