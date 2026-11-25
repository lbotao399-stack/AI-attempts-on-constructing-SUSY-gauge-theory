"""Exact rational checks of the two ordered insertions into the ninth inverse power."""
from fractions import Fraction as F
from itertools import product


def multiply(left, right):
    n = len(left)
    return [[sum(left[i][k] * right[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def upper_triangular_inverse(matrix):
    n = len(matrix)
    inverse = [[F(0) for _ in range(n)] for _ in range(n)]
    for i in reversed(range(n)):
        inverse[i][i] = 1 / matrix[i][i]
        for j in range(i + 1, n):
            inverse[i][j] = -sum(matrix[i][k] * inverse[k][j] for k in range(i + 1, j + 1)) / matrix[i][i]
    return inverse


def check(mu, x, y_plus, y_minus, z, equal_products=False):
    v = mu**2
    plus_left, plus_right, arch = F(5, 3), F(-7, 4), F(-2, 7)
    minus_left, minus_right = (plus_left, plus_right) if equal_products else (F(4, 9), F(8, 3))
    # Two distinct internal momenta are connected by the two orders, with a direct arch.
    matrix = [
        [x+v, plus_left, minus_left, arch],
        [0, y_plus+v, 0, plus_right],
        [0, 0, y_minus+v, minus_right],
        [0, 0, 0, z+v],
    ]
    inverse = upper_triangular_inverse(matrix)
    power = inverse
    for _ in range(8):
        power = multiply(power, inverse)

    def one(a, b):
        return -(mu**20) * sum((a+v)**(-j) * (b+v)**(j-10) for j in range(1, 10))

    def two(a, b, c):
        return mu**20 * sum((a+v)**(-i) * (b+v)**(-j) * (c+v)**(i+j-11)
                            for i in range(1, 10) for j in range(1, 11-i))

    assert mu**20 * power[0][1] == one(x, y_plus) * plus_left
    assert mu**20 * power[0][2] == one(x, y_minus) * minus_left
    both = (two(x, y_plus, z) * plus_left * plus_right
            + two(x, y_minus, z) * minus_left * minus_right)
    assert mu**20 * power[0][3] == one(x, z) * arch + both
    assert one(x, x) == -9 * mu**20 / (x+v)**10
    assert two(x, x, x) == 45 * mu**20 / (x+v)**11
    if equal_products and x == y_plus == y_minus == z:
        assert both == 90 * mu**20 / (x+v)**11 * plus_left * plus_right


if __name__ == "__main__":
    cases = list(product((F(1), F(1, 4)), (F(1, 3), F(2, 5)), (F(1, 3), F(4, 7)),
                         (F(1, 3), F(8, 9)), (F(1, 3), F(2, 5)), (True, False)))
    for case in cases:
        check(*case)
    print(f"{len(cases)} exact four-state matrix cases passed, including direct arch, both orders and coincident nodes")
