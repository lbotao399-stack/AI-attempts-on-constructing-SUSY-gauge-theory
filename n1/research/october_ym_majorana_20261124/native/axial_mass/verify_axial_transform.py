"""Exact four-generator test of the native axial convolution and mass response."""

from itertools import combinations

import sympy as sp


def add(left, right):
    result = left.copy()
    for word, coefficient in right.items():
        result[word] = sp.simplify(result.get(word, 0) + coefficient)
    return {word: coefficient for word, coefficient in result.items() if coefficient != 0}


def scale(poly, factor):
    return {word: sp.expand(value * factor) for word, value in poly.items() if value * factor != 0}


def multiply(left, right):
    result = {}
    for x, u in left.items():
        for y, v in right.items():
            if x & y:
                continue
            parity = sum((y & ((1 << j) - 1)).bit_count() for j in range(x.bit_length()) if x & (1 << j))
            word = x | y
            result[word] = result.get(word, 0) + (-1) ** parity * u * v
    return add({}, result)


def exponential(quadratic, pairs):
    result = power = {0: sp.Integer(1)}
    for order in range(1, pairs + 1):
        power = scale(multiply(power, quadratic), sp.Rational(1, order))
        result = add(result, power)
    return result


def gaussian(matrix):
    quadratic = {}
    for i, j in combinations(range(matrix.rows), 2):
        if matrix[i, j] != 0:
            quadratic[(1 << i) | (1 << j)] = -matrix[i, j]
    return exponential(quadratic, matrix.rows // 2)


J = sp.Matrix([[0, 1], [-1, 0]])
C = sp.diag(J, J)
gamma = sp.diag(1, 1, -1, -1)
R = sp.I * gamma
identity = sp.eye(4)
involution = sp.diag(1, -1)
K = sp.Matrix.vstack(
    sp.Matrix.hstack(sp.zeros(2), involution),
    sp.Matrix.hstack(-involution, sp.zeros(2)),
)
change = (-R).row_join(identity)
kernel = gaussian(change.T * C * change)


def axial(poly):
    integrand = multiply(kernel, poly)
    return {word >> 4: value for word, value in integrand.items() if word & 15 == 15}


def pfaffian4(matrix):
    return matrix[0, 1] * matrix[2, 3] - matrix[0, 2] * matrix[1, 3] + matrix[0, 3] * matrix[1, 2]


def scalar(poly):
    potential = sp.zeros(4)
    for i, j in combinations(range(4), 2):
        potential[i, j] = -poly.get((1 << i) | (1 << j), 0) / poly[0]
        potential[j, i] = -potential[i, j]
    return sp.trace(C.inv() * potential) / 4


for size in [0, 2, 4]:
    for word in combinations(range(4), size):
        monomial = {sum(1 << i for i in word): sp.Integer(1)}
        assert axial(axial(monomial)) == monomial

u = sp.Rational(1, 9)
for t in [0, sp.Rational(1, 3), -sp.Rational(1, 2), sp.Rational(1, 5)]:
    t = sp.sympify(t)
    D = (2 * t * t * identity + 2 * t * K) / (1 + t * t)
    assert (D - identity).inv() == D.T - identity
    assert D.T * C == C * D
    base = gaussian(C * D)
    assert axial(base) == base
    weighted = gaussian(C * (D + u * identity))
    output = identity + gamma * (D + (u - 1) * identity).inv() * gamma
    body = pfaffian4(C * (D + (u - 1) * identity))
    assert axial(weighted) == scale(gaussian(C * output), body)
    if t == 0:
        assert (scalar(weighted) - scalar(axial(weighted))) / 2 == u * (2 - u) / (2 * (1 - u))

print("8 even basis monomials: axial involution")
print("4 rational circle matrices: true Gaussian, uniform shift inverse, contact transform")
print("direct scalar u=1/9 at flat: 17/144")
