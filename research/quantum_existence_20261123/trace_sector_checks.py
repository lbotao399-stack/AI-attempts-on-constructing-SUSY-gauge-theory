"""Exact finite algebra checks for the trace-pair obstruction note.

The small Grassmann fixture checks a general integration factorization;
it is not a claim to evaluate the full lattice partition function.
"""

from itertools import combinations
from sympy import Matrix, Rational, symbols, simplify


def add(*ps):
    result = {}
    for p in ps:
        for mask, value in p.items():
            result[mask] = result.get(mask, 0) + value
    return {mask: simplify(value) for mask, value in result.items() if value != 0}


def scale(p, value):
    return {mask: simplify(value * coeff) for mask, coeff in p.items() if value * coeff != 0}


def mul(p, q):
    result = {}
    for left, x in p.items():
        for right, y in q.items():
            if left & right:
                continue
            inversions = sum((right & ((1 << j) - 1)).bit_count() for j in range(12) if left & (1 << j))
            sign = -1 if inversions % 2 else 1
            result[left | right] = result.get(left | right, 0) + sign * x * y
    return {mask: simplify(value) for mask, value in result.items() if value != 0}


def exp_nilpotent(p, order):
    result, term = {0: 1}, {0: 1}
    for degree in range(1, order + 1):
        term = scale(mul(term, p), Rational(1, degree))
        result = add(result, term)
    return result


def mmul(a, b):
    return [[add(*(mul(a[i][k], b[k][j]) for k in range(len(b)))) for j in range(len(b[0]))] for i in range(len(a))]


def main():
    # Traceless 2 by 2 odd matrix, with three independent generators.
    a, b, c = ({1: 1}, {2: 1}, {4: 1})
    psi = [[a, b], [c, scale(a, -1)]]
    psi2 = mmul(psi, psi)
    assert add(psi2[0][0], psi2[1][1]) == {}
    assert mmul(psi2, psi) == mmul(psi, psi2)
    assert psi2 == [[{6: 1}, {3: 2}], [{5: -2}, {6: -1}]]

    # The corresponding odd derivation on the three independent entries.
    variations = {1: psi2[0][0], 2: psi2[0][1], 4: psi2[1][0]}

    def charge(p):
        result = {}
        for mask, coeff in p.items():
            entries = [1 << j for j in range(3) if mask & (1 << j)]
            for index, bit in enumerate(entries):
                left = {sum(entries[:index]): 1}
                right = {sum(entries[index + 1:]): 1}
                result = add(result, scale(mul(mul(left, variations[bit]), right), coeff * (-1) ** index))
        return result

    assert all(charge(charge(p)) == {} for p in (a, b, c))
    print("SL(2,C) tangent charge: trace constraint and nilpotence passed exactly.")

    # Generic six-generator control of integrating the global eta first.
    eta = {1: 1}
    radial = {1 << j: value for j, value in enumerate((2, -3, 5, 7, -11), start=1)}
    rest = {}
    for i, j in combinations(range(1, 6), 2):
        rest[(1 << i) | (1 << j)] = Rational((i + 2) * (j + 3) + i * j * j, i + j)
    coefficient = Rational(17, 13)
    full = exp_nilpotent(add(scale(mul(eta, radial), coefficient), scale(rest, -1)), 3)
    reduced = mul(radial, exp_nilpotent(scale(rest, -1), 2))
    assert full.get(63, 0) == coefficient * reduced.get(62, 0)
    assert full.get(63, 0) != 0
    assert exp_nilpotent(scale(rest, -1), 3).get(62, 0) == 0
    print("Five remaining fermions without radial insertion: exact integral = 0.")
    print("With radial insertion, reduced fixture coefficient =", reduced[62])
    print("Restoring the trace coupling, full fixture coefficient =", full[63])

    # Source coefficient and the exponent after the global auxiliary integral.
    N, V, kappa, lam, s = symbols("N V kappa lam s", positive=True)
    source = kappa * (s - 5 * N * V) / (N * V) ** Rational(1, 2)
    assert simplify(N * source ** 2 / (4 * lam) - kappa ** 2 * (s - 5 * N * V) ** 2 / (4 * lam * V)) == 0

    holonomy = Matrix([[2, 0], [0, Rational(1, 2)]])
    assert holonomy.det() == 1
    assert (Matrix.eye(2) - holonomy).trace() == -Rational(1, 2)
    print("Determinant-one face curvature trace =", (Matrix.eye(2) - holonomy).trace())
    print("All exact trace-sector checks passed.")


if __name__ == "__main__":
    main()
