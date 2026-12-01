"""Exact rational inverse of the decimated October roll weights on a temporal seam."""

from fractions import Fraction as F
from math import comb


def multiply(left, right):
    out = [F(0)] * (len(left) + len(right) - 1)
    for i, x in enumerate(left):
        for j, y in enumerate(right):
            out[i + j] += x*y
    return out


def inverse_weights(order):
    polynomial = [F(0)] * (3*order)
    polynomial[0] = 1
    for residue in (1, 2):
        coefficient = F(1)
        for k in range(order):
            for i in range(k + 1):
                polynomial[3*i + residue] += coefficient * comb(k, i) * (-1)**(k - i)
            coefficient *= (F(-residue, 3) - k) / (k + 1)
    mask = [F(1)]
    for _ in range(order):
        mask = multiply(mask, (1, 1, 1))
    quotient = [F(0)] * order
    for j in reversed(range(order)):
        quotient[j] = polynomial[2*order+j]
        for i, value in enumerate(mask):
            polynomial[i+j] -= quotient[j] * value
    assert not any(polynomial)
    # W has support [-J,J].  The inverse is X^J times this quotient.
    return [w/3**order for w in mask], [w*3**order for w in quotient]


if __name__ == "__main__":
    checks = 0
    for order in range(4, 17):
        mask, inverse = inverse_weights(order)
        impulse = multiply(mask, inverse)
        assert impulse[0::3] == [1] + [0]*(order-1)
        for side in (1, 2, 3, 5, 9, 11, 17):
            fine = [F(0)] * (3*side)
            inputs = [(7*j*j-3*j+1) % 13 for j in range(side)]
            for j, value in enumerate(inputs):
                for i, weight in enumerate(inverse, order):
                    fine[(3*j+i) % (3*side)] += weight*value
            recovered = [sum(w*fine[(3*j+i) % (3*side)]
                             for i, w in enumerate(mask, -order)) for j in range(side)]
            assert recovered == inputs
            checks += side
        if order == 4:
            centered = multiply(mask, (-4, 11, -4))
            assert [(j-5, v) for j, v in enumerate(centered)
                    if (j-5) % 3 == 0] == [(-3, 0), (0, 1), (3, 0)]
            print("J=4 centered inverse on offsets -1, 0, 1: -4, 11, -4")
            print("three-dimensional l1 norm:", 19**3)
    print("exact finite-period recovered entries:", checks)
