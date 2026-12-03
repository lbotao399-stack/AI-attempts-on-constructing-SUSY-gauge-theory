"""Exact finite identities for adjoint_ward_insertions.md. Uses normalized SU(2) Haar."""

from fractions import Fraction
from itertools import product
from math import comb, factorial


def quat_product(left, right):
    a, b, c, d = left
    x, y, z, t = right
    return (a*x-b*y-c*z-d*t, a*y+b*x+c*t-d*z,
            a*z+c*x+d*y-b*t, a*t+d*x+b*z-c*y)


def conjugate(unit):
    return (unit[0], *(-x for x in unit[1:]))


def scale(value, entry):
    return tuple(value * x for x in entry)


def rational_unit(values):
    q = tuple(map(Fraction, values))
    assert sum(x*x for x in q) == 1
    return q


def leaf(bonds):
    a, b, c, d = bonds
    return quat_product(quat_product(a, b), quat_product(conjugate(c), conjugate(d)))


def rotate(unit, vec):
    return quat_product(quat_product(unit, vec), conjugate(unit))


def check_center():
    links = [rational_unit(values) for values in (
        ("3/5", "4/5", 0, 0), ("5/13", 0, "12/13", 0),
        ("1/2", "-1/2", "1/2", "1/2"), ("7/25", 0, 0, "-24/25"))]
    reference = leaf(links)
    checks = 0
    for signs in product((-1, 1), repeat=4):
        holonomy = leaf([scale(sign, link) for sign, link in zip(signs, links)])
        for reverse in (False, True):
            unit = conjugate(holonomy) if reverse else holonomy
            original = conjugate(reference) if reverse else reference
            assert scale(unit[0], unit[1:]) == scale(original[0], original[1:])
            for i in range(1, 4):
                axis = tuple(int(j == i) for j in range(4))
                # Half the difference of the two adjoint rotations is 2q(v cross axis).
                forward, back = rotate(unit, axis), rotate(conjugate(unit), axis)
                commutator = tuple(x-y for x, y in zip(
                    quat_product(unit, axis), quat_product(axis, unit)))
                assert tuple(x-y for x, y in zip(forward, back)) == scale(2*unit[0], commutator)
                tangent = quat_product(scale(Fraction(1, 2), axis), unit)
                # Differentiate tr_Ad by differentiating the three rotated axes.
                trace_derivative = 0
                for j in range(1, 4):
                    basis = tuple(int(k == j) for k in range(4))
                    trace_derivative += quat_product(quat_product(tangent, basis), conjugate(unit))[j]
                    trace_derivative += quat_product(quat_product(unit, basis), conjugate(tangent))[j]
                assert trace_derivative == 8*unit[0]*tangent[0]
                checks += 1
    return checks


def multiply(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def product_matrix(*matrices):
    value = matrices[0]
    for other in matrices[1:]:
        value = multiply(value, other)
    return value


def combine(a, b, sign):
    return [[x+sign*y for x, y in zip(u, v)] for u, v in zip(a, b)]


def check_clocks():
    # Two derivative planes with different kinetic weights, each with an odd Fock pin.
    d = [[(1 if i % 4 < 2 else -1) * int(j == (i ^ 2)) for j in range(8)] for i in range(8)]
    h = [[int(i % 2 == 0 and j == i+1) for j in range(8)] for i in range(8)]
    k = [[(1 + i//4)*int(i == j) for j in range(8)] for i in range(8)]
    a = [[(10+i)*int(i == j) + int(i % 2 == j % 2) for j in range(8)] for i in range(8)]
    t = product_matrix(k, a, k)
    force = product_matrix(k, combine(multiply(d, a), multiply(a, d), -1), k)
    assert multiply(d, h) == multiply(h, d)
    assert multiply(d, k) == multiply(k, d)
    assert multiply(h, k) == multiply(k, h)
    for pin in (h, list(zip(*h))):
        contact_right, contact_left = multiply(force, pin), multiply(pin, force)
        assert any(any(row) for row in contact_right) and any(any(row) for row in contact_left)
        assert product_matrix(pin, t, d) == combine(product_matrix(pin, d, t), contact_left, -1)
        assert product_matrix(d, t, pin) == combine(product_matrix(t, d, pin), contact_right, 1)
    return 4


def haar_power(k):
    if k % 2:
        return Fraction(0)
    n = k//2
    return Fraction(comb(2*n, n), (n+1)*4**n)


def haar_coefficient(poly, power, extra=0):
    if power < 0:
        return Fraction(0)
    return sum((c*haar_power(k+power+extra) for k, c in enumerate(poly)), Fraction(0)) / factorial(power)


def check_characters():
    # Characters U_(d-1)(q) are generated independently of the Bessel recurrence.
    previous, char = [], [1]
    checks = 0
    for dim in range(1, 14):
        derivative = [k*c for k, c in enumerate(char) if k]
        for power in range(29):
            # Conditional color square is (1-q^2)/3. The normalized Wilson
            # constant e^(-beta) cancels from both sides before series extraction.
            lhs = sum(sign*haar_coefficient(derivative, power-2, k)
                      for k, sign in enumerate((1, -1, -1, 1)))
            rhs = (dim**2-1)*(haar_coefficient(char, power)
                              + haar_coefficient(char, power-1)
                              - haar_coefficient(char, power-1, 1))
            assert lhs == rhs, (dim, power)
            checks += 1
        next_char = [0] + [2*c for c in char]
        for k, c in enumerate(previous):
            next_char[k] -= c
        previous, char = char, next_char
    return checks



def power_trace(a, n):
    return sum(row[i] for i, row in enumerate(product_matrix(*([a]*n))))


def check_compressed_trace():
    checks = 0
    for size in (3, 4, 5):
        # T is positive definite and does not commute with the selected event.
        t = [[(i+1)*int(i == j) + 1 for j in range(size)] for i in range(size)]
        for labels in product((0, 1), repeat=size):
            if len(set(labels)) == 1:
                continue
            p = [[labels[i]*int(i == j) for j in range(size)] for i in range(size)]
            w = [[(1+2*labels[i])*int(i == j) for j in range(size)] for i in range(size)]
            for n in (3, 4, 6):
                partition = power_trace(t, n)
                counted = sum(row[i]*labels[i] for i, row in enumerate(product_matrix(*([t]*n))))
                compressed = power_trace(multiply(p, t), n)
                assert counted**n <= partition**(n-1)*compressed
                assert 3**n*compressed <= power_trace(multiply(w, t), n)
                checks += 1
    return checks


def check_gaussian():
    moment = [Fraction(1)]
    for k in range(3):
        moment.append(moment[-1]*Fraction(2*k+3, 2))
    assert moment[3]/4 == (25*moment[1]-10*moment[2]+moment[3])/4 == Fraction(105, 32)


if __name__ == "__main__":
    print(f"{check_center()} oriented center/adjoint identities")
    print(f"{check_clocks()} noncommuting transfer orderings")
    print(f"{check_characters()} one-link Haar character coefficients")
    print(f"{check_compressed_trace()} compressed trace comparisons")
    check_gaussian()
    print("Both limiting Gaussian squared errors have mean 105/32")
