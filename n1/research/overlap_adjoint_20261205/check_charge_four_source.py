"""Exact finite controls for the thermal charge-one source and its pressure."""
from fractions import Fraction
from itertools import product
from math import factorial

import sympy as sp


def check_curvature():
    radius, scale, value = sp.symbols("radius scale value", positive=True)
    profile = radius**2 / (radius**2 + scale**2)
    assert sp.simplify(radius * sp.diff(profile, radius) - 2 * profile * (1 - profile)) == 0
    # Sign depends on the orientation of the unit quaternions. Absolute charge is one.
    assert sp.integrate(6 * value * (1 - value), (value, 0, 1)) == 1


def check_rotated_cell_means():
    # The four adjoint rotations induced by 1,i,j,k in SU(2) already have zero mean.
    rotations = (
        sp.eye(3), sp.diag(1, -1, -1), sp.diag(-1, 1, -1), sp.diag(-1, -1, 1)
    )
    tests = tuple(sp.Matrix(vector) for vector in ((2, -3, 1), (1, 4, -1), (-3, 2, 2)))
    target = sum(vector.dot(vector) for vector in tests)
    total = 0
    for first, second in product(rotations, repeat=2):
        observed = tests[0] + first * tests[1] + second * tests[2]
        total += observed.dot(observed)
    assert total == 16 * target


def check_interpolation():
    count = 0
    for degree in range(1, 15):
        for offset in (Fraction(0), Fraction(1, 4), Fraction(1, 2), Fraction(1)):
            nodes = [Fraction(20, 21) + (i + offset) / (21 * (degree + 1))
                     for i in range(degree + 1)]
            weights = []
            for i, current in enumerate(nodes):
                weight = Fraction(1)
                for j, other in enumerate(nodes):
                    if i != j:
                        weight *= -other / (current - other)
                weights.append(weight)
            assert sum(weights) == 1
            for power in range(1, degree + 1):
                assert sum(weight * node**power for weight, node in zip(weights, nodes)) == 0
            bound = Fraction((42 * (degree + 1))**degree, factorial(degree))
            assert sum(map(abs, weights)) <= bound <= 252**degree
            count += 1
    return count


def check_modulation():
    # Rational turns, folded only at the box boundary: interior area counts are exact.
    count = 0
    for period in (4, 6, 8):
        def link(point, direction):
            if direction != 0 or not all(1 <= k < period - 1 for k in point):
                return 0
            return (-1) ** point[3]

        def step(point, direction):
            return tuple((value + (axis == direction)) % period
                         for axis, value in enumerate(point))

        for point in product(range(period), repeat=4):
            for first in range(4):
                for second in range(first + 1, 4):
                    face = (link(point, first) + link(step(point, first), second)
                            - link(step(point, second), first) - link(point, second))
                    if all(1 <= k < period - 2 for k in point):
                        expected = 2 * (-1) ** point[3] if (first, second) == (0, 3) else 0
                        assert face == expected
                    assert abs(face) <= 2
                    count += 1
    return count


if __name__ == "__main__":
    check_curvature()
    check_rotated_cell_means()
    print("BPST duality and absolute charge, and the 16 rotated cell means, passed exactly.")
    print(f"{check_interpolation()} shifted interpolation grids passed exact polynomial reproduction.")
    print(f"{check_modulation()} plaquette phases passed interior and boundary controls.")
