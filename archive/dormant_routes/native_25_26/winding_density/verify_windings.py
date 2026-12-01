"""Exact finite group and Fourier tests for the winding-density proof."""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product

import sympy as sp


IDENTITY = (1, 2, 3)
ORDERS = tuple(permutations(range(4)))
N = 3
SITES = tuple(product(range(N), repeat=4))


def compose(left, right):
    """Column j of a proper signed permutation is the signed image of e_j."""
    return tuple(left[abs(i) - 1] if i > 0 else -left[-i - 1] for i in right)


def inverse(rotation):
    result = [0, 0, 0]
    for j, i in enumerate(rotation, 1):
        result[abs(i) - 1] = j if i > 0 else -j
    return tuple(result)


def step(x, axis, sign):
    result = list(x)
    result[axis] = (result[axis] + sign) % N
    return tuple(result)


def trace_word(links, x, winding, order):
    start = x
    holonomy = IDENTITY
    for axis in order:
        sign = 1 if winding[axis] >= 0 else -1
        for _ in range(N * abs(winding[axis])):
            y = step(x, axis, sign)
            edge = links[x, axis] if sign == 1 else inverse(links[y, axis])
            holonomy = compose(holonomy, edge)
            x = y
    assert x == start
    return sum((v == j) - (v == -j) for j, v in enumerate(holonomy, 1))


def flat_and_gauge_tests():
    # Two commuting spatial quarter-turns and the commuting adjoint images
    # of two anticommuting fundamental half-turns.
    quarter = (2, -1, 3)
    phases = (1, -1, 0, 0)
    electric = (quarter, inverse(quarter), IDENTITY, IDENTITY)
    magnetic = ((1, -2, -3), (-1, 2, -3), IDENTITY, IDENTITY)
    mixed_words = ((1, -1, 2, 0), (-2, 1, 0, 1), (0, -2, 1, 0))
    for cycles in (electric, magnetic):
        links = {(x, i): cycles[i] if x[i] == N - 1 else IDENTITY
                 for x in SITES for i in range(4)}
        gauge = {x: (quarter, (2, 3, 1), inverse(quarter))[sum(x) % 3]
                 for x in SITES}
        transformed = {(x, i): compose(compose(gauge[x], edge),
                                        inverse(gauge[step(x, i, 1)]))
                       for (x, i), edge in links.items()}
        for winding in mixed_words:
            if cycles == electric:
                angle = sum(m * s for m, s in zip(winding, phases))
                expected = (3, 1, -1, 1)[angle % 4]
            else:
                expected = -1 if any(m % 2 for m in winding[:2]) else 3
            for x in SITES:
                for order in ORDERS:
                    assert trace_word(transformed, x, winding, order) == expected
    # Off-flat paths at one root can distinguish the axis order.
    links = {(x, i): IDENTITY for x in SITES for i in range(4)}
    for axis, cycle in enumerate((quarter, (1, 3, -2), (-3, 2, 1))):
        links[(0, 0, 0, 0), axis] = cycle
    traces = [trace_word(links, (0, 0, 0, 0), (1, 1, 1, 0), order)
              for order in ORDERS]
    assert len(set(traces)) == 2


def grid_sampling_test():
    # Exact cyclotomic arithmetic. Fourier indices include a mode killed by
    # grid sampling, its negative, and a surviving mixed winding with both signs.
    z = sp.Symbol("z")
    modulus = sp.cyclotomic_poly(4*N, z)
    phases = (1, -1, 0, 0)  # holonomy angles in quarter-turns
    frequencies = {(1, 2, 0, 0): 2, (N, -N, 0, 0): -3, (2*N, 0, 0, 0): 1}
    frequencies.update({tuple(-i for i in k): c for k, c in frequencies.items()})
    grid, winding = Counter(), Counter()
    for k, c in frequencies.items():
        angle = sum(i*j for i, j in zip(k, phases))
        for site in SITES:
            grid_angle = 4 * sum(i*j for i, j in zip(k, site))
            for shift, weight in ((angle, c), (-angle, c), (0, -2*c)):
                grid[(grid_angle + shift) % (4*N)] += weight
        if all(i % N == 0 for i in k):
            for shift, weight in ((angle, c), (-angle, c), (0, -2*c)):
                winding[shift % (4*N)] += len(SITES)*weight
    difference = sum((grid[i]-winding[i])*z**i for i in range(4*N))
    assert sp.rem(difference, modulus, z) == 0
    assert sp.rem(sum(v*z**k for k, v in winding.items()), modulus, z) != 0


def quadratic_jet_test():
    # Trace the ordered second jet before averaging, for noncommuting rows.
    rows = [sp.Matrix(v) for v in ((1, 2, 0), (-2, 1, 1), (0, 1, 2), (1, 0, 2))]

    def adjoint(row):
        x, y, z = row
        return sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])

    second = 0
    diagonal = 0
    shell = [m for m in product((-1, 0, 1), repeat=4) if sum(v*v for v in m) == 2]
    for m in shell:
        generators = [N*v*adjoint(row) for v, row in zip(m, rows)]
        first_jet = sum(generators, sp.zeros(3))
        for order in (ORDERS[0], ORDERS[-1]):
            second_jet = sum((matrix**2/2 for matrix in generators), sp.zeros(3))
            for j, axis in enumerate(order):
                for previous in order[:j]:
                    second_jet += generators[previous]*generators[axis]
            assert second_jet.trace() == (first_jet**2).trace()/2
        second -= N**4 * second_jet.trace()
        diagonal -= N**6 * m[0]**2
    assert second == -diagonal * sum(row.dot(row) for row in rows)
    assert Fraction(9, 10)**10 * Fraction(7, 8)**2 > Fraction(1, 4)


def reflection_marginal_test():
    # A symmetric law on a positive-time label and its reflected copy.
    native = sp.Matrix([[3, 2], [2, 1]]) / 8
    weight = sp.Matrix([[4, 1], [1, 2]])
    modified = native.multiply_elementwise(weight)
    modified /= sum(modified)
    native_marginal = tuple(map(sum, native.tolist()))
    modified_marginal = tuple(map(sum, modified.tolist()))
    isometry = sp.diag(*(sp.sqrt(new / old) for new, old in
                        zip(modified_marginal, native_marginal)))
    pulled_back = isometry * sp.diag(*modified_marginal).inv() * modified * isometry.inv()
    form = sp.diag(*native_marginal) * pulled_back
    for i, j in product(range(2), repeat=2):
        ratio = form[i, j] / native[i, j]
        assert sp.simplify(ratio - weight[i, j] / (sum(native.multiply_elementwise(weight))
                           * isometry[i, i] * isometry[j, j])) == 0
        assert Fraction(1, 4) <= ratio <= 4
    # The chord bound for total variation is attained at this endpoint law.
    mass = (Fraction(2, 3), Fraction(1, 3))
    likelihood = (1, 4)
    mean = sum(p*w for p, w in zip(mass, likelihood))
    assert mean == 2
    assert sum(p*abs(w/mean - 1) for p, w in zip(mass, likelihood))/2 == Fraction(1, 3)


if __name__ == "__main__":
    flat_and_gauge_tests()
    grid_sampling_test()
    quadratic_jet_test()
    reflection_marginal_test()
    print("Reflection marginal isometry and sharp total-variation endpoint passed.")
    print("Exact winding characters, gauge changes, grid multiplicities and noncommuting quadratic jets passed.")
