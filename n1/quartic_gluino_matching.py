"""Exact four-gluino continuum-tree matching diagnostic for gauge_block.md.

This program certifies the universal quadratic Taylor coefficient 5/6 of E
for alpha_s=1/6 and the unit plaquette stabilizer in gauge_block.md. It then
derives the four-external-gluino Grassmann coefficient from the Majorana
current, with all pairings included. The resulting second derivatives are
-40/3 for the lattice-minus-continuum exchange defect and +40/3 for the bare
contact term that cancels it, AFTER stripping the common pre-existing color
factor <[T0,T1],[T0,T1]>. No normalization of that color metric is introduced.

An independent dense transverse matrix fiber checks the exact propagator
subtraction and its sign by stationary elimination of the gauge field. The
closed rational E=kappa*T example is only an algebraic control, not an asserted
evaluation of the actual reconstruction's full E. Only the Taylor coefficient
is specialized to the actual gauge_block.md regulator.

The analytic contact kernel is a germ at small momenta. This script does not
construct a globally periodic counterterm, prove the quartic SUSY Ward identity,
or infer SUSY breaking from failure to match an undeformed continuum amplitude.

Run: python3 -I -B n1/quartic_gluino_matching.py
"""

from itertools import combinations

from sympy import (
    I, Matrix, Rational, cancel, diff, expand, eye, kronecker_product,
    simplify, symbols, zeros,
)
from sympy.physics.matrices import msigma


gamma = tuple(kronecker_product(msigma(2), msigma(j)) for j in (1, 2, 3)) + (
    kronecker_product(msigma(1), eye(2)),
)
charge = gamma[1] * gamma[3]


def slash(p):
    return sum((component * g for component, g in zip(p, gamma)), zeros(4))


def equal(left, right):
    if hasattr(left, "shape"):
        assert left.shape == right.shape
        assert (left - right).applyfunc(simplify) == zeros(*left.shape)
    else:
        assert simplify(left - right) == 0


def epsilon(a, b, c):
    if len({a, b, c}) != 3:
        return 0
    order = (a, b, c)
    return (-1) ** sum(order[i] > order[j] for i in range(3) for j in range(i + 1, 3))


def exterior_product(left, right):
    result = {}
    for a, x in left.items():
        for b, y in right.items():
            if set(a).intersection(b):
                continue
            sign = (-1) ** sum(i > j for i in a for j in b)
            ordered = tuple(sorted(a + b))
            result[ordered] = expand(result.get(ordered, 0) + sign * x * y)
    return {key: value for key, value in result.items() if value != 0}


def add_polynomial(target, source, multiplier=1):
    for key, value in source.items():
        target[key] = expand(target.get(key, 0) + multiplier * value)
        if target[key] == 0:
            del target[key]


def filter_taylor_coefficient():
    x, z, shifted_coefficient = symbols("x z shifted_coefficient")
    b = 1 / (1 + x)
    w = 3 * b**2 - 2 * b**3
    physical_coefficient = cancel((w**2 - 1) / x**2).subs(x, 0)
    equal(physical_coefficient, -6)
    alpha_s = Rational(1, 6)
    physical = physical_coefficient * alpha_s**2
    stabilizer = Rational(1)
    kappa = physical + stabilizer
    equal(physical, -Rational(1, 6))
    equal(kappa, Rational(5, 6))

    # Nonzero images have b_l=z*c_l. Dividing w_l^2 by z^2 leaves z^2,
    # so no momentum terms of degree below four can affect E's quadratic jet.
    b_image = z * shifted_coefficient
    w_image = 3 * b_image**2 - 2 * b_image**3
    alias = simplify(w_image**2 / z**2)
    equal(alias, z**2 * shifted_coefficient**4 * (3 - 2 * z * shifted_coefficient)**2)
    equal(alias.subs(z, 0), 0)
    equal(diff(alias, z).subs(z, 0), 0)
    print("Actual filter/stabilizer quadratic coefficient: -1/6 + 1 = 5/6; aliases vanish through degree three.")
    return kappa


def dense_exchange_fiber():
    p = Matrix([1, 2, 2, 0])
    z = p.dot(p)
    maxwell = z * eye(4) - p * p.T
    dense = Matrix([[2, 1, 0, 1], [1, 3, 1, 0], [0, 1, 3, 1], [1, 0, 1, 3]]) / 100
    regular = maxwell * dense * maxwell
    equal(regular * p, zeros(4, 1))
    hessian = (eye(4) + z * regular) * maxwell
    lattice_covariance = (hessian + p * p.T).inv() - p * p.T / z**2
    continuum_covariance = maxwell / z**2
    contact = regular * (eye(4) + z * regular).inv()
    equal(lattice_covariance - continuum_covariance, -contact)

    current = maxwell * Matrix([2, -1, 3, 1])
    equal(p.T * current, zeros(1))
    stationary = -(hessian + p * p.T).inv() * current
    lattice_exchange = (stationary.T * hessian * stationary)[0] / 2 + (current.T * stationary)[0]
    continuum_exchange = -(current.T * continuum_covariance * current)[0] / 2
    defect = lattice_exchange - continuum_exchange
    equal(defect, (current.T * contact * current)[0] / 2)
    assert defect != 0
    bare_counterterm = -(current.T * contact * current)[0] / 2
    equal(defect + bare_counterterm, 0)
    assert defect - bare_counterterm != 0
    print("Dense transverse exchange: exact regular subtraction and counterterm sign passed by stationary elimination.")


def four_gluino_polarization(kappa):
    tau = symbols("tau")
    momenta = (
        tau * Matrix([1, I, 0, 0]),
        tau * Matrix([1, -I, 0, 0]),
        -tau * Matrix([1, I, 0, 0]),
        -tau * Matrix([1, -I, 0, 0]),
    )
    spinors = tuple(eye(4)[:, j] for j in (0, 3, 2, 1))
    colors = (0, 1, 0, 1)
    equal(sum(momenta, zeros(4, 1)), zeros(4, 1))
    for p, u in zip(momenta, spinors):
        equal(p.dot(p), 0)
        equal(slash(p) * u, zeros(4, 1))

    # Expand j^a_mu = (1/2) f^{b a c} psi_b^T C gamma_mu psi_c, keeping
    # the independent Grassmann variables eta_i in their canonical order.
    currents = {}
    for color in range(3):
        for mu, g in enumerate(gamma):
            polynomial = {}
            for i in range(4):
                for j in range(4):
                    coefficient = (
                        Rational(1, 2) * epsilon(colors[i], color, colors[j])
                        * (spinors[i].T * charge * g * spinors[j])[0]
                    )
                    add_polynomial(
                        polynomial,
                        exterior_product({(i,): 1}, {(j,): 1}),
                        coefficient,
                    )
            currents[color, mu] = polynomial

    pair_current = {}
    for pair in combinations(range(4), 2):
        for color in range(3):
            vector = Matrix([currents[color, mu].get(pair, 0) for mu in range(4)])
            pair_current[color, pair] = vector
            equal((momenta[pair[0]] + momenta[pair[1]]).dot(vector), 0)
    equal(pair_current[2, (0, 1)], Matrix([0, 0, I, 1]))
    equal(pair_current[2, (2, 3)], Matrix([0, 0, I, -1]))
    assert sum(vector != zeros(4, 1) for vector in pair_current.values()) == 2

    leading_defect = {}
    model_counterterm = {}
    active_orientations = 0
    for left in combinations(range(4), 2):
        for right in combinations(range(4), 2):
            grassmann = exterior_product({left: 1}, {right: 1})
            if not grassmann:
                continue
            for color in range(3):
                j_left = pair_current[color, left]
                j_right = pair_current[color, right]
                if j_left == zeros(4, 1) or j_right == zeros(4, 1):
                    continue
                p = momenta[right[0]] + momenta[right[1]]
                equal(p + momenta[left[0]] + momenta[left[1]], zeros(4, 1))
                z = p.dot(p)
                assert z != 0
                maxwell = z * eye(4) - p * p.T
                leading = kappa * maxwell
                model_contact = leading * (eye(4) + z * leading).inv()
                add_polynomial(leading_defect, grassmann, (j_left.T * leading * j_right)[0] / 2)
                add_polynomial(model_counterterm, grassmann, -(j_left.T * model_contact * j_right)[0] / 2)
                active_orientations += 1
    assert active_orientations == 2
    assert set(leading_defect) == {(0, 1, 2, 3)}
    defect_coefficient = simplify(leading_defect[0, 1, 2, 3])
    counterterm_coefficient = -defect_coefficient
    equal(defect_coefficient, -Rational(20, 3) * tau**2)
    equal(diff(defect_coefficient, tau, 2).subs(tau, 0), -Rational(40, 3))
    equal(diff(counterterm_coefficient, tau, 2).subs(tau, 0), Rational(40, 3))
    equal(
        model_counterterm[0, 1, 2, 3],
        8 * kappa * tau**2 / (1 + 16 * kappa * tau**4),
    )
    print("Four free external gluinos: all null equations, conserved currents, and all Grassmann pairings passed.")
    print("After stripping the existing color factor: exchange defect quadratic coefficient = -20/3; second derivative = -40/3.")
    print("Bare continuum-matching contact: quadratic coefficient = +20/3; second derivative = +40/3.")


if __name__ == "__main__":
    coefficient = filter_taylor_coefficient()
    dense_exchange_fiber()
    four_gluino_polarization(coefficient)
