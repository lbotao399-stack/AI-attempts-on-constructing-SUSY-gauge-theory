"""Exact identities and constants in the 2^4 AP/P cubic-source obstruction."""

from fractions import Fraction
from itertools import product

import sympy as sp


def spin_checks():
    eye = sp.eye(4)
    zero = sp.zeros(2)
    pauli = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    )
    gamma = [sp.diag(1, 1, -1, -1)]
    for sigma in pauli:
        upper = zero.row_join(sp.I * sigma)
        lower = (-sp.I * sigma).row_join(zero)
        gamma.append(upper.col_join(lower))
    chirality = gamma[0] * gamma[1] * gamma[2] * gamma[3]
    half_turn = gamma[0] * gamma[2]
    target = ((eye + chirality) * (eye - sp.I * half_turn)) / 4
    assert target.H == target and target**2 == target and sp.trace(target) == 1
    assert half_turn * target == sp.I * target
    for direction, reflection_sign in enumerate((-1, 1, -1, 1)):
        assert half_turn * gamma[direction] * half_turn.H == reflection_sign * gamma[direction]
    quarter_turn = (eye + gamma[0] * gamma[1]) / sp.sqrt(2)
    assert quarter_turn * gamma[1] * quarter_turn.H == gamma[0]
    spatial = quarter_turn.H * target * quarter_turn
    for polarization in (target, spatial):
        assert sp.trace(polarization) == 1
        assert all(sp.trace(polarization * axis) == 0 for axis in gamma)
    print("Spin lifts, rank-one chiral spin tests and all projector weights verified.")


def color_checks():
    w, x, y, z = sp.symbols("w x y z")
    vector = sp.Matrix([x, y, z])
    squared_norm = w**2 + x**2 + y**2 + z**2
    cross = sp.Matrix([[0, -z, y], [z, 0, -x], [-y, x, 0]])
    # Matrix of v -> q v q* for arbitrary, possibly unnormalized, q.
    rotation = ((w**2 - vector.dot(vector)) * sp.eye(3)
                + 2 * vector * vector.T + 2 * w * cross)
    identity = squared_norm * sp.eye(3)
    assert sp.expand((identity - rotation).det()) == 0
    assert sp.expand((identity + rotation).det() - 8 * w**2 * squared_norm**2) == 0
    print("Quaternion polynomial determinants verified, including all coefficients.")


def pfaffian(matrix):
    if not matrix.rows:
        return sp.Integer(1)
    return sum(
        (-1) ** (j + 1) * matrix[0, j]
        * pfaffian(matrix.extract(list(range(1, j)) + list(range(j + 1, matrix.rows)),
                                 list(range(1, j)) + list(range(j + 1, matrix.cols))))
        for j in range(1, matrix.cols)
    )


def contraction_checks():
    rows = sp.Matrix(3, 3, sp.symbols("k0:9"))
    reverse = sp.eye(3)[:, ::-1]  # second endpoint's Grassmann ordering
    internal = sp.symbols("s0:6")

    def skew(a, b, c):
        return sp.Matrix([[0, a, b], [-a, 0, c], [-b, -c, 0]])

    upper = skew(*internal[:3]).row_join(rows * reverse)
    lower = (-(rows * reverse).T).row_join(skew(*internal[3:]))
    wick = sp.expand(pfaffian(upper.col_join(lower)))
    remainder = sp.expand(wick - rows.det())
    assert len(remainder.as_ordered_terms()) == 9
    for term in remainder.as_ordered_terms():
        assert sum(term.count(x) for x in internal[:3]) == 1
        assert sum(term.count(x) for x in internal[3:]) == 1
        assert sum(term.count(x) for x in rows) == 1
    print("Six-source Pfaffian: crossed determinant sign and nine remaining pairings verified.")


def flat_check():
    # m=0 on 2^4, flat links. The chiral spin contraction removes gamma terms.
    scalar = Fraction()
    for signs in product((-1, 1), repeat=3):
        real_dirac = 4 - sum(signs)
        scalar += signs[0] * Fraction(real_dirac, real_dirac**2 + 1) / 8
    assert scalar == Fraction(19, 325)
    print(f"Flat control at m=0: spatial cubic ({scalar})^3, temporal cubic 0.")


def bound_checks():
    # For d>=64 these are the worst endpoint values after extracting powers of d.
    denominator = 1 - Fraction(16, 64**2)
    assert 64 / denominator <= 65 and 16 / denominator <= 17
    one_plus_u = Fraction(17, 16)
    assert 1 + Fraction(65, 64**2) <= one_plus_u
    assert 3 * 65 * one_plus_u**2 + 9 * 17**2 * one_plus_u <= 3000
    assert 1 - Fraction(12, 32 - 4) >= Fraction(1, 2)
    assert Fraction(3000, 224**2) < Fraction(1, 16)
    print("Conditional Haar and uniform Wick-error constants verified exactly.")


if __name__ == "__main__":
    spin_checks()
    color_checks()
    contraction_checks()
    flat_check()
    bound_checks()
