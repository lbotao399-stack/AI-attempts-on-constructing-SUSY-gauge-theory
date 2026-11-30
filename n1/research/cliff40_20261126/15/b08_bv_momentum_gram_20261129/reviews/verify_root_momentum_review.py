#!/usr/bin/env python3
"""Independent exact review of the full momentum Gram and polynomial witness.

The six-state matrices are a complete algebra fixture, not a physical
Wilson system or an evaluation of an interacting thermal center.
The field and derivative computation uses the original plaquette.
No output file is written by this program.
"""
import hashlib
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
PACKET = HERE.parent
INPUT = "241518db6c7078a89101b7c955c6997ca5dba7c6"
TREE = "05b46f992853aaa063f029d7cc6b3f994bc1ae9e"


def rational(value):
    value = sp.cancel(value)
    assert value.is_Rational
    return str(value)


def scalar(value):
    return {"real": rational(sp.re(value)), "imaginary": rational(sp.im(value))}


def main():
    # Direct 2-by-2 matrix calculation; the source proof's scalar
    # orbit argument is checked here through original Lie derivatives.
    sigma = (
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.diag(1, -1),
    )
    identity = sp.eye(2)
    first = (3 * identity + 4 * sp.I * sigma[2]) / 5
    second = (5 * identity + 12 * sp.I * sigma[2]) / 13
    assert sp.simplify(first.H * first) == sp.simplify(second.H * second) == identity
    assert sp.simplify(first.det()) == sp.simplify(second.det()) == 1
    links = (first, identity, identity, second)
    signs = (1, 1, -1, -1)
    oriented = (first, identity, identity, second.H)
    holonomy = oriented[0] * oriented[1] * oriented[2] * oriented[3]
    holonomy = sp.simplify(holonomy)
    trace = sp.trace(holonomy) / 2
    assert holonomy == (63 * identity - 16 * sp.I * sigma[2]) / 65
    assert trace == sp.Rational(63, 65)
    rows = []
    for position in range(4):
        for side in ("left", "right"):
            derivatives = []
            for color in range(3):
                generator = -sp.I * sigma[color] / 2
                derivative = (generator * links[position] if side == "left"
                              else links[position] * generator)
                if signs[position] == -1:
                    derivative = -links[position].H * derivative * links[position].H
                product = sp.eye(2)
                for factor in range(4):
                    product *= derivative if factor == position else oriented[factor]
                derivatives.append(sp.simplify(sp.trace(product) / 2))
            rows.append(derivatives)
    square = sum(value ** 2 for row in rows for value in row)
    assert square == sp.Rational(512, 4225) == 2 * (1 - trace ** 2)
    assert all(sum(value ** 2 for value in row) == sp.Rational(64, 4225) for row in rows)
    f = sp.Symbol("f", real=True)
    polynomial = (f - 1) ** 2 * (f - sp.Rational(3, 5)) ** 2 * (f - sp.Rational(5, 13)) ** 2
    for root in (1, sp.Rational(3, 5), sp.Rational(5, 13)):
        for test in (polynomial, f * polynomial):
            assert test.subs(f, root) == sp.diff(test, f).subs(f, root) == 0
    value = sp.factor(polynomial.subs(f, trace))
    assert value == sp.Rational(1824 ** 2, 65 ** 6)
    coefficient = sp.factor(16 * value ** 2 * (1 - trace ** 2) / (1 + trace ** 2))
    assert coefficient == sp.Rational(2048 * 1824 ** 4, 4097 * 65 ** 12)
    action = 1 - trace + 3 * (1 - sp.Rational(3, 5)) + 3 * (1 - sp.Rational(5, 13))
    assert action == sp.Rational(40, 13)

    # Verify the complete actual-period character sum in Q[z]/Phi_36.
    # Tensoring these three independent identities gives all N^3
    # momenta at N=36; the all-N theorem is the finite geometric sum.
    z = sp.Symbol("z")
    cyclotomic = sp.Poly(sp.cyclotomic_poly(36, z), z, domain=sp.QQ)
    characters = []
    for difference in range(36):
        polynomial_sum = sp.Poly(sum(z ** (difference * x) for x in range(36)), z, domain=sp.QQ)
        remainder = polynomial_sum.rem(cyclotomic).as_expr()
        assert remainder == (36 if difference == 0 else 0)
        characters.append(int(remainder))

    # Complete finite translation fixture: three momenta, two states
    # each, all four output spinors and both ordered boundary legs.
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    charge = zero.row_join(epsilon).col_join(epsilon.row_join(zero))
    gamma0 = sp.diag(1, 1, -1, -1)
    adjoint = -charge * gamma0
    assert adjoint.H * adjoint == adjoint * adjoint == sp.eye(4)
    momenta = (0, 0, 1, 1, 2, 2)
    eigenvalues = (2, 3, 5, 7, 11, 13)
    omega = -sp.Rational(1, 2) + sp.sqrt(3) * sp.I / 2
    character_factors = [[sp.simplify(sum(omega ** ((momenta[r] - momenta[s]) * x)
                                        for x in range(3))) for s in range(6)] for r in range(6)]
    assert all(character_factors[r][s] == (3 if momenta[r] == momenta[s] else 0)
               for r in range(6) for s in range(6))

    first_leg = []
    independent = []
    for a in range(4):
        first_leg.append(sp.Matrix(6, 6, lambda r, s:
            character_factors[r][s] * (sp.Rational((a + 1) * (r + 2) - 2 * (s + 1), 17)
            + sp.I * sp.Rational((a + r + s) % 5 - 2, 19))))
        independent.append(sp.Matrix(6, 6, lambda r, s:
            character_factors[r][s] * (sp.Rational((a + 3) * (s + 1) + r - 4, 23)
            + sp.I * sp.Rational((2 * a + 3 * r + s) % 7 - 3, 29))))
    second_leg = [sum((adjoint[a, b] * first_leg[b].H for b in range(4)), sp.zeros(6))
                  for a in range(4)]
    current = [independent[a] + sum((adjoint[a, b] * independent[b].H for b in range(4)), sp.zeros(6))
               for a in range(4)]
    for a in range(4):
        assert current[a].H == sum((adjoint[a, b] * current[b] for b in range(4)), sp.zeros(6))
        assert first_leg[a].H == sum((adjoint[a, b] * second_leg[b] for b in range(4)), sp.zeros(6))
    columns = (current, first_leg, second_leg)

    def gram(left, right, first_power, second_power, momentum=None):
        return sp.expand(sum(eigenvalues[r] ** first_power * eigenvalues[s] ** second_power
            * sp.conjugate(left[a][r, s]) * right[a][r, s]
            for a in range(4) for r in range(6) for s in range(6)
            if momentum is None or momenta[r] == momenta[s] == momentum))

    forward = sp.Matrix(3, 3, lambda r, s: gram(columns[r], columns[s], 10, 22))
    reverse = sp.Matrix(3, 3, lambda r, s: gram(columns[r], columns[s], 22, 10))
    assert forward == forward.H and reverse == reverse.H
    for indices in ((0,), (1,), (2,), (0, 1), (0, 2), (1, 2), (0, 1, 2)):
        assert forward.extract(indices, indices).det() >= 0
    assert reverse[0, 0] == forward[0, 0]
    assert reverse[1, 1] == forward[2, 2]
    assert reverse[0, 1] == sp.conjugate(forward[0, 2])
    full_boundary = [first_leg[a] + second_leg[a] for a in range(4)]
    boundary_square = gram(full_boundary, full_boundary, 10, 22)
    assert boundary_square == sum(forward[i, j] for i in (1, 2) for j in (1, 2))
    assert sp.re(forward[1, 2]) != 0
    sector_current = [gram(current, current, 10, 22, p) for p in range(3)]
    sector_boundary = [gram(full_boundary, full_boundary, 10, 22, p) for p in range(3)]
    assert all(value > 0 for value in sector_current)
    assert sum(sector_current) == forward[0, 0]
    assert sum(sector_boundary) == boundary_square
    weighted_average = sum(sector_current[p] / forward[0, 0]
                           * sector_boundary[p] / sector_current[p] for p in range(3))
    assert sp.cancel(weighted_average - boundary_square / forward[0, 0]) == 0

    result = {
        "passed": True, "input_commit": INPUT, "input_tree": TREE,
        "reviewer": "/root", "reviewed_author": "/root/staple_tensor_extension",
        "additional_primary_groups": 0, "new_completion_credit": 0,
        "program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "actual_plaquette_derivatives": [[rational(value) for value in row] for row in rows],
        "actual_complete_derivative_square": rational(square),
        "actual_test_value": rational(value),
        "actual_pointwise_witness_coefficient": rational(coefficient),
        "actual_spatial_action_over_beta": rational(action),
        "complete_N36_character_difference_sums": characters,
        "finite_gram_fixture_momenta": list(momenta),
        "finite_gram_fixture_arc_powers": [10, 22],
        "finite_complete_three_by_three_gram": [[scalar(forward[r, s]) for s in range(3)] for r in range(3)],
        "finite_all_sector_current_squares": [rational(entry) for entry in sector_current],
        "finite_all_sector_boundary_squares": [rational(entry) for entry in sector_boundary],
        "finite_complete_mixed_leg_real_part": rational(sp.re(forward[1, 2])),
        "finite_actual_weighted_average_identity": True,
        "analytic_all_momentum_current_nonvanishing_reviewed": True,
        "physical_interacting_haar_centers_evaluated": 0,
        "physical_thermal_relative_margin_certified": False,
        "physical_signed_endpoints_certified": False,
        "all_momentum_derivative_gram_strictness_inferred": False,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
