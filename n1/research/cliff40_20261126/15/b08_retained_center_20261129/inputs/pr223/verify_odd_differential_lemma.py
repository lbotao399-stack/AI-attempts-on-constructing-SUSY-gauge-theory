#!/usr/bin/env python3
"""Exact algebra audit; no physical integral or uniformity claim."""
from __future__ import annotations

import json
import sympy as sp


def zero(matrix):
    return all(sp.expand(entry) == 0 for entry in matrix)


def car_modes(count):
    identity = sp.eye(2)
    parity = sp.diag(1, -1)
    annihilator = sp.Matrix([[0, 1], [0, 0]])
    out = []
    for mode in range(count):
        factors = [parity] * mode + [annihilator]
        factors += [identity] * (count - mode - 1)
        out.append(sp.kronecker_product(*factors))
    return out


def differential_group():
    a, x, y, z = sp.symbols("a x y z", real=True)
    coordinates = (a, x, y, z)
    half = sp.Rational(1, 2)
    # g = a I + i(x sigma_1 + y sigma_2 + z sigma_3).
    # Differentiate f(exp(-i theta sigma_k/2) g) at theta = 0.
    vectors = [
        (x*half, -a*half, -z*half, y*half),
        (y*half, z*half, -a*half, -x*half),
        (z*half, -y*half, x*half, -a*half),
    ]

    def derivative(index, matrix):
        return matrix.applyfunc(lambda value: sp.expand(sum(
            vectors[index][axis] * sp.diff(value, coordinates[axis])
            for axis in range(4)
        )))

    coordinate_column = sp.Matrix(coordinates)
    for first, second, third in [(0, 1, 2), (1, 2, 0), (2, 0, 1)]:
        # This left-action-on-functions convention has the negative bracket.
        assert zero(derivative(first, derivative(second, coordinate_column))
                    - derivative(second, derivative(first, coordinate_column))
                    + derivative(third, coordinate_column))
    radius = sp.Matrix([a*a+x*x+y*y+z*z])
    assert all(zero(derivative(k, radius)) for k in range(3))

    c = car_modes(2)
    identity = sp.eye(4)
    for first in range(2):
        for second in range(2):
            assert zero(c[first]*c[second]+c[second]*c[first])
            assert zero(c[first]*c[second].H+c[second].H*c[first]
                        -(identity if first == second else sp.zeros(4)))

    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1)]
    gamma0 = sp.diag(1, 1, -1, -1)
    zero2 = sp.zeros(2)
    spatial_gamma = [zero2.row_join(sp.I*p).col_join(
        (-sp.I*p).row_join(zero2)) for p in sigma]
    majorana = [c[1].H, -c[0].H, c[0], c[1]]
    scalar_coefficients = [a+x*y+z*z, x+y*z+a*a, y+a*z+x*x]
    psi = sp.Matrix([a+x*y, x+z*a, y*y+a*z, 1+x*z+y])
    unit_points = [(1, 0, 0, 0), (half, half, half, half),
                   (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
                   (sp.Rational(1, 5), sp.Rational(2, 5),
                    sp.Rational(2, 5), sp.Rational(4, 5))]
    assert all(sum(value*value for value in point) == 1 for point in unit_points)

    def nonzero_on_group(matrix):
        return any(not zero(matrix.subs(dict(zip(coordinates, point))))
                   for point in unit_points)

    negative_controls = {"first_derivatives": False,
                         "lie_brackets": False,
                         "second_derivatives": False}
    full_rows = 0
    for output in range(4):
        B = []
        for direction in range(3):
            clifford = gamma0*spatial_gamma[direction]
            row = sum((clifford[output, spinor] * majorana[spinor]
                       for spinor in range(4)), sp.zeros(4))
            B.append(scalar_coefficients[direction] * row)

        def Q(vector):
            return sum((B[k] * derivative(k, vector) for k in range(3)),
                       sp.zeros(4, 1))

        def Q_adjoint(vector):
            return -sum((derivative(k, B[k].H*vector) for k in range(3)),
                        sp.zeros(4, 1))

        actual = Q_adjoint(Q(psi)) + Q(Q_adjoint(psi))
        principal = sp.zeros(4, 1)
        first = sp.zeros(4, 1)
        lie = sp.zeros(4, 1)
        second = sp.zeros(4, 1)
        for e in range(3):
            for f in range(3):
                gram = B[e].H*B[f] + B[f]*B[e].H
                assert zero(gram - gram[0, 0]*identity)
                principal -= derivative(e, gram*derivative(f, psi))
                first += (derivative(e, B[f])*B[e].H
                          -B[e]*derivative(e, B[f].H))*derivative(f, psi)
                lie += B[f]*B[e].H*(
                    derivative(e, derivative(f, psi))
                    -derivative(f, derivative(e, psi)))
                second -= B[f]*derivative(f, derivative(e, B[e].H))*psi

        assert zero(actual-principal-first-lie-second)
        negative_controls["first_derivatives"] |= nonzero_on_group(first)
        negative_controls["lie_brackets"] |= nonzero_on_group(lie)
        negative_controls["second_derivatives"] |= nonzero_on_group(second)
        full_rows += 1
    assert all(negative_controls.values())
    return {"full_spinor_outputs": full_rows,
            "haar_generators": 3,
            "fock_states": 4,
            "principal_gram_pairs": 36,
            "exact_unit_quaternion_control_points": len(unit_points),
            "omission_controls_detected": negative_controls}


def cubic_locality_group():
    c = car_modes(4)
    first = c[0].H*c[0]*(c[1]+2*c[1].H)
    second = c[2].H*c[2]*(3*c[3]+c[3].H)
    assert not zero(first)
    assert not zero(second)
    assert zero(first.H*second+second*first.H)
    assert zero(first*second+second*first)
    whole = first+second
    assert zero(whole.H*whole+whole*whole.H
                -(first.H*first+first*first.H)
                -(second.H*second+second*second.H))
    return {"full_modes": 4, "fock_states": 16,
            "two_disjoint_cubic_terms": True,
            "complete_anticommutator_adds": True}


def main():
    receipt = {
        "scientific_algebra_groups": 2,
        "full_first_order_identity": differential_group(),
        "disjoint_odd_cubic_locality": cubic_locality_group(),
        "uniform_locality_hypotheses_verified_by_this_script": False,
        "physical_integrals_evaluated": 0,
        "completion_credit": 0,
    }
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
