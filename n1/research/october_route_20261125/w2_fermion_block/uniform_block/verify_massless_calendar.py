#!/usr/bin/env python3
"""Exact controls for the even-calendar compact massless obstruction.

The path operator is compressed only by the proved spatial-translation
symmetry. It retains arbitrary temporal fields and all spin/color entries.
This does not numerically certify an interacting RG or a Calendar instance.
"""

import argparse
import hashlib
from itertools import permutations, product
import json
from pathlib import Path

import sympy as sp
from sympy.polys.domains import QQ
from sympy.polys.rings import ring


R, c, s = ring("c,s", QQ)
ZERO, ONE = R.zero, R.one


def identity3():
    return tuple(tuple(ONE if i == j else ZERO for j in range(3))
                 for i in range(3))


def zero3():
    return tuple(tuple(ZERO for _ in range(3)) for _ in range(3))


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(ar, br)) for ar, br in zip(a, b))


def scale(k, a):
    return tuple(tuple(k*x for x in row) for row in a)


def multiply(a, b):
    return tuple(tuple(sum((a[i][k]*b[k][j] for k in range(3)), ZERO)
                       for j in range(3)) for i in range(3))


def transpose(a):
    return tuple(zip(*a))


def at_cosine(value, cosine):
    # Exact specialization in Q[c,s], retaining the formal sine variable.
    out = {}
    for (c_power, s_power), coefficient in value.items():
        out[s_power] = out.get(s_power, QQ.zero)+coefficient*cosine**c_power
    return {power: coefficient for power, coefficient in out.items()
            if coefficient}


IDENTITY = identity3()
SEAM = ((ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, -ONE))
SPATIAL = (
    ((ONE, ZERO, ZERO), (ZERO, c, -s), (ZERO, s, c)),
    ((c, ZERO, s), (ZERO, ONE, ZERO), (-s, ZERO, c)),
    IDENTITY,
)


def path_operator(seam, n_time=12):
    assert n_time % 12 == 0
    actual = {}
    paths = 0
    for coarse in range(n_time//3):
        center = 3*coarse
        for endpoint in product((-1, 0, 1), repeat=4):
            orders = list(permutations(mu for mu in range(4) if endpoint[mu]))
            mean = zero3()
            for order in orders:
                time = center
                transport = IDENTITY
                for axis in order:
                    sign = endpoint[axis]
                    if axis == 0:
                        origin = time if sign == 1 else (time-1) % n_time
                        link = SEAM if origin == seam else IDENTITY
                        time = (time+sign) % n_time
                    else:
                        link = SPATIAL[axis-1]
                        if sign == -1:
                            link = transpose(link)
                    transport = multiply(transport, link)
                assert time == (center+endpoint[0]) % n_time
                mean = add(mean, scale(QQ(1, len(orders)), transport))
                paths += 1
            key = coarse, (center+endpoint[0]) % n_time
            actual[key] = add(actual.get(key, zero3()), scale(QQ(1, 9), mean))

    expected = {}
    spatial_sum = ((ONE+2*c, ZERO, ZERO),
                   (ZERO, ONE+2*c, ZERO),
                   (ZERO, ZERO, (ONE+2*c)**2/3))
    for coarse in range(n_time//3):
        center = 3*coarse
        for time_offset in (-1, 0, 1):
            if time_offset == 0:
                link = IDENTITY
            else:
                origin = center if time_offset == 1 else (center-1) % n_time
                link = SEAM if origin == seam else IDENTITY
            expected[coarse, (center+time_offset) % n_time] = multiply(spatial_sum, link)
    assert actual == expected
    assert paths == (n_time//3)*633
    for block in actual.values():
        for row in block:
            for value in row:
                assert not at_cosine(value, QQ(-1, 2))
    for coarse in range(n_time//3):
        row_sum = zero3()
        for (out, _), value in actual.items():
            if out == coarse:
                row_sum = add(row_sum, value)
        for column in (0, 1):
            for row in range(3):
                assert row_sum[row][column] == (
                    3*(ONE+2*c) if row == column else ZERO)
    return {
        "fine_time_slices": n_time,
        "coarse_time_slices": n_time//3,
        "seam_forward_origin": seam,
        "fine_arbitrary_time_spin_color_coordinates": 12*n_time,
        "coarse_arbitrary_time_spin_color_coordinates": 4*n_time,
        "paths_per_coarse_cell": 633,
        "total_paths_enumerated": paths,
        "all_color_time_operator_entries_equal_factorization": True,
        "spin_action": "Identity on all four spin components",
        "terminal_cosine_minus_half_annihilates_entire_sector": True,
        "selected_constant_plane_amplitude": "3(1+2c)",
        "unit_normalized_step_overlap": "(1+2c)/3",
    }


def spin_and_reducing_vector():
    cosine, sine = sp.symbols("cosine sine", real=True)
    identity = sp.eye(2)
    sigma = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1)]
    gamma = [sp.kronecker_product(sigma[2], identity)]
    gamma += [-sp.kronecker_product(sigma[1], a) for a in sigma]
    charge = sp.kronecker_product(sigma[0], sp.I*sigma[1])
    gamma5 = gamma[0]*gamma[1]*gamma[2]*gamma[3]
    reality = charge*gamma5
    k1 = sp.Matrix([[0, 0, 0], [0, 0, -1], [0, 1, 0]])
    k2 = sp.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    wilson = sp.diag(1-cosine, 1-cosine, 2*(1-cosine))
    matrix = sp.kronecker_product(sp.eye(4), wilson)
    matrix += sine*(sp.kronecker_product(gamma[1], k1)
                    +sp.kronecker_product(gamma[2], k2))
    full_charge = sp.kronecker_product(charge, sp.eye(3))
    full_reality = sp.kronecker_product(reality, sp.eye(3))
    assert full_charge*matrix+(full_charge*matrix).T == sp.zeros(12)
    assert full_reality*matrix*full_reality.inv() == sp.conjugate(matrix)
    vectors = 0
    for sign in (1, -1):
        spinors = (gamma[1]*gamma[2]-sign*sp.I*sp.eye(4)).nullspace()
        assert len(spinors) == 2
        color = sp.Matrix([1, sign*sp.I, 0])
        assert sp.diag(1, 1, -1)*color == color
        for spinor in spinors:
            vector = sp.kronecker_product(spinor, color)
            assert (matrix*vector-(1-cosine)*vector).applyfunc(sp.expand) == sp.zeros(12, 1)
            assert (matrix.conjugate().T*vector-(1-cosine)*vector).applyfunc(sp.expand) == sp.zeros(12, 1)
            vectors += 1
    return {
        "spin_color_matrix_dimension": 12,
        "reducing_eigenvectors_checked": vectors,
        "eigenvalue": "1-cos(alpha)",
        "both_D_and_D_adjoint_eigenvector_identities": True,
        "thermal_seam_fixes_selected_color_plane": True,
        "Majorana_skewness": True,
        "quaternionic_reality": True,
        "arithmetic": "Exact Q(i)[cosine,sine]",
    }


def telescope_and_calendar():
    # Chebyshev recurrence; verify the finite geometric product as a
    # polynomial identity, not by evaluating trigonometric approximations.
    max_degree = (3**6-1)//2
    chebyshev = [ONE, c]
    for _ in range(2, max_degree+1):
        chebyshev.append(2*c*chebyshev[-1]-chebyshev[-2])
    rows = []
    for j in range(1, 7):
        b = 3**j
        product_value = ONE
        for r in range(j):
            product_value *= ONE+2*chebyshev[3**r]
        dirichlet = ONE+2*sum(chebyshev[1:(b-1)//2+1], ZERO)
        assert product_value == dirichlet
        sides = [12*b//3**r for r in range(j+2)]
        assert sides[-1] == 4 and all(side % 4 == 0 for side in sides)
        assert all(a == 3*b_side for a, b_side in zip(sides, sides[1:]))
        rows.append({"substeps": j, "b": b, "H1_calendar_sides": sides,
                     "integer_polynomial_degree": (b-1)//2,
                     "exact_overlap_product_identity": True})
    b, sine_value = sp.symbols("b sine_value", positive=True)
    overlap = sp.sqrt(3)/(2*b*sine_value)
    assert sp.simplify(overlap**2/(b*2*sine_value**2)
                       -3/(8*b**3*sine_value**4)) == 0
    assert sp.simplify(3/(8*b**3*(sp.pi/(3*b))**4)
                       -243*b/(8*sp.pi**4)) == 0
    return rows


def plaquette_traces():
    # Here cosine and sine refer to the fundamental link angle pi/(3b).
    cosine, sine = sp.symbols("fundamental_cosine fundamental_sine", real=True)
    pauli1 = sp.Matrix([[0, 1], [1, 0]])
    pauli2 = sp.Matrix([[0, -sp.I], [sp.I, 0]])
    pauli3 = sp.diag(1, -1)
    first = cosine*sp.eye(2)-sp.I*sine*pauli1
    second = cosine*sp.eye(2)-sp.I*sine*pauli2
    temporal = sp.I*pauli3
    spatial_trace = sp.expand(sp.trace(first*second*first.conjugate().T*second.conjugate().T))
    assert spatial_trace == 2*cosine**4+4*cosine**2*sine**2-2*sine**4
    assert sp.expand(spatial_trace.subs(cosine**2, 1-sine**2)) == 2-4*sine**4
    seam_trace = sp.expand(sp.trace(temporal*first*temporal.conjugate().T*first.conjugate().T))
    assert seam_trace == 2*cosine**2-2*sine**2
    assert sp.expand(seam_trace.subs(cosine**2, 1-sine**2)) == 2-4*sine**2
    return {"SU2_chord_squared": "2-Re tr(U_plaquette)",
            "seam_spatial_chord": "2 sin(pi/(3b))",
            "spatial12_chord": "2 sin(pi/(3b))^2",
            "maximum_fine_chord": "2 sin(pi/(3b))",
            "tested_coarse_seam_spatial_chord": "sqrt(3)",
            "exact_Pauli_polynomial_trace_identities": True,
            "October_chord_source": "YM/Gauge/MatrixGroup.lean",
            "October_pin": "3456e5e75cf8d4cd558955a5c7638fba2d68f464"}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    fixtures = [path_operator(seam) for seam in (1, 11)]
    spin = spin_and_reducing_vector()
    calendars = telescope_and_calendar()
    plaquettes = plaquette_traces()
    path = Path(__file__).resolve()
    result = {
        "schema": 1, "status": "PASS", "task": "W2 scope addendum, Issue116",
        "author": "ChatGPT, GPT-6 Astra Pro, uniform_block agent",
        "human_operator": "Li Botao", "sympy": sp.__version__,
        "arithmetic": "Exact polynomial rings over rational and Gaussian rational coefficients",
        "proof_sha256": hashlib.sha256(path.with_name("compact_massless_calendar_obstruction.md").read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
        "canonical_pin": "82be13a88f2fc0b8f30fa39f2201da0fc538b63f",
        "N15_pin": "17afe8b9a789252b287ff4faab11af546ad16052",
        "full_arbitrary_time_operator_fixtures": fixtures,
        "spin_color": spin, "exact_telescope_calendars": calendars,
        "exact_plaquette_chords": plaquettes,
        "bound": "||(D_j+Q^TQ)^(-1)|| >= 3/(8 b^3 sin(pi/(3b))^4) > 243 b/(8 pi^4)",
        "scope": "Exact symmetry-sector algebra. Written proof supplies full-space positivity, reducing-sector covariance compression and the all-j estimate.",
        "excluded_claims": ["a constructed October Calendar/Fits instance",
                            "closure of a restricted interacting RG domain",
                            "new milestone credit", "Lean verification"],
    }
    if args.output:
        args.output.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": "PASS", "paths": sum(x["total_paths_enumerated"] for x in fixtures),
                      "arbitrary_time_fixtures": len(fixtures),
                      "full_spin_color_reducing_vectors": spin["reducing_eigenvectors_checked"],
                      "exact_calendars": len(calendars)}))


if __name__ == "__main__":
    main()
