#!/usr/bin/env python3
"""Exact center-group and local Haar checks; no physical-volume quadrature.

Default execution is read-only and compares against the frozen receipt.
--write explicitly writes a receipt after all exact checks pass.
All arithmetic in scientific checks is integer, rational, or symbolic.
"""

from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import math
from collections import Counter
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
RECEIPT = ROOT / "exact_center_sign_and_local_haar_certificate.json"
INPUTS = {
    "current_and_ward.md": (
        "05529a8a27a14f7d99d927dc5f1daac5a51e85f5",
        "9c63317279d75f739fbdd8c7ade92a0da6f30ab1b3fe16a0d9f10f2d4573cbd9",
    ),
    "original_condition.md": (
        "9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba",
        "14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f",
    ),
}


class Checks:
    def __init__(self) -> None:
        self.count = 0

    def check(self, condition: bool, label: str) -> None:
        self.count += 1
        if not condition:
            raise AssertionError(label)

    def matrix(self, actual: sp.Matrix, expected: sp.Matrix, label: str) -> None:
        self.check(actual.shape == expected.shape, label + ": shape")
        for row in range(actual.rows):
            for col in range(actual.cols):
                self.check(
                    sp.expand(actual[row, col] - expected[row, col]) == 0,
                    f"{label}: entry {row},{col}",
                )


q = sp.symbols("q0:4", real=True)
pauli = [
    sp.Matrix([[0, 1], [1, 0]]),
    sp.Matrix([[0, -sp.I], [sp.I, 0]]),
    sp.diag(1, -1),
]
color_generators = [-sp.I * matrix / 2 for matrix in pauli]
holonomy = q[0] * sp.eye(2) + sum(
    (sp.I * q[index + 1] * pauli[index] for index in range(3)), sp.zeros(2)
)
reverse_holonomy = q[0] * sp.eye(2) - sum(
    (sp.I * q[index + 1] * pauli[index] for index in range(3)), sp.zeros(2)
)
leaf = (holonomy - reverse_holonomy) / 8
leaf_color = [-q[index + 1] / 2 for index in range(3)]


def odd_double_factorial(number: int) -> int:
    if number < 1:
        return 1
    return math.prod(range(number, 0, -2))


def haar_monomial(exponents: tuple[int, ...]) -> sp.Rational:
    if any(exponent % 2 for exponent in exponents):
        return sp.Integer(0)
    half = [exponent // 2 for exponent in exponents]
    total = sum(half)
    numerator = math.prod(odd_double_factorial(2 * power - 1) for power in half)
    return sp.Rational(numerator, 2**total * math.factorial(total + 1))


def haar(polynomial: sp.Expr) -> sp.Expr:
    return sp.expand(
        sum(
            coefficient * haar_monomial(exponents)
            for exponents, coefficient in sp.Poly(sp.expand(polynomial), *q).terms()
        )
    )


def haar_color_and_moments() -> dict:
    checks = Checks()
    radius_squared = sum(coordinate**2 for coordinate in q)
    checks.matrix(
        holonomy * reverse_holonomy,
        radius_squared * sp.eye(2),
        "quaternion multiplication",
    )
    checks.check(sp.expand(holonomy.det() - radius_squared) == 0, "determinant")
    checks.matrix(
        leaf,
        sum(
            (color_generators[index] * leaf_color[index] for index in range(3)),
            sp.zeros(2),
        ),
        "original clover leaf normalization",
    )
    checks.matrix(
        q[0] * leaf,
        (holonomy**2 - reverse_holonomy**2) / 16,
        "exact center dressing",
    )
    for power in range(6):
        checks.check(haar(radius_squared**power) == 1, "sphere radial moments")
    for a in range(4):
        checks.check(haar(q[a] ** 2) == sp.Rational(1, 4), "second moments")
        checks.check(haar(q[a] ** 4) == sp.Rational(1, 8), "fourth moments")
        for b in range(4):
            if a != b:
                checks.check(
                    haar(q[a] ** 2 * q[b] ** 2) == sp.Rational(1, 24),
                    "distinct fourth moments",
                )
    adjoint = sp.Matrix(
        3,
        3,
        lambda b, c: sp.expand(
            -2
            * sp.trace(
                color_generators[b]
                * holonomy
                * color_generators[c]
                * reverse_holonomy
            )
        ),
    )
    explicit_adjoint = sp.Matrix(
        3,
        3,
        lambda b, c: (
            (q[0] ** 2 - sum(coordinate**2 for coordinate in q[1:]))
            * int(b == c)
            + 2 * q[b + 1] * q[c + 1]
            + 2
            * q[0]
            * sum(sp.LeviCivita(b, c, d) * q[d + 1] for d in range(3))
        ),
    )
    checks.matrix(adjoint, explicit_adjoint, "adjoint convention")
    checks.matrix(
        adjoint.xreplace({coordinate: -coordinate for coordinate in q}),
        adjoint,
        "all adjoint links center invariant",
    )
    tensor_values = []
    for a in range(3):
        generator_adjoint = sp.Matrix(
            3,
            3,
            lambda b, c: -2
            * sp.trace(
                color_generators[b]
                * (
                    color_generators[a] * color_generators[c]
                    - color_generators[c] * color_generators[a]
                )
            ),
        )
        checks.matrix(
            generator_adjoint,
            sp.Matrix(3, 3, lambda b, c: -sp.LeviCivita(b, c, a)),
            "generator adjoint sign",
        )
        actual = (q[0] * leaf_color[a] * adjoint).applyfunc(haar)
        checks.matrix(actual, generator_adjoint / 24, "nonzero local Haar tensor")
        checks.matrix(
            (leaf_color[a] * adjoint).applyfunc(haar),
            sp.zeros(3),
            "undressed odd local Haar tensor",
        )
        checks.matrix(actual + actual.T, sp.zeros(3), "tensor antisymmetry")
        tensor_values.append([[str(value) for value in row] for row in actual.tolist()])
        for b in range(3):
            checks.check(
                haar(leaf_color[a] * leaf_color[b])
                == sp.Rational(int(a == b), 16),
                "original covariance",
            )
            checks.check(
                haar(q[0] ** 2 * leaf_color[a] * leaf_color[b])
                == sp.Rational(int(a == b), 96),
                "dressed covariance",
            )
    return {
        "exact_assertions": checks.count,
        "original_single_leaf_color_covariance": "delta_ab/16",
        "dressed_single_leaf_color_covariance": "delta_ab/96",
        "dressed_leaf_adjoint_tensor": tensor_values,
        "tensor_identity": "integral x_p F_p^a Ad(U_p) dU = ad(T_a)/24",
        "physical_separated_ward_scalar_evaluated": False,
    }


def shifted(site: tuple[int, ...], axis: int, amount: int, period: int) -> tuple[int, ...]:
    coordinates = list(site)
    coordinates[axis] = (coordinates[axis] + amount) % period
    return tuple(coordinates)


def path_edges(site: tuple[int, ...], path: tuple[int, ...], period: int) -> frozenset:
    current = site
    edges = []
    for step in path:
        axis = abs(step) - 1
        following = shifted(current, axis, 1 if step > 0 else -1, period)
        edges.append((current if step > 0 else following, axis))
        current = following
    if current != site:
        raise AssertionError("path did not close")
    if len(set(edges)) != len(path):
        raise AssertionError("an elementary path repeated an unoriented edge")
    return frozenset(edges)


def positive_face(site: tuple[int, ...], first: int, second: int, period: int) -> frozenset:
    return path_edges(site, (first + 1, second + 1, -first - 1, -second - 1), period)


def clover_leaves(site: tuple[int, ...], period: int) -> list[frozenset]:
    leaves = []
    for mu, nu in itertools.combinations(range(1, 5), 2):
        for path in (
            (mu, nu, -mu, -nu),
            (nu, -mu, -nu, mu),
            (-mu, -nu, mu, nu),
            (-nu, mu, nu, -mu),
        ):
            leaves.append(path_edges(site, path, period))
    return leaves


def clover_geometry() -> dict:
    checks = Checks()
    periods = [36, 39, 72]
    records = []
    origin = (0, 0, 0, 0)
    for period in periods:
        incident = {
            (shifted(origin, axis, displacement, period), axis)
            for axis in range(4)
            for displacement in (0, -1)
        }
        leaves = clover_leaves(origin, period)
        checks.check(len(incident) == 8, "eight distinct incident links")
        checks.check(len(leaves) == len(set(leaves)) == 24, "24 original clover leaves")
        outer = set()
        for leaf_edges in leaves:
            checks.check(len(leaf_edges & incident) == 2, "two incident links per leaf")
            new_outer = leaf_edges - incident
            checks.check(len(new_outer) == 2, "two outer links per leaf")
            checks.check(not (new_outer & outer), "pairwise disjoint outer link pairs")
            outer.update(new_outer)
        checks.check(len(outer) == 48, "all 48 outer links distinct")
        checks.check(len(incident | outer) == 56, "complete 56-link local neighborhood")
        for first, second in itertools.combinations(leaves, 2):
            checks.check(len(first & second) <= 1, "distinct original leaves share at most one edge")
        fixed_face = positive_face(origin, 0, 1, period)
        all_neighbors = set()
        for start, axis in fixed_face:
            for other in range(4):
                if other == axis:
                    continue
                all_neighbors.add(positive_face(start, axis, other, period))
                all_neighbors.add(
                    positive_face(shifted(start, other, -1, period), axis, other, period)
                )
        checks.check(fixed_face in all_neighbors, "containing-face construction includes original")
        for other_face in all_neighbors - {fixed_face}:
            checks.check(len(fixed_face & other_face) == 1, "all faces meeting an original edge")
        probe_times = {period - 1, 0, 1}
        for sink_time in (period // 3 - 1, period // 3, period // 3 + 1):
            sink_times = {(sink_time + delta) % period for delta in (-1, 0, 1)}
            checks.check(not probe_times.intersection(sink_times), "original separated clover support")
        records.append({
            "N": period,
            "t": period // 3,
            "clover_leaves": len(leaves),
            "incident_links": len(incident),
            "outer_links": len(outer),
            "distinct_faces_meeting_an_original_face_edge": len(all_neighbors),
        })
    return {
        "exact_assertions": checks.count,
        "original_geometry_checks": records,
        "complete_physical_N_integral_evaluated": False,
    }


def full_spinor_gram() -> dict:
    checks = Checks()
    zero = sp.zeros(2)
    gamma = [sp.diag(1, 1, -1, -1)] + [
        zero.row_join(sp.I * sigma).col_join((-sp.I * sigma).row_join(zero))
        for sigma in pauli
    ]
    for mu in range(4):
        checks.matrix(gamma[mu].H, gamma[mu], "Hermitian full gamma matrix")
        for nu in range(4):
            checks.matrix(
                gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                2 * int(mu == nu) * sp.eye(4),
                "full four-spinor Clifford relation",
            )
    curvature = sp.symbols("f0:18", real=True)
    planes = list(itertools.combinations(range(4), 2))
    chi_blocks = [sp.zeros(4) for _ in range(3)]
    current_blocks = [sp.zeros(4) for _ in range(3)]
    mixing_blocks = [sp.zeros(4) for _ in range(3)]
    electric_blocks = [sp.zeros(4) for _ in range(3)]
    magnetic_blocks = [sp.zeros(4) for _ in range(3)]
    for plane, (mu, nu) in enumerate(planes):
        clifford = gamma[mu] * gamma[nu]
        for color in range(3):
            coefficient = curvature[plane * 3 + color]
            chi_blocks[color] += coefficient * clifford
            current_blocks[color] += coefficient * clifford * gamma[0]
            if mu == 0:
                electric_blocks[color] += coefficient * clifford
                mixing_blocks[color] += coefficient * gamma[nu]
            else:
                magnetic_blocks[color] += coefficient * clifford
    chi = sp.Matrix.hstack(*chi_blocks)
    current = sp.Matrix.hstack(*current_blocks)
    mixing = sp.Matrix.hstack(*mixing_blocks)
    electric = sp.Matrix.hstack(*electric_blocks)
    magnetic = sp.Matrix.hstack(*magnetic_blocks)
    checks.check(chi.shape == current.shape == mixing.shape == (4, 12), "full rows")
    checks.matrix(chi, electric + magnetic, "complete electric magnetic sum")
    checks.matrix(current, gamma[0] * (magnetic - electric), "signed current orientation")
    checks.matrix(mixing, gamma[0] * electric, "mixing current orientation")

    def covariance(polynomial: sp.Expr, variance: sp.Rational) -> sp.Expr:
        answer = sp.Integer(0)
        for exponents, coefficient in sp.Poly(sp.expand(polynomial), *curvature).terms():
            if coefficient == 0:
                continue
            if sum(exponents) != 2:
                raise AssertionError("Gram integrand is not a homogeneous quadratic")
            if 2 in exponents:
                answer += coefficient * variance
        return sp.expand(answer)

    table = {}
    for name, variance in (("original", sp.Rational(1, 4)), ("dressed", sp.Rational(1, 24))):
        expected = {
            "chi": 18 * variance,
            "S0": 18 * variance,
            "T0": 9 * variance,
        }
        for row_name, row in (("chi", chi), ("S0", current), ("T0", mixing)):
            actual = (row * row.H).applyfunc(lambda expression: covariance(expression, variance))
            checks.matrix(actual, expected[row_name] * sp.eye(4), "complete local row Haar Gram")
        checks.matrix(
            (electric * magnetic.H).applyfunc(lambda expression: covariance(expression, variance)),
            sp.zeros(4),
            "bare local electric magnetic Gram",
        )
        table[name] = {key: str(value) + " * I_4" for key, value in expected.items()}
    return {
        "exact_assertions": checks.count,
        "full_output_spinor_positions": 4,
        "full_input_color_spinor_positions": 12,
        "bare_local_row_integrals": table,
        "Pfaffian_weighted_separated_Gram_computed": False,
    }


def center_sign_cube_and_independent_histories() -> dict:
    checks = Checks()
    origin = (0, 0, 0, 0)
    faces = []
    for fixed_axis in range(3):
        variable_axes = [axis for axis in range(3) if axis != fixed_axis]
        for side in (0, 1):
            faces.append(
                positive_face(shifted(origin, fixed_axis, side, 36), *variable_axes, 36)
            )
    edges = sorted(set().union(*faces))
    checks.check(len(faces) == 6 and len(edges) == 12, "complete elementary cube")
    face_masks = [sum(1 << edges.index(edge) for edge in face) for face in faces]
    multiplicity = Counter()
    for edge_assignment in range(1 << 12):
        face_assignment = sum(
            ((edge_assignment & face_mask).bit_count() % 2) << index
            for index, face_mask in enumerate(face_masks)
        )
        multiplicity[face_assignment] += 1
    checks.check(len(multiplicity) == 32, "32 possible face-sign assignments")
    for face_assignment in range(64):
        checks.check(
            multiplicity[face_assignment] == (128 if face_assignment.bit_count() % 2 == 0 else 0),
            "exact center-group multiplicity",
        )
    character_average = {}
    for source_subset in range(64):
        actual = sp.Rational(
            sum(
                count * (-1) ** ((source_subset & signs).bit_count())
                for signs, count in multiplicity.items()
            ),
            1 << 12,
        )
        character_average[source_subset] = actual
        checks.check(actual == int(source_subset in (0, 63)), "all exact cube character means")
    for source_subset in range(64):
        for weight_subset in range(64):
            checks.check(
                character_average[source_subset ^ weight_subset]
                == int(weight_subset in (source_subset, source_subset ^ 63)),
                "all coefficients of complete cube surface formula",
            )
    weights = tuple(map(sp.Rational, ("-1/3", "2/5", "3/7", "1/4", "2/9", "1/6")))

    def subset_product(subset: int) -> sp.Expr:
        return sp.prod(weights[index] for index in range(6) if subset & (1 << index))

    def weighted_sum(source_subset: int) -> sp.Expr:
        return sp.cancel(
            sum(
                count
                * (-1) ** ((source_subset & signs).bit_count())
                * sp.prod(
                    1 + (-1) ** ((signs >> index) & 1) * weights[index]
                    for index in range(6)
                )
                for signs, count in multiplicity.items()
            )
            / (1 << 12)
        )

    for source_subset in range(64):
        checks.check(
            weighted_sum(source_subset)
            == subset_product(source_subset) + subset_product(source_subset ^ 63),
            "exact rational complete weighted group average",
        )
    checks.check(weighted_sum(3) == -sp.Rational(163, 1260), "signed auxiliary pair kernel")
    independent = weighted_sum(3) * weighted_sum(12)
    reused = weighted_sum(3 ^ 12) * weighted_sum(0)
    checks.check(independent != reused, "two independent histories cannot be identified")
    return {
        "exact_assertions": checks.count,
        "complete_cube_edge_assignments": 1 << 12,
        "source_subsets_checked": 64,
        "source_weight_subset_coefficients_checked": 64 * 64,
        "auxiliary_rational_tanh_arguments": [str(value) for value in weights],
        "auxiliary_signed_pair_kernel": str(weighted_sum(3)),
        "independent_history_product": str(independent),
        "one_history_reuse_product": str(reused),
        "history_reuse_difference": str(independent - reused),
        "physical_original_lattice_center_evaluated": False,
        "physical_trace_realizability_of_auxiliary_weights_asserted": False,
    }


def coefficient_and_full_response() -> dict:
    checks = Checks()
    beta, mass = sp.symbols("beta mass", real=True)
    coefficients = sp.symbols("a0:18", real=True)
    names = ("c1", "c2", "s1", "s2", "tau1", "tau2")
    rows = {
        name: sum(coefficients[3 * index + power] * beta ** (power + 2) for power in range(3))
        for index, name in enumerate(names)
    }
    numerator = sp.expand(rows["s2"] * rows["tau1"] - rows["s1"] * rows["tau2"])
    determinant = sp.expand(rows["c1"] * rows["tau2"] - rows["c2"] * rows["tau1"])
    for power in range(4):
        checks.check(numerator.coeff(beta, power) == 0, "original numerator order below four")
        checks.check(determinant.coeff(beta, power) == 0, "original determinant order below four")
    checks.check(
        numerator.coeff(beta, 4) == coefficients[9] * coefficients[12] - coefficients[6] * coefficients[15],
        "original order-four numerator keeps two ordered products",
    )
    checks.check(
        determinant.coeff(beta, 4) == coefficients[0] * coefficients[15] - coefficients[3] * coefficients[12],
        "original order-four determinant keeps two ordered products",
    )
    b1 = -rows["s1"] - mass * rows["c1"]
    b2 = -rows["s2"] - mass * rows["c2"]
    checks.check(
        sp.expand(numerator - (b1 * rows["tau2"] - b2 * rows["tau1"] + mass * determinant)) == 0,
        "complete Ward identity after integration by parts",
    )
    z, phi, sigma, phi_sigma = sp.symbols("Z Phi Sigma PhiSigma", nonzero=True)
    direct_connected = (-phi_sigma * z + phi * sigma) / z**2
    connected = -phi_sigma / z + (phi / z) * (sigma / z)
    checks.check(sp.cancel(direct_connected - connected) == 0, "mass normalization contact")
    gauge_sum, phi_gauge_sum = sp.symbols("GaugeSum PhiGaugeSum")
    direct_beta = (phi_gauge_sum * z - phi * gauge_sum) / z**2
    connected_beta = phi_gauge_sum / z - (phi / z) * (gauge_sum / z)
    checks.check(sp.cancel(direct_beta - connected_beta) == 0, "gauge normalization contact")
    cubic = sp.symbols("Cubic")
    checks.check(sp.diff(cubic / beta, beta) == -cubic / beta**2, "explicit cubic source derivative")
    checks.check(sp.diff(mass * phi, mass) == phi, "explicit mass contact")
    return {
        "exact_assertions": checks.count,
        "original_scalar_removed_readout_orders_zero": [0, 1],
        "original_scalar_removed_P_and_determinant_orders_zero": [0, 1, 2, 3],
        "remaining_beta2_Pfaffian_coefficient_evaluated": False,
        "complete_B0_termwise_beta2_claim": False,
        "mass_and_gauge_normalization_contacts_checked": True,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    arguments = parser.parse_args()
    pins = {}
    for name, (git_blob, expected_sha) in INPUTS.items():
        data = (ROOT / "inputs" / name).read_bytes()
        actual_sha = hashlib.sha256(data).hexdigest()
        actual_blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if actual_sha != expected_sha or actual_blob != git_blob:
            raise AssertionError("frozen source pin mismatch: " + name)
        pins[name] = {"git_blob": actual_blob, "sha256": actual_sha}
    groups = {
        "haar_color_and_moments": haar_color_and_moments(),
        "original_clover_geometry": clover_geometry(),
        "full_spinor_local_Gram": full_spinor_gram(),
        "center_sign_cube_and_independent_histories": center_sign_cube_and_independent_histories(),
        "coefficient_and_full_response": coefficient_and_full_response(),
    }
    result = {
        "schema": "b08-exact-center-sign-local-haar-v1",
        "input_commit": "478dbb65198ba7f5591d2a1bdc145ffc59a0edd2",
        "arithmetic": "exact integers, rationals, and symbolic matrices",
        "source_pins": pins,
        "exact_scientific_groups": len(groups),
        "exact_assertions": sum(group["exact_assertions"] for group in groups.values()),
        "groups": groups,
        "scope": {
            "original_complete_current_source_preserved": True,
            "full_original_thermal_histories_integrated": False,
            "full_N36_integral_evaluated": False,
            "certified_physical_signed_center": False,
            "physical_response_determinant_excluded": False,
            "trajectory_mass_family_constructed": False,
            "new_completion_credit_claimed": "0",
        },
    }
    encoded = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if arguments.write:
        RECEIPT.write_text(encoded)
    elif RECEIPT.read_text() != encoded:
        raise AssertionError("frozen receipt mismatch")
    print(encoded, end="")


if __name__ == "__main__":
    main()
