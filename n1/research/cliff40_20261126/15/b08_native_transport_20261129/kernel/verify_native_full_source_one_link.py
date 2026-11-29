#!/usr/bin/env python3
"""Exact checks for native_full_source_one_link_reduction.md.

All arithmetic is rational or Gaussian rational.  The full Wilson hopping
check keeps all 24 endpoint Grassmann generators.  The separate six-mode
Fock fixture keeps all 64 occupations and is an algebraic integration
fixture, not a smaller replacement Wilson model.  No interacting lattice
integral, signed estimate or scoring change is performed.
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import factorial
from pathlib import Path
import hashlib
import json

import sympy as sp

BASE = Path(__file__).resolve().parent
ZERO = (0, 0, 0, 0)


def add(p, q):
    out = dict(p)
    for powers, value in q.items():
        out[powers] = out.get(powers, Fraction(0)) + value
        if not out[powers]:
            del out[powers]
    return out


def scale(p, value):
    return {powers: coefficient * value for powers, coefficient in p.items()
            if coefficient * value}


def mul(p, q):
    out = {}
    for left, a in p.items():
        for right, b in q.items():
            powers = tuple(x + y for x, y in zip(left, right))
            out[powers] = out.get(powers, Fraction(0)) + a * b
    return {powers: value for powers, value in out.items() if value}


def power(p, n):
    out = {ZERO: Fraction(1)}
    for _ in range(n):
        out = mul(out, p)
    return out


def key(p):
    return tuple(sorted(p.items()))


def constant(x):
    return {ZERO: Fraction(x)} if x else {}


def coordinates():
    return [{tuple(int(i == j) for j in range(4)): Fraction(1)}
            for i in range(4)]


def compositions(total, slots=4):
    if slots == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for rest in compositions(total - first, slots - 1):
                yield (first,) + rest


def pauli():
    return [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]


def quaternion(values):
    return values[0] * sp.eye(2) + sp.I * sum(
        (values[k + 1] * pauli()[k] for k in range(3)), sp.zeros(2)
    )


def adjoint(matrix):
    generators = [-sp.I * s / 2 for s in pauli()]
    return sp.Matrix(3, 3, lambda j, k: sp.expand(
        -2 * sp.trace(generators[j] * matrix * generators[k] * matrix.H)
    ))


def fixture_links():
    return [quaternion(values) for values in [
        (sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
        (sp.Rational(5, 13), 0, sp.Rational(12, 13), 0),
        (sp.Rational(7, 25), 0, 0, sp.Rational(24, 25)),
        (sp.Rational(1, 2), sp.Rational(1, 2),
         sp.Rational(1, 2), sp.Rational(1, 2)),
    ]]


def matrix_zero(matrix):
    return all(sp.expand(value) == 0 for value in matrix)


def check_full_wilson_rank():
    epsilon = sp.Matrix([[0, 1], [-1, 0]])
    zero = sp.zeros(2)
    gamma0 = sp.diag(1, 1, -1, -1)
    gammas = [
        sp.BlockMatrix([[zero, sp.I * s], [-sp.I * s, zero]]).as_explicit()
        for s in pauli()
    ]
    charge = sp.BlockMatrix([[zero, epsilon], [epsilon, zero]]).as_explicit()
    all_gammas = [gamma0] + gammas
    assert charge.det() != 0 and charge.T == -charge
    for i, gamma in enumerate(all_gammas):
        assert gamma * gamma == sp.eye(4)
        assert sp.trace(gamma) == 0
        assert gamma.T * charge == -charge * gamma
        for j, second in enumerate(all_gammas):
            assert gamma * second + second * gamma == (
                2 * sp.eye(4) if i == j else sp.zeros(4)
            )
    cases = 0
    for gamma in gammas:
        forward_spin = charge * (sp.eye(4) - gamma)
        backward_spin = charge * (sp.eye(4) + gamma)
        assert forward_spin.rank() == 2
        assert backward_spin.T == -forward_spin
        for link in fixture_links():
            rotation = adjoint(link)
            assert rotation.T * rotation == sp.eye(3)
            assert rotation.det() == 1
            forward = sp.kronecker_product(forward_spin, rotation)
            backward = sp.kronecker_product(backward_spin, rotation.T)
            # Complete original two-directed-link action in the exterior
            # basis ordered as 12 variables at x followed by all 12 at y.
            directed = {}
            for left in range(12):
                for right in range(12):
                    coefficient = (-forward[left, right] +
                                   backward[right, left]) / 4
                    if coefficient:
                        directed[(left, 12 + right)] = sp.simplify(coefficient)
            combined = {(left, 12 + right): -forward[left, right] / 2
                        for left in range(12) for right in range(12)
                        if forward[left, right]}
            assert directed == combined
            assert forward.rank() == 6
            antisymmetric = sp.BlockMatrix([
                [sp.zeros(12), forward],
                [-forward.T, sp.zeros(12)]
            ]).as_explicit()
            assert antisymmetric.shape == (24, 24)
            assert antisymmetric.T == -antisymmetric
            assert antisymmetric.rank() == 12
            # An explicit nonzero sixth minor and rank certificate; rank6
            # proves every seventh minor zero, hence quadratic power7=0.
            columns = list(forward.rref()[1])
            rows = list(forward[:, columns].T.rref()[1])
            assert len(rows) == len(columns) == 6
            assert forward.extract(rows, columns).det() != 0
            cases += 1
    return {"name": "complete_original_Wilson_hop",
            "endpoint_Grassmann_generators": 24,
            "spatial_directions": 3, "exact_rotation_cases": cases,
            "off_diagonal_rank": 6, "full_antisymmetric_rank": 12,
            "seventh_exterior_power_zero_by_rank": True,
            "passed": True}


def shift(site, direction, amount, period):
    result = list(site)
    result[direction] = (result[direction] + amount) % period
    return tuple(result)


def plaquette(site, i, j, period):
    return [
        ((site, i), 1),
        ((shift(site, i, 1, period), j), 1),
        ((shift(site, j, 1, period), i), -1),
        ((site, j), -1),
    ]


def path_product(path, assignment):
    result = sp.eye(2)
    for bond, orientation in path:
        link = assignment[bond]
        result = result * (link if orientation == 1 else link.H)
    return sp.simplify(result)


def check_staples_and_orientations():
    links = fixture_links()
    counts = 0
    orientation_checks = 0
    for period in (36, 39):
        for site in ((0, 0, 0), (period - 1,) * 3):
            for i in range(3):
                for base in (site, shift(site, i, -1, period)):
                    target = (base, i)
                    assert base != shift(base, i, 1, period)
                    paths = []
                    spatial = []
                    for j in range(3):
                        if j == i:
                            continue
                        plus = [
                            ((base, j), 1),
                            ((shift(base, j, 1, period), i), 1),
                            ((shift(base, i, 1, period), j), -1),
                        ]
                        below = shift(base, j, -1, period)
                        minus = [
                            ((below, j), -1),
                            ((below, i), 1),
                            ((shift(below, i, 1, period), j), 1),
                        ]
                        paths.extend([plus, minus])
                        spatial.extend([plaquette(base, i, j, period),
                                        plaquette(below, i, j, period)])
                    assert len(paths) == len(spatial) == 4
                    all_bonds = sorted({bond for path in paths + spatial
                                        for bond, _ in path})
                    assignment = {bond: links[index % len(links)]
                                  for index, bond in enumerate(all_bonds)}
                    total_trace = 0
                    staple_sum = sp.zeros(2)
                    for path, loop in zip(paths, spatial):
                        assert all(bond != target for bond, _ in path)
                        assert sum(bond == target for bond, _ in loop) == 1
                        staple = path_product(path, assignment)
                        loop_matrix = path_product(loop, assignment)
                        assert sp.simplify(
                            sp.trace(loop_matrix) -
                            sp.trace(assignment[target] * staple.H)
                        ) == 0
                        total_trace += sp.trace(loop_matrix)
                        staple_sum += staple
                        counts += 1
                    initial, final = links[0], links[1]
                    intermediate = assignment[target]
                    source = initial + final + staple_sum
                    # Actual two temporal plus all four spatial exponents.
                    raw = (-6 +
                           sp.trace(initial.H * intermediate) / 2 +
                           sp.trace(intermediate.H * final) / 2 +
                           total_trace / 2)
                    regrouped = -6 + sp.trace(source.H * intermediate) / 2
                    assert sp.simplify(raw - regrouped) == 0
    initial, intermediate, final = links[:3]
    generators = [-sp.I * s / 2 for s in pauli()]
    for generator in generators:
        for incoming in (False, True):
            if incoming:
                long = initial.H * final
                adjacent = initial.H * intermediate + intermediate.H * final
            else:
                long = final * initial.H
                adjacent = intermediate * initial.H + final * intermediate.H
            assert sp.trace(generator * long).is_real is not False
            # Native = -leading + r * electric, with each mark's -1/2.
            r = sp.Rational(2, 3)
            native = sp.trace(generator * (long - r * adjacent)) / 2
            leading = -sp.trace(generator * long) / 2
            electric = -sp.trace(generator * adjacent) / 2
            assert sp.simplify(native + leading - r * electric) == 0
            orientation_checks += 1
    return {"name": "original_four_staples_and_ordered_native_coefficients",
            "original_periods": [36, 39],
            "individual_plaquette_staple_equalities": counts,
            "native_orientation_color_identities": orientation_checks,
            "six_Wilson_factors_per_integrated_link": True,
            "passed": True}


@lru_cache(None)
def haar_moment(powers):
    if any(n % 2 for n in powers):
        return Fraction(0)
    half = tuple(n // 2 for n in powers)
    total = sum(half)
    value = Fraction(1, factorial(total + 1))
    for n in half:
        value *= Fraction(factorial(2 * n), 4 ** n * factorial(n))
    return value


def generator_zero_derivative(powers):
    if sum(powers) % 2:
        return Fraction(0)
    n = sum(powers) // 2
    # Differentiate the homogeneous polynomial (sum h_j^2)^n.
    value = Fraction(0)
    for counts in compositions(n):
        if tuple(2 * x for x in counts) == powers:
            multinomial = Fraction(factorial(n))
            for count in counts:
                multinomial /= factorial(count)
            value += multinomial / (4 ** n * factorial(n) * factorial(n + 1))
    for count in powers:
        value *= factorial(count)
    return value


def polynomial_from_sympy(expression, variables):
    polynomial = sp.Poly(sp.expand(expression), *variables)
    return {powers: Fraction(int(value.p), int(value.q))
            for powers, value in polynomial.terms() if value}


def check_haar_generator():
    moments = 0
    for total in range(14):
        for powers in compositions(total):
            assert haar_moment(powers) == generator_zero_derivative(powers)
            moments += 1
    assert moments == 2380
    q = coordinates()
    sphere = add(sum_polynomials([power(item, 2) for item in q]), constant(-1))
    for total in range(12):
        for powers in compositions(total):
            polynomial = mul(sphere, {powers: Fraction(1)})
            assert sum(value * haar_moment(term)
                       for term, value in polynomial.items()) == 0
    # The generator is regular at zero; the zeroth moment is exactly one.
    assert haar_moment(ZERO) == generator_zero_derivative(ZERO) == 1
    return {"name": "entire_normalized_SU2_Haar_generator",
            "all_monomials_through_degree": 13,
            "exact_monomial_moments_checked": moments,
            "sphere_extension_independence_checked_through_degree": 13,
            "zero_staple_value": "1", "passed": True}


def sum_polynomials(polynomials):
    out = {}
    for polynomial in polynomials:
        out = add(out, polynomial)
    return out


def matrix_multiply(left, right):
    right_rows = {}
    for (row, column), polynomial in right.items():
        right_rows.setdefault(row, []).append((column, polynomial))
    out = {}
    for (row, middle), first in left.items():
        for column, second in right_rows.get(middle, []):
            cell = (row, column)
            out[cell] = add(out.get(cell, {}), mul(first, second))
            if not out[cell]:
                del out[cell]
    return out


def matrix_add(left, right):
    out = {position: dict(polynomial) for position, polynomial in left.items()}
    for position, polynomial in right.items():
        out[position] = add(out.get(position, {}), polynomial)
        if not out[position]:
            del out[position]
    return out


def transpose(matrix):
    return {(column, row): polynomial for (row, column), polynomial in matrix.items()}


def annihilator(row, modes=6):
    return {(occupation ^ (1 << row), occupation):
            constant((-1) ** ((occupation & ((1 << row) - 1)).bit_count()))
            for occupation in range(1 << modes) if occupation & (1 << row)}


def evaluate_polynomial(polynomial, point):
    return sum(value * product_values(x ** n for x, n in zip(point, powers))
               for powers, value in polynomial.items())


def product_values(values):
    result = 1
    for value in values:
        result *= value
    return result


@lru_cache(None)
def direct_taylor(powers, order, direction):
    # Haar integral of q^powers * (direction dot q)^order / order!.
    value = Fraction(0)
    for extra in compositions(order):
        coefficient = product_values(
            Fraction(direction[k] ** extra[k], factorial(extra[k]))
            for k in range(4)
        )
        value += coefficient * haar_moment(tuple(
            powers[k] + extra[k] for k in range(4)
        ))
    return value


@lru_cache(None)
def generator_taylor(powers, order, direction):
    # First differentiate the relevant homogeneous term of the Bessel
    # generator, then substitute h=t*direction. This is independent of
    # the direct exponential expansion in direct_taylor.
    degree = sum(powers) + order
    if degree % 2:
        return Fraction(0)
    n = degree // 2
    value = Fraction(0)
    for counts in compositions(n):
        exponents = tuple(2 * count for count in counts)
        if any(exponents[k] < powers[k] for k in range(4)):
            continue
        coefficient = Fraction(1, 4 ** n * factorial(n + 1))
        for k in range(4):
            leftover = exponents[k] - powers[k]
            coefficient *= Fraction(
                factorial(exponents[k]) * direction[k] ** leftover,
                factorial(counts[k]) * factorial(leftover)
            )
        value += coefficient
    return value


def check_complete_fock_source_integration():
    variables = sp.symbols("q0 q1 q2 q3", real=True)
    rotation = adjoint(quaternion(variables))
    pairing_polynomials = [
        polynomial_from_sympy(rotation[0, 0], variables),
        polynomial_from_sympy(rotation[0, 1], variables),
        polynomial_from_sympy(rotation[1, 2], variables),
    ]
    identity = {(n, n): constant(1) for n in range(64)}
    rows = [annihilator(row) for row in range(6)]
    for i in range(6):
        for j in range(6):
            assert not matrix_add(matrix_multiply(rows[i], rows[j]),
                                  matrix_multiply(rows[j], rows[i]))
            anticommutator = matrix_add(
                matrix_multiply(rows[i], transpose(rows[j])),
                matrix_multiply(transpose(rows[j]), rows[i]))
            assert anticommutator == (identity if i == j else {})
    pairing = identity
    for index, coefficient in enumerate(pairing_polynomials):
        quadratic = matrix_multiply(rows[2 * index], rows[2 * index + 1])
        factor = matrix_add(identity, {
            position: scale(mul(coefficient, polynomial), -1)
            for position, polynomial in quadratic.items()
        })
        pairing = matrix_multiply(pairing, factor)
    number_density = {(n, n): constant(2 ** (6 - n.bit_count()))
                      for n in range(64)}
    density = matrix_multiply(matrix_multiply(pairing, number_density),
                              transpose(pairing))
    assert density == transpose(density)
    assert any(row != column for row, column in density)
    assert max(sum(term) for polynomial in density.values()
               for term in polynomial) == 12
    sources = []
    for row in rows:
        sources.extend([matrix_multiply(row, density),
                        matrix_multiply(density, transpose(row))])
        assert matrix_multiply(row, density) != matrix_multiply(density, row)
    initial, final = fixture_links()[:2]
    generators = [-sp.I * s / 2 for s in pauli()]
    intermediate = quaternion(variables)
    # A rational placeholder tests the exact affine subtraction identity;
    # it is not asserted to be I2(beta)/I1(beta) at a physical beta.
    subtraction = sp.Rational(2, 3)
    native_polynomials = []
    for generator in generators:
        for incoming in (False, True):
            if incoming:
                coefficient = sp.trace(generator * (
                    initial.H * final - subtraction * (
                        initial.H * intermediate + intermediate.H * final))) / 2
            else:
                coefficient = sp.trace(generator * (
                    final * initial.H - subtraction * (
                        intermediate * initial.H + final * intermediate.H))) / 2
            native_polynomials.append(polynomial_from_sympy(coefficient, variables))
    source_polynomials = {key(polynomial) for source in sources
                          for polynomial in source.values()}
    native_source_polynomials = {
        key(mul(native, dict(source)))
        for native in native_polynomials for source in source_polynomials
    }
    direction = (1, -2, 3, 2)
    checked = 0
    nonzero_second_response = False
    for polynomial_key in native_source_polynomials:
        polynomial = dict(polynomial_key)
        assert max((sum(term) for term in polynomial), default=0) <= 13
        for order in range(3):
            direct = sum(value * direct_taylor(term, order, direction)
                         for term, value in polynomial.items())
            differentiated = sum(value * generator_taylor(term, order, direction)
                                 for term, value in polynomial.items())
            assert direct == differentiated
            if order == 2 and direct:
                nonzero_second_response = True
            checked += 1
    assert nonzero_second_response
    # Concrete obstruction to freezing the complete source: the integrated
    # native-source matrix differs from the scalar native mean times a
    # selected constant source matrix.
    source = sources[0]
    native = native_polynomials[0]
    point = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    scalar_mean = sum(value * haar_moment(term) for term, value in native.items())
    unfrozen = {position: sum(value * haar_moment(term)
                             for term, value in mul(native, polynomial).items())
                for position, polynomial in source.items()}
    frozen = {position: scalar_mean * evaluate_polynomial(polynomial, point)
              for position, polynomial in source.items()}
    assert unfrozen != frozen
    return {"name": "complete_six_mode_Fock_source_and_native_integration_fixture",
            "canonical_modes": 6, "all_occupations": 64,
            "full_density_polynomial_degree": 12,
            "coherent_source_orders": 2, "source_rows": 6,
            "native_orientations": 2, "native_colors": 3,
            "distinct_native_source_polynomials": len(native_source_polynomials),
            "auxiliary_source_Taylor_coefficients_checked": [0, 1, 2],
            "exact_matrix_coefficient_comparisons": checked,
            "freezing_full_source_detected_as_unequal": True,
            "physical_lattice_measure_replaced": False,
            "passed": True}


def check_input_hashes():
    registry = json.loads((BASE / "source_registry.json").read_text())
    for item in registry["inputs"]:
        data = (BASE / item["local_filename"]).read_bytes()
        assert hashlib.sha256(data).hexdigest() == item["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() +
                            b"\0" + data).hexdigest() == item["git_blob_sha1"]
    return len(registry["inputs"])


def main():
    input_count = check_input_hashes()
    groups = []
    for check in [
        check_full_wilson_rank,
        check_staples_and_orientations,
        check_haar_generator,
        check_complete_fock_source_integration,
    ]:
        result = check()
        groups.append(result)
        print("PASS: " + result["name"], flush=True)
    report = {
        "input_commit": "3d430b5561cab427eca7bbcd63b22c6b84837241",
        "input_tree": "acd59d515a3094dd208c9153ff016c16d85e080f",
        "exact_arithmetic": "rational and Gaussian rational",
        "scientific_check_groups_passed": len(groups),
        "verified_input_blobs": input_count,
        "analytic_native_differential_order_bound": 13,
        "groups": groups,
        "full_interacting_N36_integral_executed": False,
        "original_cut_signed_relative_estimate_proved": False,
        "scored_leaf_completed": False,
        "new_credit_claimed": "0",
        "protected_ledger_modified": False,
        "manuscript_sha256": hashlib.sha256(
            (BASE / "native_full_source_one_link_reduction.md").read_bytes()
        ).hexdigest(),
        "verifier_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    (BASE / "native_full_source_one_link_checks.json").write_text(
        json.dumps(report, indent=2) + "\n"
    )
    print(json.dumps(report, indent=2), flush=True)


if __name__ == "__main__":
    main()
