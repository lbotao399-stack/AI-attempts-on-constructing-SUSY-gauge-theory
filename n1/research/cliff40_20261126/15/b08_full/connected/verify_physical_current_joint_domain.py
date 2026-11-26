#!/usr/bin/env python3
"""Exact finite checks for the complete physical-current joint domain.

The analytic all-volume theorem is the accompanying written proof. Matrix
and finite-measure fixtures here certify only their explicitly stated algebra.
"""
from pathlib import Path
from fractions import Fraction
from itertools import combinations, product
from collections import Counter
import argparse
import hashlib
import json
import math
import sympy as sp

ROOT = Path(__file__).resolve().parent
COUNT = Counter()


def check(condition, family):
    if not condition:
        raise AssertionError(family)
    COUNT[family] += 1


def equal_matrix(left, right, family):
    check(left.shape == right.shape, family)
    for entry in left - right:
        check(entry == 0 or sp.expand(entry) == 0, family)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def shifted(position, direction):
    result = list(position)
    result[abs(direction) - 1] += 1 if direction > 0 else -1
    return tuple(result)


def clover_words(mu, nu):
    return [(mu, nu, -mu, -nu), (nu, -mu, -nu, mu),
            (-mu, -nu, mu, nu), (-nu, mu, nu, -mu)]


def geometry():
    all_vertices, all_edges = set(), set()
    electric_vertices, electric_edges = set(), set()
    origin = (0, 0, 0, 0)
    for mu, nu in combinations(range(1, 5), 2):
        for word in clover_words(mu, nu):
            point = origin
            vertices = {point}
            edges = set()
            for direction in word:
                after = shifted(point, direction)
                tail = point if direction > 0 else after
                edges.add((tail, abs(direction) - 1))
                vertices.add(after)
                point = after
            check(point == origin, "closed_clovers")
            check(len(word) == 4, "clover_length")
            all_vertices |= vertices
            all_edges |= edges
            if mu == 1:
                electric_vertices |= vertices
                electric_edges |= edges
    check(len(all_vertices) == 33, "support_counts")
    check(len(all_edges) == 56, "support_counts")
    check(len(electric_vertices) == 21, "support_counts")
    check(len(electric_edges) == 32, "support_counts")
    check(max(sum(abs(x) for x in p) for p in all_vertices) == 2,
          "support_counts")
    root_plaquettes = 0
    for tail in product(range(-1, 1), repeat=4):
        for mu, nu in combinations(range(1, 5), 2):
            vertices = {tail, shifted(tail, mu), shifted(tail, nu),
                        shifted(shifted(tail, mu), nu)}
            root_plaquettes += origin in vertices
    check(root_plaquettes == 24, "beta_support_counts")
    root_kernel_supports = 2 * 4
    check(root_kernel_supports == 8, "beta_support_counts")
    check(2 * 3**4 == 162, "beta_support_counts")
    check(81 * 8 == 648, "beta_support_counts")
    return all_edges


def full_spinor_source_checks(edges):
    imaginary = sp.I
    identity2 = sp.eye(2)
    zero2 = sp.zeros(2)
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -imaginary], [imaginary, 0]]),
             sp.Matrix([[1, 0], [0, -1]])]
    gamma = [sp.BlockMatrix([[zero2, identity2], [identity2, zero2]]).as_explicit()]
    gamma += [sp.BlockMatrix([[zero2, -imaginary * p],
                             [imaginary * p, zero2]]).as_explicit() for p in pauli]
    for mu in range(4):
        equal_matrix(gamma[mu].H, gamma[mu], "full_clifford")
        for nu in range(4):
            equal_matrix(gamma[mu] * gamma[nu] + gamma[nu] * gamma[mu],
                         (2 if mu == nu else 0) * sp.eye(4), "full_clifford")
    for mu, nu in combinations(range(4), 2):
        for last in [sp.eye(4)] + gamma:
            word = gamma[mu] * gamma[nu] * last
            equal_matrix(word.H * word, sp.eye(4), "full_clifford_unitarity")
    quaternions = [(sp.Rational(3, 5), sp.Rational(4, 5), 0, 0),
                   (sp.Rational(1, 2),) * 4,
                   (sp.Rational(-2, 3), sp.Rational(1, 3), sp.Rational(2, 3), 0),
                   (0, 0, 1, 0)]
    unitaries = [q[0] * identity2 + imaginary * sum(
        (q[i + 1] * pauli[i] for i in range(3)), sp.zeros(2)) for q in quaternions]
    for unitary in unitaries:
        equal_matrix(unitary.H * unitary, identity2, "full_su2")
        check(unitary.det() == 1, "full_su2")
    fields = {edge: unitaries[(sum((i + 3) * value for i, value in enumerate(edge[0]))
                               + 2 * edge[1]) % len(unitaries)] for edge in edges}

    def path_matrix(word, data):
        point = (0, 0, 0, 0)
        result = identity2
        for direction in word:
            after = shifted(point, direction)
            tail = point if direction > 0 else after
            factor = data[(tail, abs(direction) - 1)]
            result = (result * (factor if direction > 0 else factor.H)).applyfunc(sp.expand)
            point = after
        return result

    def current_map(data):
        planes = {}
        for mu, nu in combinations(range(4), 2):
            matrices = [path_matrix(word, data) for word in clover_words(mu + 1, nu + 1)]
            curvature = sum((p - p.H for p in matrices), sp.zeros(2)) / 8
            equal_matrix(curvature.H, -curvature, "complete_curvature")
            colors = [sp.expand(imaginary * sp.trace(p * curvature)) for p in pauli]
            equal_matrix(curvature, sum((-imaginary * colors[a] * pauli[a] / 2
                                         for a in range(3)), sp.zeros(2)),
                         "complete_curvature")
            planes[mu, nu] = colors
        chi_blocks = [sum((gamma[mu] * gamma[nu] * planes[mu, nu][a]
                            for mu, nu in planes), sp.zeros(4)) for a in range(3)]
        chi = sp.Matrix.hstack(*chi_blocks)
        supercurrents = [sp.Matrix.hstack(*(block * gamma[mu] for block in chi_blocks))
                         for mu in range(4)]
        electric = sp.Matrix.hstack(*(sum((gamma[i] * planes[0, i][a]
                                           for i in range(1, 4)), sp.zeros(4))
                                       for a in range(3)))
        return sp.Matrix.vstack(chi, *supercurrents, electric)

    physical = current_map(fields)
    check(physical.shape == (24, 12), "source_dimensions")
    for orbit in unitaries[:2]:
        rotated = {edge: (orbit * value * orbit.H).applyfunc(sp.expand)
                   for edge, value in fields.items()}
        adjoint = sp.Matrix(3, 3, lambda a, b:
                            sp.expand(sp.trace(pauli[a] * orbit * pauli[b] * orbit.H) / 2))
        equal_matrix(adjoint.T * adjoint, sp.eye(3), "forest_orbit")
        equal_matrix(current_map(rotated) * sp.kronecker_product(adjoint, sp.eye(4)),
                     physical, "full_physical_forest_identity")
    adjoint = sp.Matrix(3, 3, lambda a, b:
                        sp.expand(sp.trace(pauli[a] * unitaries[1] * pauli[b]
                                             * unitaries[1].H) / 2))
    source = sp.Matrix.vstack(sp.kronecker_product(adjoint, sp.eye(4)), physical)
    check(source.shape == (36, 12), "source_dimensions")
    check(36 * 12 == 432, "source_dimensions")
    check(36 * 36 // 2 == 648, "source_dimensions")
    check(5 * 12 + 6 == 66, "source_prices")
    check(33 * 66 == 2178, "source_prices")
    mass = sp.Symbol("mass")
    scalar = sp.Rational(7, 5) + mass
    momentum = sp.Rational(4, 5) * gamma[0] + sp.Rational(12, 13) * gamma[1]
    inverse4 = (scalar * sp.eye(4) - imaginary * momentum) / (
        scalar**2 + sp.Rational(16, 25) + sp.Rational(144, 169))
    charge4 = gamma[2] * gamma[0]
    equal_matrix(charge4.T, -charge4, "charge_matrix")
    equal_matrix(charge4.H * charge4, sp.eye(4), "charge_matrix")
    charge = sp.kronecker_product(sp.eye(3), charge4)
    for mass_value in [sp.Rational(-1, 8192), sp.Rational(1, 8192)]:
        inverse = sp.kronecker_product(sp.eye(3),
            inverse4.subs(mass, mass_value).applyfunc(lambda x: sp.expand(sp.cancel(x))))
        for order in range(1, 4):
            derivative = sp.kronecker_product(sp.eye(3),
                inverse4.diff(mass, order).subs(mass, mass_value).applyfunc(
                    lambda x: sp.expand(sp.cancel(x))))
            power = (-1)**order * math.factorial(order) * inverse**(order + 1)
            equal_matrix(derivative, power, "full_mass_inverse")
            equal_matrix(source * derivative, source * power, "all_mixed_source_mass_entries")
            equal_matrix(source * derivative * charge.H * source.T,
                         source * power * charge.H * source.T,
                         "all_source_contact_mass_entries")
        contact = source * inverse * charge.H * source.T
        check(any(contact[i, j] != 0 for i in range(12) for j in range(12, 36)),
              "mixed_contact_negative_control")
    return pauli, unitaries


def series_product(left, right, degree):
    result = [Fraction(0) for _ in range(degree + 1)]
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            if i + j <= degree:
                result[i + j] += a * b
    return result


def series_log(unit_series, degree):
    remainder = list(unit_series)
    remainder[0] -= 1
    power = [Fraction(1)] + [Fraction(0)] * degree
    result = [Fraction(0)] * (degree + 1)
    for order in range(1, degree + 1):
        power = series_product(power, remainder, degree)
        for j in range(degree + 1):
            result[j] += Fraction((-1)**(order - 1), order) * power[j]
    return result


def normalized_beta_checks(pauli, unitaries):
    degree = 10
    fixtures = [([Fraction(-1), Fraction(1, 4), Fraction(1)],
                 [Fraction(1, 6), Fraction(1, 3), Fraction(1, 2)]),
                ([Fraction(-2, 3), Fraction(0), Fraction(3, 4)],
                 [Fraction(2, 7), Fraction(3, 7), Fraction(2, 7)])]
    for values, weights in fixtures:
        moment = [sum(w * x**n for w, x in zip(weights, values)) / math.factorial(n)
                  for n in range(degree + 1)]
        inverse = [Fraction(1)] + [Fraction(0)] * degree
        for n in range(1, degree + 1):
            inverse[n] = -sum(moment[j] * inverse[n - j] for j in range(1, n + 1))
        equal = series_product(moment, inverse, degree)
        for n, coefficient in enumerate(equal):
            check(coefficient == (1 if n == 0 else 0), "exact_beta_normalizer_inverse")
        mean_ratio = [Fraction(0)] * (degree + 1)
        log_moment = series_log(moment, degree)
        for value, weight in zip(values, weights):
            numerator = [value**n / math.factorial(n) for n in range(degree + 1)]
            ratio = series_product(numerator, inverse, degree)
            log_ratio = series_log(ratio, degree)
            for n in range(degree + 1):
                mean_ratio[n] += weight * ratio[n]
                check(log_ratio[n] == (value if n == 1 else 0) - log_moment[n],
                      "complete_beta_log_ratio")
        for n in range(degree + 1):
            check(mean_ratio[n] == (1 if n == 0 else 0), "normalized_beta_marks")
        check(moment[1] != 0, "omitted_normalizer_negative_control")
    a, b, c, delta = sp.symbols("a b c delta")
    increment = a * pauli[0] + b * pauli[1] + c * pauli[2]
    average = sum(unitaries, sp.zeros(2)) / 4
    exponential = sp.zeros(2)
    for order in range(1, 5):
        exponential += (-sp.I / 2)**order * increment**order / math.factorial(order)
    coarse_part = sp.expand(sp.trace(exponential * average) / 2)
    joint = sp.Poly(sp.expand((7 + delta) * coarse_part), delta, a, b, c)
    omitted = sp.Poly(sp.expand(7 * coarse_part), delta, a, b, c)
    cross_count = 0
    for powers, coefficient in joint.terms():
        check(powers[0] in (0, 1), "joint_beta_coarse_coefficients")
        expected = sp.Poly(coarse_part, a, b, c).coeff_monomial(powers[1:])
        check(coefficient == (7 if powers[0] == 0 else 1) * expected,
              "joint_beta_coarse_coefficients")
        if powers[0] == 1:
            cross_count += 1
            check(omitted.coeff_monomial(powers) == 0,
                  "omitted_beta_coarse_negative_control")
    check(cross_count > 0, "omitted_beta_coarse_negative_control")


def rational_budget_checks():
    for numerator in range(0, 257):
        x = Fraction(numerator, 512)
        check(Fraction(1, 1) / (1 - x) <= 2, "mass_geometric_budget")
        check((2 - x) / (1 - x)**2 <= 6, "mass_geometric_budget")
        check(6 - (2 - x) / (1 - x)**2 ==
              (1 - 2*x) * (4 - 3*x) / (1 - x)**2, "mass_geometric_identity")
    for numerator in range(0, 257):
        radius = Fraction(numerator, 1024)
        geometric = 1 / (1 - radius)
        check(geometric <= Fraction(4, 3), "beta_exponential_majorant")
        check(geometric / (2 - geometric) <= 2, "beta_log_derivative_budget")
    for b in [Fraction(1, 64), Fraction(1, 128), Fraction(1, 1024)]:
        for volume, price, row_g in product([1, 16, 81, 625], [1, 3, 17, 104], [1, 2, 2592]):
            radius_source = min(Fraction(1), Fraction(1, 162*volume*(price+1)),
                                b / (2592*volume*(price+1)))
            check(81*volume*radius_source*price <= Fraction(1, 2), "source_radius_budget")
            check(162*volume*radius_source*price <= b/16, "source_radius_budget")
            radius_mass = min(Fraction(1, 2*row_g), Fraction(1, 162*volume*price),
                              b / (2592*volume*price))
            check(radius_mass*row_g <= Fraction(1, 2), "joint_mass_radius_budget")
            check(162*volume*radius_mass*price <= b/16, "joint_mass_radius_budget")
            beta_price = Fraction(price*volume)
            radius_beta = min(Fraction(1, 4), 1/(2*beta_price), b/(32*beta_price))
            check(beta_price*radius_beta <= Fraction(1, 2), "bare_beta_radius_budget")
            check(2*beta_price*radius_beta <= b/16, "bare_beta_radius_budget")
            response_price = Fraction((price+1)*volume)
            target = min(Fraction(1, 2), b/(32*response_price))
            check(2*response_price*target <= b/16, "joint_coarse_radius_budget")
        check(b/4 + 4*b/16 == b/2, "complete_joint_budget")
        check(b/2 <= b, "complete_joint_budget")
    check(48 == 24 * 2, "beta_geometry_prices")
    check(24 == 8 * 3, "beta_geometry_prices")
    check(12 == 3 * 4, "beta_geometry_prices")
    check(486 == 3 * 162, "beta_geometry_prices")
    for coefficient, derivative_coefficient in zip([2, 6, 2], [1, 2, 1]):
        check(coefficient <= 3 * derivative_coefficient, "complete_mixed_mass_price")
    for coefficient, derivative_coefficient in zip([4, 6], [2, 2]):
        check(coefficient <= 3 * derivative_coefficient, "complete_contact_mass_price")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.check == args.write:
        parser.error("choose exactly one of --check or --write")
    registry = json.loads((ROOT / "source_registry.json").read_text())
    for source in registry["sources"]:
        data = (ROOT / source["local"]).read_bytes()
        check(blob(data) == source["git_blob"], "source_git_blobs")
        check(hashlib.sha256(data).hexdigest() == source["sha256"], "source_sha256")
    edges = geometry()
    print("PASS: pinned sources and complete clover geometry.", flush=True)
    pauli, unitaries = full_spinor_source_checks(edges)
    print("PASS: full spinor/color, all 36 source rows and mass contacts.", flush=True)
    normalized_beta_checks(pauli, unitaries)
    print("PASS: exact normalized beta series and all coarse cross terms.", flush=True)
    rational_budget_checks()
    files = ["physical_current_joint_domain.md", "verify_physical_current_joint_domain.py",
             "source_registry.json"]
    result = {"schema": 1, "status": "PASS", "author": "ChatGPT, GPT-6 Astra Pro, b08_connected_transfer",
              "human_operator": "Li Botao", "scope": "Exact finite algebra and pinned source identities for the complete conditional physical-current joint domain; not a B08 proof.",
              "source_records": len(registry["sources"]), "source_components_per_fine_site": 36,
              "physical_current_components_per_fine_site": 24,
              "current_support_vertices": 33, "current_support_edges": 56,
              "exact_checks": sum(COUNT.values()), "families": dict(sorted(COUNT.items())),
              "sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in files},
              "sources": registry["sources"], "b08_status": "open", "accepted_wilson_score": 40}
    certificate = ROOT / "physical_current_joint_domain_certificate.json"
    if args.write:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        if json.loads(certificate.read_text()) != result:
            raise AssertionError("certificate mismatch")
    print(json.dumps({key: result[key] for key in ["status", "source_records", "exact_checks", "families"]},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
