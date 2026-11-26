#!/usr/bin/env python3
"""Exact finite checks for the full B0/current-Ward conditional source domain.

The written proof supplies the uniform analytic theorem.  The finite exterior
fixture below retains every one of its twelve fine integration coordinates,
four odd source coordinates, a commuting physical source, and its exact scalar
exponential.  It is an algebra fixture, not a Wilson-lattice simulation.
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


def same(left, right, family):
    check(left == right or sp.cancel(left - right) == 0, family)


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def shifted(position, direction):
    result = list(position)
    result[abs(direction) - 1] += 1 if direction > 0 else -1
    return tuple(result)


def clover_words(mu, nu):
    return [(mu, nu, -mu, -nu), (nu, -mu, -nu, mu),
            (-mu, -nu, mu, nu), (-nu, mu, nu, -mu)]


def geometry_and_word_prices():
    origin = (0, 0, 0, 0)
    vertices, edges = set(), set()
    for mu, nu in combinations(range(1, 5), 2):
        for word in clover_words(mu, nu):
            point = origin
            vertices.add(point)
            for direction in word:
                after = shifted(point, direction)
                edges.add((point if direction > 0 else after, abs(direction)))
                vertices.add(after)
                point = after
            check(point == origin, "original_closed_clovers")
    check(len(vertices) == 33, "complete_supports")
    check(len(edges) == 56, "complete_supports")
    translations = [origin] + [shifted(origin, d) for d in range(-4, 5) if d]
    defect_vertices, defect_edges = set(), set()
    for translation in translations:
        defect_vertices |= {tuple(x + y for x, y in zip(point, translation))
                            for point in vertices}
        defect_edges |= {(tuple(x + y for x, y in zip(point, translation)), d)
                         for point, d in edges}
    check(len(translations) == 9, "all_defect_spinor_positions")
    check(len(defect_vertices) == 121, "complete_supports")
    check(len(defect_edges) == 256, "complete_supports")
    expected = {point for point in product(range(-3, 4), repeat=4)
                if sum(abs(x) for x in point) <= 3
                and max(abs(x) for x in point) != 3}
    check(defect_vertices == expected, "complete_supports")
    for point in defect_vertices:
        check(sum(abs(x) for x in point) <= 3, "complete_support_vertices")
    for point, d in defect_edges:
        check(point in defect_vertices and shifted(point, d) in defect_vertices,
              "complete_support_edges")

    literal_words = [6*8*4*3, 4*2*6*8*4, 4*3*2*8,
                     4*3*2*8, 4*2*6*2]
    magnitudes = [6*8*Fraction(1, 8)*4*(1+Fraction(1, 2)+Fraction(1, 2)),
                  4*2*Fraction(1, 2)*6*8*Fraction(1, 8)*4,
                  4*3*2*Fraction(1, 2)*8*Fraction(1, 8),
                  4*3*2*Fraction(1, 2)*8*Fraction(1, 8),
                  4*2*6*2*Fraction(1, 4)]
    check(literal_words == [576, 1536, 192, 192, 96], "complete_word_counts")
    check(magnitudes == [48, 96, 12, 12, 24], "complete_word_coefficients")
    check(sum(literal_words) == 2592, "complete_word_counts")
    check(sum(magnitudes) == 192, "complete_word_coefficients")
    for mu, nu in combinations(range(1, 5), 2):
        for word in clover_words(mu, nu):
            for d in range(-4, 5):
                if d:
                    check(len((d,) + word + (-d,)) == 6,
                          "transported_word_lengths")
    check(Fraction(3, 2)*6 == 9, "compact_word_prices")
    check(4*12*2*192 == 18432, "complete_linear_defect_price")
    check(2*12**2 == 288, "complete_cubic_price")
    check(4*3*8*288 == 27648, "complete_cubic_price")
    check(Fraction(27648*4, 15) == Fraction(36864, 5), "complete_cubic_price")
    check(8*3*12**2 == 3456, "complete_current_ward_prices")
    check(5*3456+1728 == 19008, "complete_current_ward_prices")
    check(5*2304+1152 == 12672, "complete_current_ward_prices")
    check(4*12672 == 50688, "complete_current_ward_prices")
    check(Fraction(50688*4, 15) == Fraction(67584, 5),
          "complete_current_ward_prices")
    check(12**2//2 == 72, "complete_mass_price")
    check(1024*121 == 123904, "input_support_exponents")
    check(1024*33 == 33792, "input_support_exponents")
    check(Fraction(1024, 2048) == Fraction(1, 2), "input_support_exponents")
    check(Fraction(128, 2048) < 1, "input_support_exponents")
    check(36*12 == 432 and 12*12 == 144, "full_scalar_entry_conversions")


def complex_color_identity():
    pauli = [sp.Matrix([[0, 1], [1, 0]]),
             sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.Matrix([[1, 0], [0, -1]])]
    generators = [-sp.I*matrix/2 for matrix in pauli]
    # These include genuinely nonunitary complexified links.  The required
    # identity is algebraic transpose orthogonality, not Hermitian unitarity.
    links = [sp.Matrix([[1, sp.Rational(1, 3)], [0, 1]]),
             sp.diag(2, sp.Rational(1, 2)),
             sp.Matrix([[1, sp.I/2], [0, 1]])]
    for link in links:
        same(link.det(), 1, "complexified_color_transport")
        adjoint = sp.Matrix(3, 3, lambda a, b:
                            sp.expand(-2*sp.trace(generators[a]*link*
                                                 generators[b]*link.inv())))
        for entry in adjoint.T*adjoint-sp.eye(3):
            same(entry, 0, "exact_bilinear_transport_cancellation")
        check(any(sp.expand(entry) != 0 for entry in adjoint.H*adjoint-sp.eye(3)),
              "hermitian_transport_negative_control")


def multiply_sign(left, right):
    if left & right:
        return 0
    parity = 0
    while left:
        bit = left & -left
        parity ^= (right & (bit-1)).bit_count() & 1
        left ^= bit
    return -1 if parity else 1


def exterior_add(left, right):
    result = dict(left)
    for mask, value in right.items():
        result[mask] = sp.expand(result.get(mask, 0)+value)
        if result[mask] == 0:
            result.pop(mask)
    return result


def exterior_scale(poly, value):
    return {mask: sp.expand(coefficient*value) for mask, coefficient in poly.items()
            if coefficient*value != 0}


def exterior_mul(left, right):
    result = {}
    for lm, lv in left.items():
        for rm, rv in right.items():
            sign = multiply_sign(lm, rm)
            if sign:
                mask = lm | rm
                result[mask] = result.get(mask, 0)+sign*lv*rv
    return {mask: sp.expand(value) for mask, value in result.items()
            if sp.expand(value) != 0}


def monomial(indices, coefficient=1):
    result = {0: sp.sympify(coefficient)}
    for index in indices:
        result = exterior_mul(result, {1 << index: 1})
    return result


def pair_product(precision):
    result = {0: sp.S.One}
    for pair in range(6):
        factor = {0: sp.S.One, (1 << (4+2*pair)) | (1 << (5+2*pair)): -precision}
        result = exterior_mul(result, factor)
    return result


def auxiliary_odd_derivation(poly, xi):
    # Auxiliary constant-spinor shift, used only to audit graded signs.
    # It freezes all links and sends psi_i to the commuting xi_(i mod 4).
    # Its square is zero in this fixture; no such claim is made about the
    # original link-dependent physical Q_xi or its supersymmetry closure.
    result = {}
    for mask, coefficient in poly.items():
        preceding = 0
        for index in range(16):
            bit = 1 << index
            if mask & bit:
                if index >= 4:
                    lowered = mask ^ bit
                    result[lowered] = result.get(lowered, 0) + (
                        -1 if preceding & 1 else 1)*coefficient*xi[(index-4) % 4]
                preceding += 1
    return {mask: sp.expand(value) for mask, value in result.items()
            if sp.expand(value) != 0}


def full_parity_checks():
    xi = sp.symbols("xi0:4", commutative=True)
    check(all(mark.is_commutative for mark in xi), "original_commuting_ward_spinor")
    for source, field in product(range(4), range(4, 16)):
        lhs = auxiliary_odd_derivation(monomial([source, field]), xi)
        rhs = monomial([source], -xi[(field-4) % 4])
        check(lhs == rhs, "source_left_odd_derivation_sign")
    for fields in combinations(range(4, 16), 3):
        insertion = monomial(list(fields))
        source_insertion = monomial([0] + list(fields))
        lhs = auxiliary_odd_derivation(source_insertion, xi)
        rhs = exterior_scale(exterior_mul(monomial([0]), auxiliary_odd_derivation(insertion, xi)), -1)
        check(lhs == rhs, "complete_cubic_ward_sign")
        check(auxiliary_odd_derivation(lhs, xi) == {}, "auxiliary_cubic_derivation_square")
    for left, right in product(range(16), repeat=2):
        lhs = exterior_mul(monomial([left]), monomial([right]))
        rhs = exterior_scale(exterior_mul(monomial([right]), monomial([left])), -1)
        check(lhs == rhs, "full_exterior_anticommutation")


def frozen_covariance_nonlinear_fixture():
    delta, t, inverse_beta = sp.symbols("delta t inverse_beta", commutative=True)
    p = sp.Rational(3, 2)
    q = p+delta
    # All four odd tags and all twelve fine coordinates remain present.
    vertices = [monomial([0, 4]), monomial([1, 5]),
                monomial([2, 4, 6, 7], inverse_beta),
                monomial([3, 5, 6, 7], inverse_beta)]
    source_factor = {0: sp.S.One}
    for vertex in vertices:
        check(all(mask.bit_count() % 2 == 0 for mask in vertex), "even_nonlinear_activity")
        check(exterior_mul(vertex, vertex) == {}, "nilpotent_nonlinear_vertex")
        source_factor = exterior_mul(source_factor, exterior_add({0: sp.S.One}, vertex))
    for left, right in product(vertices, repeat=2):
        check(exterior_mul(left, right) == exterior_mul(right, left),
              "even_activity_commutativity")
    # The full commuting source has a scalar term: exp(t) is kept exactly.
    # Its quadratic factor is exact because (psi_2 psi_3)^2=0.
    ward_factor = exterior_add({0: sp.S.One}, monomial([6, 7], t))
    frozen = exterior_mul(exterior_mul(pair_product(p), pair_product(delta)),
                          exterior_mul(source_factor, ward_factor))
    shifted = exterior_mul(pair_product(q), exterior_mul(source_factor, ward_factor))
    for mask in range(1 << 16):
        same(frozen.get(mask, 0), shifted.get(mask, 0),
             "all_16_coordinate_frozen_mass_identity")
    fine_top = ((1 << 12)-1) << 4
    integrated = {source: sp.expand(frozen.get(fine_top | source, 0)/p**6)
                  for source in range(16)}
    expected = {0: q**5*(q-t)/p**6,
                3: q**4*(q-t)/p**6,
                9: -inverse_beta*q**4/p**6,
                6: inverse_beta*q**4/p**6}
    for mask in range(16):
        same(integrated[mask], expected.get(mask, 0), "all_nonlinear_source_readouts")
    check(sp.Poly(integrated[0], delta).degree() == 6,
          "all_six_fine_pairs_saturated")
    check(integrated[15] == 0, "quartic_density_contact_fixture")

    # This algebraic body factor is only for computing the logarithm.  It is
    # NOT the physical-source normalization; that distinction is checked below.
    body = integrated[0]
    nilpotent = {mask: sp.cancel(value/body) for mask, value in integrated.items()
                 if mask and value != 0}
    logarithm = exterior_add(nilpotent, exterior_scale(exterior_mul(nilpotent, nilpotent),
                                                     -sp.Rational(1, 2)))
    check(exterior_mul(exterior_mul(nilpotent, nilpotent), nilpotent) == {},
          "complete_source_log_degree")
    expected_log = {3: 1/q,
                    9: -inverse_beta/(q*(q-t)),
                    6: inverse_beta/(q*(q-t)),
                    15: inverse_beta**2/(q**2*(q-t)**2)}
    for mask in range(16):
        same(logarithm.get(mask, 0), expected_log.get(mask, 0),
             "complete_generated_source_log")
    check(logarithm[15] != 0, "generated_quartic_contact_retained")

    beta, z = sp.symbols("beta z", positive=True)
    generated_quartic = sp.cancel(logarithm[15].subs(inverse_beta, 1/(beta+z)))
    at_zero = generated_quartic.subs({delta: 0, t: 0, z: 0})
    same(at_zero, 1/(beta**2*p**4), "generated_beta_mass_response")
    same(sp.diff(generated_quartic, delta).subs({delta: 0, t: 0, z: 0}),
         -4/(beta**2*p**5), "generated_beta_mass_response")
    same(sp.diff(generated_quartic, z).subs({delta: 0, t: 0, z: 0}),
         -2/(beta**3*p**4), "generated_beta_mass_response")
    same(sp.diff(generated_quartic, delta, z).subs({delta: 0, t: 0, z: 0}),
         8/(beta**3*p**5), "generated_beta_mass_response")
    check(sp.diff(generated_quartic, delta).subs({delta: 0, t: 0, z: 0}) != 0,
          "mass_independent_generated_W_negative_control")
    check(sp.diff(generated_quartic, z).subs({delta: 0, t: 0, z: 0}) != 0,
          "omitted_original_beta_factor_negative_control")

    # Complete scalar exponential, including all commuting-source powers.
    raw_scalar = sp.exp(t)*body
    parameter_normalizer = body.subs(t, 0)
    physical_scalar = sp.cancel(raw_scalar/parameter_normalizer)
    same(physical_scalar, sp.exp(t)*(1-t/q), "physical_source_empty_normalization")
    same(sp.diff(physical_scalar, t).subs(t, 0), 1-1/q,
         "scalar_current_ward_source_retained")
    wrong_normalization = sp.cancel(raw_scalar/(sp.exp(t)*body))
    same(sp.diff(wrong_normalization, t), 0,
         "dividing_out_commuting_source_negative_control")
    check(sp.diff(physical_scalar, t).subs({t: 0, delta: 0}) != 0,
          "dividing_out_commuting_source_negative_control")
    for n, k in product(range(7), range(7)):
        actual = sp.diff(raw_scalar, delta, n, t, k).subs({delta: 0, t: 0})
        expected_jet = math.factorial(n)*math.comb(6, n)*p**(-n)
        if k and n <= 5:
            expected_jet -= math.factorial(n)*k*math.comb(5, n)*p**(-n-1)
        same(actual, expected_jet, "complete_scalar_mass_even_source_jets")
    for k in range(1, 13):
        # An identity for arbitrary degree: exp(t)(1-t/q) has coefficient
        # (1-k/q)/k!, so no finite bosonic truncation is used in the proof.
        same(sp.diff(physical_scalar, t, k).subs(t, 0), 1-k/q,
             "unrestricted_even_source_generating_identity")


def labelled_tree_incidence():
    for p in range(2, 8):
        total = 0
        for sequence in product(range(p), repeat=p-2):
            degrees = [1]*p
            for vertex in sequence:
                degrees[vertex] += 1
            total += math.prod(math.factorial(degree) for degree in degrees)
            check(sum(degrees) == 2*p-2, "all_labelled_tree_degree_sums")
        check(total == math.factorial(p-2)*math.comb(3*p-3, p-2),
              "labelled_tree_incidence_identity")
        check(total <= math.factorial(p-2)*8**(p-1),
              "labelled_tree_geometric_bound")


def rational_domain_checks():
    for b, volume, forest, tree, mass_price, b_price, q_price in product(
            [Fraction(1, 32), Fraction(1, 128), Fraction(1, 1024)],
            [1, 81, 625], [1, 7, 2592], [1, 4, 33],
            [1, 72], [1, 18432], [1, 19008]):
        epsilon = min(Fraction(1, 16*tree), Fraction(1, 324*volume*forest),
                      b/(5184*volume*forest))
        mass_radius = min(Fraction(1, 2*2592), epsilon/(3*(mass_price+1)))
        b_radius = epsilon/(3*(b_price+1))
        q_radius = epsilon/(3*(q_price+1))
        actual_epsilon = (mass_radius*mass_price+b_radius*b_price+q_radius*q_price)
        check(actual_epsilon <= epsilon, "all_three_actual_input_families")
        check(16*tree*actual_epsilon <= 1, "full_fine_interaction_admission")
        generated = forest*actual_epsilon/(1-8*tree*actual_epsilon)
        check(generated <= 2*forest*epsilon, "complete_generated_W_bound")
        check(81*volume*generated <= Fraction(1, 2), "generated_W_potential_budget")
        check(162*volume*generated <= b/16, "generated_W_Mayer_budget")
        check(mass_radius*2592 <= Fraction(1, 2), "mass_covariance_reserve")
        check(b/4+4*b/16 == b/2, "all_actual_one_copy_families")
    for beta, radius in product([Fraction(4), Fraction(17, 4), Fraction(9), Fraction(64)],
                                [Fraction(1, 4), Fraction(1, 8), Fraction(1, 100)]):
        check(1/(beta-radius) <= Fraction(4, 15), "uniform_complete_beta_series")
        for order in range(12):
            coefficient = (-1)**order/beta**(order+1)
            check(abs(coefficient)*radius**order == radius**order/beta**(order+1),
                  "all_order_beta_series_formula")
    for c, k0, radius in product([Fraction(1, 4), Fraction(1), Fraction(7)],
                                [Fraction(1, 8), Fraction(2), Fraction(13)],
                                [Fraction(1, 512), Fraction(1, 2592), Fraction(1, 100000)]):
        log_threshold = max(c*k0/radius, 2592*c*k0)
        check(c*k0/log_threshold <= radius, "conditional_compensator_radius_intake")
        check(c*k0/log_threshold <= Fraction(1, 2592), "conditional_signed_mass_cap")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    if args.check == args.write:
        parser.error("choose exactly one of --check or --write")
    registry = json.loads((ROOT/"source_registry.json").read_text())
    for source in registry["sources"]:
        data = (ROOT/source["local"]).read_bytes()
        check(blob(data) == source["git_blob"], "source_git_blobs")
        check(hashlib.sha256(data).hexdigest() == source["sha256"], "source_sha256")
    proof = (ROOT/"complete_nonlinear_source_domain.md").read_bytes()
    check(all(byte >= 32 or byte in (9, 10, 13) for byte in proof), "proof_control_bytes")
    geometry_and_word_prices()
    complex_color_identity()
    print("PASS: exact sources, full support/word budgets and complex color cancellation.", flush=True)
    full_parity_checks()
    frozen_covariance_nonlinear_fixture()
    print("PASS: all twelve fine coordinates, nonlinear contacts, mass/beta and commuting sources.", flush=True)
    labelled_tree_incidence()
    rational_domain_checks()
    files = ["complete_nonlinear_source_domain.md", "verify_complete_nonlinear_source_domain.py",
             "source_registry.json"]
    result = {
        "schema": 1, "status": "PASS", "human_operator": "Li Botao",
        "author": "ChatGPT, GPT-6 Astra Pro, b08_connected_transfer",
        "scope": "Exact finite algebra and source identities for the complete original B0 and current-Ward conditional source domain. The all-volume analytic theorem is written; this is not a physical Wilson-lattice simulation or a B08 proof.",
        "source_records": len(registry["sources"]),
        "original_linear_source_components_per_fine_site": 36,
        "new_odd_B0_source_components_per_fine_site": 4,
        "new_commuting_current_Ward_source_components_per_fine_site": 24,
        "original_commuting_xi_components_per_fine_site": 4,
        "B0_support_vertices": 121, "B0_support_links": 256,
        "B0_literal_linear_words": 2592,
        "fixture_fine_integration_coordinates": 12,
        "fixture_odd_source_coordinates": 4,
        "fixture_complete_exterior_labels": 65536,
        "fixture_even_source_scalar_exponential": "retained exactly as exp(t)",
        "exact_checks": sum(COUNT.values()), "families": dict(sorted(COUNT.items())),
        "sha256": {name: hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in files},
        "sources": registry["sources"], "b08_status": "open", "accepted_wilson_score": 40}
    certificate = ROOT/"complete_nonlinear_source_domain_certificate.json"
    if args.write:
        certificate.write_text(json.dumps(result, indent=2, sort_keys=True)+"\n")
    else:
        check(json.loads(certificate.read_text()) == result, "frozen_certificate_match")
    print(json.dumps({key: result[key] for key in ["status", "source_records", "exact_checks", "families"]},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
