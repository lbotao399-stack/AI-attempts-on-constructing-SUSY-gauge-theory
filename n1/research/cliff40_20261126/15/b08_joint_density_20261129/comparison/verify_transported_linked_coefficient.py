#!/usr/bin/env python3
"""Exact finite coefficient/transport audits; no physical relative estimate."""

from itertools import product
from pathlib import Path
import json
import platform
import sympy as sp


HERE = Path(__file__).resolve().parent
PAULI = (sp.Matrix([[0, 1], [1, 0]]),
         sp.Matrix([[0, -sp.I], [sp.I, 0]]), sp.diag(1, -1))
GENERATORS = tuple(-sp.I * value / 2 for value in PAULI)
GAMMA0 = sp.diag(1, 1, -1, -1)
GAMMA = tuple(sp.BlockMatrix([[sp.zeros(2), sp.I * value],
                             [-sp.I * value, sp.zeros(2)]]).as_explicit()
              for value in PAULI)
SITES = tuple(product(range(2), repeat=3))
SITE_INDEX = {site: index for index, site in enumerate(SITES)}


def canonical(value):
    return sp.SparseMatrix(value).applyfunc(sp.expand)


def zero(value):
    assert all(sp.cancel(entry) == 0 for entry in
               sp.SparseMatrix(value).todok().values())


def nonzero(value):
    return any(sp.cancel(entry) != 0 for entry in
               sp.SparseMatrix(value).todok().values())


def shifted(site, direction, sign=1):
    result = list(site)
    result[direction] = (result[direction] + sign) % 2
    return tuple(result)


def gauge_configurations():
    elementary = tuple((3 * sp.eye(2) + 4 * sp.I * value) / 5
                       for value in PAULI)
    choices = (sp.eye(2), *elementary,
               canonical(elementary[0] * elementary[1]),
               canonical(elementary[1] * elementary[2]),
               canonical(elementary[2] * elementary[0]),
               canonical(elementary[2] * elementary[1]))
    configurations = []
    for layer in range(3):
        links = {}
        for site in SITES:
            for direction in range(3):
                index = (SITE_INDEX[site] * (direction + 2)
                         + 3 * layer + direction + site[(direction + 1) % 3]) % 8
                links[(site, direction)] = choices[index]
        configurations.append(links)
    for links in configurations:
        for link in links.values():
            zero(link * link.adjoint() - sp.eye(2))
            assert sp.expand(link.det()) == 1
    return configurations


def linked_matrix(left, center, right, site, direction):
    incoming = shifted(site, direction, -1)
    return canonical(
        (left[(site, direction)] - center[(site, direction)])
        * (right[(site, direction)].adjoint()
           - center[(site, direction)].adjoint())
        - (left[(incoming, direction)].adjoint()
           - center[(incoming, direction)].adjoint())
        * (right[(incoming, direction)] - center[(incoming, direction)]))


def shifts(center, transported=True):
    result = []
    for direction in range(3):
        entries = {}
        for site in SITES:
            destination = shifted(site, direction)
            link = center[(site, direction)]
            adjoint = canonical(sp.Matrix(3, 3, lambda row, col:
                sp.trace(PAULI[row] * link * PAULI[col] * link.adjoint()) / 2))
            zero(adjoint * adjoint.T - sp.eye(3))
            for row in range(3):
                for col in range(3):
                    value = adjoint[row, col] if transported else int(row == col)
                    if value:
                        entries[(3 * SITE_INDEX[site] + row,
                                 3 * SITE_INDEX[destination] + col)] = value
        result.append(sp.SparseMatrix(24, 24, entries))
    return result


def coefficient_row(matrix, values):
    return canonical(sp.kronecker_product(matrix, values.T))


def decomposed_contact(coefficients, translations, mass, retain_gamma0=True):
    symmetric = (mass + 3) * sp.eye(24) - sum(
        (value + value.T for value in translations), sp.zeros(24)) / 2
    derivatives = [(value - value.T) / 2 for value in translations]
    result = sum((coefficient_row(GAMMA0 * GAMMA[direction],
                                  symmetric * coefficients[direction])
                  for direction in range(3)), sp.zeros(4, 96))
    result -= coefficient_row(GAMMA0, sum(
        (derivatives[direction] * coefficients[direction]
         for direction in range(3)), sp.zeros(24, 1)))
    for first in range(3):
        for second in range(first + 1, 3):
            clifford = GAMMA[first] * GAMMA[second]
            if retain_gamma0:
                clifford = GAMMA0 * clifford
            result += coefficient_row(clifford,
                derivatives[first] * coefficients[second]
                - derivatives[second] * coefficients[first])
    return canonical(result)


def check_complete_coefficient_identity(configurations):
    left, center, right = configurations
    coefficients = []
    for direction in range(3):
        coefficients.append(canonical(sp.Matrix([
            sp.trace(GENERATORS[color]
                     * linked_matrix(left, center, right, site, direction))
            for site in SITES for color in range(3)])))
    assert all(nonzero(value) for value in coefficients)
    translations = shifts(center)
    for value in translations:
        zero(value * value.T - sp.eye(24))
    mass = sp.Symbol("mass", real=True)
    scalar = (mass + 3) * sp.eye(24) - sum(
        (value + value.T for value in translations), sp.zeros(24)) / 2
    stencil = sp.kronecker_product(sp.eye(4), scalar)
    for direction in range(3):
        stencil += sp.kronecker_product(
            GAMMA[direction], (translations[direction] - translations[direction].T) / 2)
    original = sum((coefficient_row(GAMMA0 * GAMMA[direction], coefficients[direction])
                    for direction in range(3)), sp.zeros(4, 96)) * stencil
    transported = decomposed_contact(coefficients, translations, mass)
    zero(original - transported)
    assert nonzero(original - decomposed_contact(coefficients, translations, mass, False))
    assert nonzero(original - decomposed_contact(coefficients, shifts(center, False), mass))
    return {
        "status": "passed",
        "periodic_sites": len(SITES),
        "adjoint_variables": 24,
        "spinor_outputs": 4,
        "source_coefficients_compared": 384,
        "mass": "symbolic, exact affine identity",
        "both_link_orientations": True,
        "gamma0_omission_rejected": True,
        "untransported_coefficient_rejected": True,
    }


def path_factors(configuration, site, path):
    current = site
    result = []
    for signed_direction in path:
        direction = abs(signed_direction) - 1
        if signed_direction > 0:
            result.append(configuration[(current, direction)])
            current = shifted(current, direction)
        else:
            current = shifted(current, direction, -1)
            result.append(configuration[(current, direction)].adjoint())
    assert current == site
    return result


def ordered_product(factors):
    result = sp.eye(2)
    for factor in factors:
        result = canonical(result * factor)
    return result


def clover_paths(first, second):
    first += 1
    second += 1
    return ((first, second, -first, -second),
            (second, -first, -second, first),
            (-first, -second, first, second),
            (-second, first, second, -first))


def clover(configuration, site, first, second):
    value = sp.zeros(2)
    for path in clover_paths(first, second):
        face = ordered_product(path_factors(configuration, site, path))
        value += (face - face.adjoint()) / 8
    return canonical(value)


def check_ordered_clover_transport(configurations):
    count = 0
    reversed_order_detected = False
    for lower, upper in zip(configurations, configurations[1:]):
        for site in SITES:
            for first in range(3):
                for second in range(first + 1, 3):
                    for original_path in clover_paths(first, second):
                        for path in (original_path, tuple(-entry for entry in original_path[::-1])):
                            lower_factors = path_factors(lower, site, path)
                            upper_factors = path_factors(upper, site, path)
                            telescope = sp.zeros(2)
                            for position in range(4):
                                telescope += ordered_product(upper_factors[:position]) * (
                                    upper_factors[position] - lower_factors[position]) * ordered_product(
                                        lower_factors[position + 1:])
                            difference = ordered_product(upper_factors) - ordered_product(lower_factors)
                            zero(difference - telescope)
                            reversed_order_detected |= nonzero(
                                difference - ordered_product(upper_factors[::-1])
                                + ordered_product(lower_factors[::-1]))
                            count += 1
        for key in lower:
            zero(upper[key].adjoint() - lower[key].adjoint()
                 + upper[key].adjoint() * (upper[key] - lower[key]) * lower[key].adjoint())
    assert reversed_order_detected
    constant_links = ((3 * sp.eye(2) + 4 * sp.I * PAULI[0]) / 5,
                      (3 * sp.eye(2) + 4 * sp.I * PAULI[1]) / 5, sp.eye(2))
    static = {(site, direction): constant_links[direction]
              for site in SITES for direction in range(3)}
    for site in SITES:
        for direction in range(3):
            zero(linked_matrix(static, static, static, site, direction))
        zero(clover(static, site, 0, 1) - sp.Rational(576, 625) * GENERATORS[2])
        zero(clover(static, site, 0, 2))
        zero(clover(static, site, 1, 2))
    return {
        "status": "passed",
        "ordered_face_transports": count,
        "slabs": 2,
        "all_four_clover_leaves_and_inverse_paths": True,
        "inverse_edge_identity": True,
        "noncommuting_order_change_rejected": True,
        "static_linked_coefficient": "0",
        "static_full_clover_F12": "576/625 T_3",
        "scope": "pointwise source rejection; no conclusion about physical integration or large N",
    }


def canonical_rows():
    rows = []
    for mode in range(6):
        entries = {}
        for occupation in range(64):
            if occupation & (1 << mode):
                entries[(occupation ^ (1 << mode), occupation)] = (
                    -1) ** ((occupation & ((1 << mode) - 1)).bit_count())
        rows.append(sp.SparseMatrix(64, 64, entries))
    return rows


def paired_half_densities(rows):
    result = []
    for configuration in range(3):
        triangular = sp.eye(64)
        for first in (0, 2, 4):
            triangular = canonical(triangular * (sp.eye(64)
                + sp.Rational(configuration + first + 1, 7)
                * rows[first] * rows[first + 1]))
        diagonal = sp.diag(*[sp.Integer(2 + configuration) ** occupation.bit_count()
                            for occupation in range(64)])
        half = canonical(triangular * diagonal * triangular.T)
        zero(half - half.T)
        result.append(half)
    return result


def check_endpoint_dependent_cut_transport(configurations):
    rows = canonical_rows()
    halves = paired_half_densities(rows)
    densities = [canonical(value * value) for value in halves]
    for density in densities:
        assert any(nonzero(row * density - density * row) for row in rows)
    # All twelve original coherent Majorana rows, with the epsilon signs kept.
    sources = []
    for density in densities:
        sources.append([canonical(density * rows[3 + color].T) for color in range(3)]
                       + [canonical(-density * rows[color].T) for color in range(3)]
                       + [canonical(rows[mode] * density) for mode in range(6)])
    kinetic = sp.Matrix([[3, 1, 1], [1, 4, 2], [1, 2, 6]])
    assert all(kinetic[:size, :size].det() > 0 for size in range(1, 4))
    site = (0, 0, 0)
    linked_direction = 0
    transport_direction = 1
    source_site = shifted(site, transport_direction)
    linked = {(left, middle, right): linked_matrix(
        configurations[left], configurations[middle], configurations[right],
        source_site, linked_direction)
        for left, middle, right in product(range(3), repeat=3)}
    assert any(nonzero(linked[(left, middle, right)] - linked[(other, middle, right)])
               for left, middle, right, other in product(range(3), repeat=4))
    assert any(nonzero(linked[(left, middle, right)] - linked[(left, middle, other)])
               for left, middle, right, other in product(range(3), repeat=4))
    assert any(nonzero(value) for value in linked.values())
    comparisons = 0
    left_error_nonzero = False
    right_error_nonzero = False
    combined_error_nonzero = False
    left_source_cache = {}
    full_payload_cache = {}
    # Compare full auxiliary-color/Fock blocks after summing the middle state.
    # No source row or Fock occupation is selected out.
    for inverse_transport in (False, True):
        links = [configuration[(site, transport_direction)]
                 for configuration in configurations]
        if inverse_transport:
            links = [value.adjoint() for value in links]
        for left, right in product(range(3), repeat=2):
            for source_row in range(12):
                original = sp.SparseMatrix(128, 128, {})
                outside = sp.SparseMatrix(128, 128, {})
                left_error = sp.SparseMatrix(128, 128, {})
                right_error = sp.SparseMatrix(128, 128, {})
                for middle in range(3):
                    left_key = (left, middle, source_row)
                    if left_key not in left_source_cache:
                        left_source_cache[left_key] = canonical(
                            halves[left] * sources[middle][source_row])
                    payload_key = (left, middle, right, source_row)
                    if payload_key not in full_payload_cache:
                        full_payload_cache[payload_key] = canonical(
                            left_source_cache[left_key] * halves[right])
                    payload = full_payload_cache[payload_key]
                    coefficient = linked[(left, middle, right)]
                    weight = kinetic[left, middle] * kinetic[middle, right]
                    original += weight * sp.kronecker_product(canonical(
                        links[middle] * coefficient * links[middle].adjoint()), payload)
                    outside += weight * sp.kronecker_product(canonical(
                        links[left] * coefficient * links[right].adjoint()), payload)
                    left_error += weight * sp.kronecker_product(canonical(
                        (links[middle] - links[left]) * coefficient * links[middle].adjoint()), payload)
                    right_error += weight * sp.kronecker_product(canonical(
                        links[left] * coefficient * (links[middle].adjoint() - links[right].adjoint())), payload)
                zero(original - outside - left_error - right_error)
                left_error_nonzero |= nonzero(left_error)
                right_error_nonzero |= nonzero(right_error)
                combined_error_nonzero |= nonzero(left_error + right_error)
                comparisons += 1
    assert left_error_nonzero and right_error_nonzero and combined_error_nonzero
    return {
        "status": "passed",
        "configuration_states": 3,
        "all_fermion_occupations": 64,
        "full_Majorana_source_rows": 12,
        "paired_density": True,
        "both_boundary_parameters_nontrivial": True,
        "both_linked_orientations": True,
        "both_endpoint_transport_orientations": True,
        "complete_color_Fock_block_comparisons": comparisons,
        "left_source_error_nonzero": left_error_nonzero,
        "right_source_error_nonzero": right_error_nonzero,
        "sum_of_source_errors_nonzero": combined_error_nonzero,
        "scope": "full finite algebra audit; not a truncation of the physical integral",
    }


def main():
    configurations = gauge_configurations()
    groups = {}
    groups["complete_covariant_linked_coefficient"] = check_complete_coefficient_identity(configurations)
    print("Complete covariant linked coefficient: passed", flush=True)
    groups["ordered_clover_transport_and_local_rejection"] = check_ordered_clover_transport(configurations)
    print("Ordered clover transport and local rejection: passed", flush=True)
    groups["endpoint_dependent_complete_source_cut_transport"] = check_endpoint_dependent_cut_transport(configurations)
    print("Endpoint-dependent complete source cut transport: passed", flush=True)
    receipt = {
        "input_commit": "0526b68bcbda5f14e04fa2bf17830ec7f1f7c818",
        "input_tree": "719fcfb630dc29118ee95f2e5df4770c7e7a2876",
        "python": platform.python_version(),
        "sympy": sp.__version__,
        "exact_check_groups": len(groups),
        "checks": groups,
        "signed_current_relative_estimate_proved": False,
        "physical_integral_executed": False,
        "score_and_acceptance_criteria_changed": False,
    }
    HERE.joinpath("transported_linked_coefficient_checks.json").write_text(
        json.dumps(receipt, indent=2, sort_keys=True) + "\n")
    print(json.dumps(receipt, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
