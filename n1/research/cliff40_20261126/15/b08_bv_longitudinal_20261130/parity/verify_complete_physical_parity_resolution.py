#!/usr/bin/env python3
"""Exact full-Fock and complete-spinor checks of physical parity identities.

The six-mode matrix fixture checks the general canonical conjugacy identity;
it is not a physical lattice or an evaluated physical source integral.
Every occupation and every ordered source monomial is retained. One joined
primary symmetry method group; no physical sign or margin is assigned.
"""
from __future__ import annotations

import argparse
from functools import lru_cache
import hashlib
import itertools
import json
from pathlib import Path

import sympy as sp


HERE = Path(__file__).resolve().parent
INPUT = "af8a1738822ea8644907c49dd702af12c2b6bfbd"
TREE = "79076ace0d981f7d9a7781f6158e2f14146f4d9a"
PROOF = HERE / "complete_physical_parity_resolution.md"
REGISTRY = HERE / "source_registry.json"
CERTIFICATE = HERE / "complete_physical_parity_resolution_certificate.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def equal(left, right):
    if isinstance(left, sp.MatrixBase):
        assert left.shape == right.shape
        assert all(sp.expand(value) == 0 for value in left - right)
    else:
        assert sp.expand(left - right) == 0


def source_pins():
    registry = json.loads(REGISTRY.read_text())
    assert registry["input_commit"] == INPUT
    assert registry["input_tree"] == TREE
    for entry in registry["sources"]:
        data = (HERE / entry["copy"]).read_bytes()
        assert len(data) == entry["bytes"]
        assert hashlib.sha256(data).hexdigest() == entry["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == entry["git_blob_sha"]
    return len(registry["sources"])


def canonical_checks():
    modes = 6
    dimension = 1 << modes
    permutation = tuple(reversed(range(modes)))
    inversion = sp.zeros(modes)
    for source, target in enumerate(permutation):
        inversion[target, source] = 1
    equal(inversion * inversion, sp.eye(modes))
    occupations = [tuple(index for index in range(modes) if mask >> index & 1)
                   for mask in range(dimension)]

    @lru_cache(None)
    def word_action(word, creation=False):
        result = {}
        for mask in range(dimension):
            current, sign = mask, 1
            for index in reversed(word):
                occupied = bool(current >> index & 1)
                if occupied == creation:
                    break
                if (current & ((1 << index) - 1)).bit_count() % 2:
                    sign = -sign
                current ^= 1 << index
            else:
                result[mask] = (current, sign)
        return result

    annihilation = []
    for index in range(modes):
        matrix = sp.zeros(dimension)
        for source, (target, sign) in word_action((index,)).items():
            matrix[target, source] = sign
        annihilation.append(matrix)
    identity = sp.eye(dimension)
    for first in range(modes):
        for second in range(modes):
            equal(annihilation[first] * annihilation[second].H
                  + annihilation[second].H * annihilation[first],
                  identity if first == second else sp.zeros(dimension))
            equal(annihilation[first] * annihilation[second]
                  + annihilation[second] * annihilation[first], sp.zeros(dimension))

    unitary = sp.zeros(dimension)
    image, phase = {}, {}
    for mask, occupied in enumerate(occupations):
        reordered = [permutation[index] for index in occupied]
        inversions = sum(reordered[first] > reordered[second]
                         for first in range(len(reordered))
                         for second in range(first + 1, len(reordered)))
        target = sum(1 << index for index in reordered)
        value = sp.I ** len(occupied) * (-1) ** inversions
        unitary[target, mask] = value
        image[mask], phase[mask] = target, (len(occupied) + 2 * inversions) % 4
    parity = sp.diag(*[(-1) ** len(occupied) for occupied in occupations])
    equal(unitary * unitary.H, identity)
    equal(unitary ** 2, parity)
    equal(unitary ** 4, identity)
    equal(unitary * parity, parity * unitary)
    for index in range(modes):
        equal(unitary * annihilation[index] * unitary.H,
              -sp.I * annihilation[permutation[index]])
        equal(unitary * annihilation[index].H * unitary.H,
              sp.I * annihilation[permutation[index]].H)

    # Positive, real, non-diagonal complete one-particle density matrix.
    spatial = sp.diag(*range(7, 13))
    for first in range(modes):
        for second in range(first + 1, modes):
            spatial[first, second] = spatial[second, first] = 1 if (first + second) % 2 else -1
    assert all(spatial[:size, :size].det() > 0 for size in range(1, modes + 1))
    pairing = sp.zeros(modes)
    for first in range(modes):
        for second in range(first + 1, modes):
            pairing[first, second] = first + second + 1 + sp.I * (first + 2 * second - 3)
            pairing[second, first] = -pairing[first, second]
    assert spatial * pairing != pairing * spatial
    reflected_spatial = inversion * spatial * inversion.T
    reflected_pairing = -inversion * pairing * inversion.T

    def density(complete_spatial, complete_pairing):
        # Jacobi's complementary-minor formula computes det(B) Gamma(B^-1)
        # on every exterior power without rational matrix inversion.
        exterior = sp.zeros(dimension)
        for row, occupied_row in enumerate(occupations):
            for column, occupied_column in enumerate(occupations):
                if len(occupied_row) != len(occupied_column):
                    continue
                missing_row = [index for index in range(modes) if index not in occupied_column]
                missing_column = [index for index in range(modes) if index not in occupied_row]
                exterior[row, column] = ((-1) ** (sum(occupied_row) + sum(occupied_column))
                                        * complete_spatial.extract(missing_row, missing_column).det())
        exponent = sp.zeros(dimension)
        for first in range(modes):
            for second in range(first + 1, modes):
                exponent -= complete_pairing[first, second] * annihilation[first] * annihilation[second]
        full_exponential = identity.copy()
        power = identity.copy()
        for degree in range(1, modes // 2 + 1):
            power = (power * exponent).applyfunc(sp.expand)
            full_exponential += power / sp.factorial(degree)
        equal(power * exponent, sp.zeros(dimension))
        full_exponential = full_exponential.applyfunc(sp.expand)
        # Retain the complete annihilation, exterior and creation factors.
        result = ((full_exponential * exterior).applyfunc(sp.expand)
                  * full_exponential.H)
        return result.applyfunc(sp.expand)

    original_density = density(spatial, pairing)
    reflected_density = density(reflected_spatial, reflected_pairing)
    equal(unitary * reflected_density * unitary.H, original_density)
    equal(original_density.H, original_density)
    equal(parity * original_density, original_density * parity)

    # Complete numerical matrices have Gaussian-integer coefficients. Use
    # that exact ring for the exhaustive coefficient loop; no floating
    # arithmetic or approximate zero comparison is used.
    def gaussian_entries(matrix):
        result = {}
        for row in range(dimension):
            for column in range(dimension):
                real, imaginary = matrix[row, column].as_real_imag()
                assert real.is_Integer and imaginary.is_Integer
                result[row, column] = (int(real), int(imaginary))
        return result

    original_entries = gaussian_entries(original_density)
    reflected_entries = gaussian_entries(reflected_density)

    def rotate(value, exponent):
        real, imaginary = value
        return ((real, imaginary), (-imaginary, real),
                (-real, -imaginary), (imaginary, -real))[exponent % 4]

    def source_matrix(complete_density, annihilation_word, creation_word):
        result = {}
        for row_inside, (row, row_sign) in word_action(annihilation_word).items():
            for column, (column_inside, column_sign) in word_action(creation_word, True).items():
                real, imaginary = complete_density[row_inside, column_inside]
                if real or imaginary:
                    sign = row_sign * column_sign
                    result[row, column] = (sign * real, sign * imaginary)
        return result

    def transform(entries):
        return {(image[row], image[column]):
                rotate(value, phase[row] - phase[column])
                for (row, column), value in entries.items()}

    source_monomials = 0
    checked_entries = 0
    for annihilation_word in occupations:
        for creation_word in occupations:
            reflected_source = source_matrix(reflected_entries, annihilation_word, creation_word)
            transformed = transform(reflected_source)
            source = source_matrix(original_entries,
                                   tuple(permutation[index] for index in annihilation_word),
                                   tuple(permutation[index] for index in creation_word))
            scalar = len(creation_word) - len(annihilation_word)
            expected = {key: rotate(value, scalar) for key, value in source.items()}
            assert transformed == expected
            source_monomials += 1
            checked_entries += len(transformed)

    # Test both actual trace functionals of full ordered source words. The
    # fixtures test canonical seam signs, not their physical values at N=36.
    seam_checks = 0
    for first, second in [((0,), (1,)), ((0, 2), (1, 3)), ((0, 1, 4), (2, 3, 5))]:
        original_first = sp.zeros(dimension)
        original_second = sp.zeros(dimension)
        for key, value in source_matrix(original_entries, first, ()).items():
            original_first[key] = value[0] + sp.I * value[1]
        for key, value in source_matrix(original_entries, (), second).items():
            original_second[key] = value[0] + sp.I * value[1]
        word = (original_first * original_density).applyfunc(sp.expand)
        word = (word * original_second).applyfunc(sp.expand)
        word = (word * original_density).applyfunc(sp.expand)
        transformed_word = unitary * word * unitary.H
        equal(transformed_word.trace(), word.trace())
        equal((parity * transformed_word).trace(), (parity * word).trace())
        seam_checks += 2
    return {"full_canonical_modes": modes, "full_fock_dimension": dimension,
            "canonical_source_monomials": source_monomials,
            "checked_nonzero_source_entries": checked_entries,
            "temporal_trace_seam_comparisons": seam_checks,
            "complete_spatial_matrix_determinant": str(spatial.det()),
            "fixture_is_physical_lattice": False}


def complete_spinor_checks():
    gamma0 = sp.diag(1, 1, -1, -1)
    current_real = sp.symbols("current_real_0:4", real=True)
    current_imaginary = sp.symbols("current_imaginary_0:4", real=True)
    electric_real = sp.symbols("electric_real_0:4", real=True)
    electric_imaginary = sp.symbols("electric_imaginary_0:4", real=True)
    current = sp.Matrix([real + sp.I * imaginary for real, imaginary in zip(current_real, current_imaginary)])
    electric = sp.Matrix([real + sp.I * imaginary for real, imaginary in zip(electric_real, electric_imaginary)])
    norm = sp.expand((current.H * current)[0])
    gamma_norm = sp.expand((current.H * gamma0 * current)[0])
    mixed = sp.expand(sp.re((current.H * electric)[0]))
    gamma_mixed = sp.expand(sp.re((current.H * gamma0 * electric)[0]))
    combinations = 0
    for first_parity, second_parity in [(1, -1), (-1, 1)]:
        first_root = 1 if first_parity == 1 else sp.I
        second_root = 1 if second_parity == 1 else sp.I
        first_change = sp.Matrix([[1, 1], [1 / first_root, -1 / first_root]]) / sp.sqrt(2)
        second_change = sp.Matrix([[1, 1], [1 / second_root, -1 / second_root]]) / sp.sqrt(2)
        equal(first_change.H * first_change, sp.eye(2))
        equal(second_change.H * second_change, sp.eye(2))
        equal(sp.Matrix([[0, first_parity], [1, 0]]) * first_change,
              first_change * sp.diag(first_root, -first_root))
        equal(sp.Matrix([[0, second_parity], [1, 0]]) * second_change,
              second_change * sp.diag(second_root, -second_root))
        totals = [0, 0, 0, 0]
        class_totals = {1: [0, 0], -1: [0, 0]}
        for first_index, first_phase in enumerate((first_root, -first_root)):
            for second_index, second_phase in enumerate((second_root, -second_root)):
                sign = sp.simplify(-sp.I * first_phase / second_phase)
                assert sign in (1, -1)
                transformed_current = (current + sign * gamma0 * current) / 2
                transformed_electric = (electric + sign * gamma0 * electric) / 2
                # Independently compute the full state-space basis change,
                # retaining both original momentum states and every output.
                from_basis_current = sp.zeros(4, 1)
                from_basis_electric = sp.zeros(4, 1)
                for output in range(4):
                    full_current = sp.diag(current[output], (-sp.I * gamma0 * current)[output])
                    full_electric = sp.diag(electric[output], (-sp.I * gamma0 * electric)[output])
                    from_basis_current[output] = (first_change.H * full_current * second_change)[first_index, second_index]
                    from_basis_electric[output] = (first_change.H * full_electric * second_change)[first_index, second_index]
                equal(from_basis_current, transformed_current)
                equal(from_basis_electric, transformed_electric)
                equal(gamma0 * transformed_current, sign * transformed_current)
                equal(gamma0 * transformed_electric, sign * transformed_electric)
                new_norm = sp.expand((transformed_current.H * transformed_current)[0])
                new_gamma_norm = sp.expand((transformed_current.H * gamma0 * transformed_current)[0])
                new_mixed = sp.expand(sp.re((transformed_current.H * transformed_electric)[0]))
                new_gamma_mixed = sp.expand(sp.re((transformed_current.H * gamma0 * transformed_electric)[0]))
                equal(new_norm, (norm + sign * gamma_norm) / 2)
                equal(new_mixed, (mixed + sign * gamma_mixed) / 2)
                equal(new_norm * new_gamma_mixed - new_gamma_norm * new_mixed, 0)
                for index, value in enumerate((new_norm, new_gamma_norm, new_mixed, new_gamma_mixed)):
                    totals[index] += value
                class_totals[int(sign)][0] += new_norm
                class_totals[int(sign)][1] += new_mixed
                combinations += 1
        for value, expected in zip(totals, (2 * norm, 2 * gamma_norm, 2 * mixed, 2 * gamma_mixed)):
            equal(value, expected)
        for sign in (1, -1):
            equal(class_totals[sign][0], norm + sign * gamma_norm)
            equal(class_totals[sign][1], mixed + sign * gamma_mixed)
        # Cross-multiplied conditional covariance: no source or class zero
        # has been divided out. This is the retained fixed-momentum defect.
        equal((norm + gamma_norm) * (mixed - gamma_mixed)
              - (norm - gamma_norm) * (mixed + gamma_mixed),
              2 * (gamma_norm * mixed - norm * gamma_mixed))
    return {"full_spinor_outputs": 4, "independent_real_source_indeterminates": 16,
            "complete_phase_pair_comparisons": combinations,
            "same_transition_covariance_redistributed": True,
            "physical_mixed_center_cancelled": False}


def complete_momentum_checks():
    results = []
    for size in (36, 39):
        seen = set()
        fixed = 0
        paired = 0
        for momentum in itertools.product(range(size), repeat=3):
            if momentum in seen:
                continue
            opposite = tuple((-value) % size for value in momentum)
            seen.add(momentum)
            seen.add(opposite)
            if opposite == momentum:
                fixed += 1
            else:
                paired += 1
        assert len(seen) == size ** 3
        assert fixed == (8 if size % 2 == 0 else 1)
        assert fixed + 2 * paired == size ** 3
        results.append({"N": size, "all_momenta": len(seen),
                        "self_inverse_momenta": fixed, "complete_two_momentum_orbits": paired})
    return results


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write-certificate", action="store_true")
    options = parser.parse_args()
    result = {
        "schema": 1, "input_commit": INPUT, "input_tree": TREE,
        "proof_sha256": digest(PROOF), "source_registry_sha256": digest(REGISTRY),
        "complete_pinned_inputs": source_pins(),
        "canonical_checks": canonical_checks(),
        "complete_spinor_checks": complete_spinor_checks(),
        "complete_momentum_checks": complete_momentum_checks(),
        "new_primary_method_groups": 1, "new_diagnostic_method_groups": 0,
        "actual_signed_endpoint": False, "actual_determinant_margin": False,
        "actual_current_normalized_covariance_bound": False,
        "original_admissible_small_ratio_sequence": False,
        "completion_credit": 0,
        "scope": "Exact canonical and full-orbit algebra checks; the analytic theorem acts on all original physical states. No finite fixture is a physical numerator or current-scale estimate."
    }
    if options.write_certificate:
        CERTIFICATE.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    else:
        assert json.loads(CERTIFICATE.read_text()) == result
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
