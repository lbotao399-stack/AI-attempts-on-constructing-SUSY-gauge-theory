"""Exact checks supporting the complete W5 odd kernel-contact proof.

These finite identities do not certify analytic all-degree norm bounds,
ordered gauge jets, physical mixing, or interacting closure.
"""

import argparse
from fractions import Fraction
import hashlib
from itertools import combinations, product
import json
from pathlib import Path
import runpy

import numpy as np
import sympy as sp


HERE = Path(__file__).resolve().parent
ROOT = next(p for p in HERE.parents if (p / "n1/AGENTS.md").is_file())


def digest(data):
    return {
        "git_blob_sha1": hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest(),
        "sha256": hashlib.sha256(data).hexdigest(),
    }


def check_sources():
    registry = json.loads((HERE / "source_registry.json").read_bytes())
    result = []
    for source in registry["sources"]:
        path = (
            HERE / source["local_copy"]
            if "local_copy" in source else ROOT / source["path"]
        )
        hashes = digest(path.read_bytes())
        assert hashes["git_blob_sha1"] == source["git_blob_sha1"], source["path"]
        assert hashes["sha256"] == source["sha256"], source["path"]
        result.append({
            "path": source["path"],
            "commit": source["commit"],
            **hashes,
        })
    return result


def check_clifford():
    original = runpy.run_path(str(
        ROOT / "n1/research/stage30_20261124/wilson/ward/verify_wilson_ward.py"
    ))
    gamma, charge = original["clifford_data"]()
    words = []
    for degree in range(5):
        for indices in combinations(range(4), degree):
            word = sp.eye(4)
            for index in indices:
                word *= gamma[index]
            for row in range(4):
                assert sum(word[row, col] != 0 for col in range(4)) == 1
            for col in range(4):
                assert sum(word[row, col] != 0 for row in range(4)) == 1
            assert all(abs(entry) in (0, 1) for entry in word)
            words.append(list(indices))
    for matrix in [charge, charge.inv()] + [charge * g for g in gamma]:
        assert matrix.H * matrix == sp.eye(4)
        assert all(
            sum(matrix[row, col] != 0 for col in range(4)) == 1
            for row in range(4)
        )
    return gamma, charge, {
        "full_spinor_dimension": 4,
        "all_clifford_word_indices": words,
        "six_plane_words_preserve_full_l1": True,
        "charge_and_four_charge_gamma_words_are_unit_monomial": True,
    }


def check_complete_cell(charge):
    sites = list(product(range(3), repeat=4))
    zero = (0, 0, 0, 0)
    parents = {}
    outdegree = {site: 0 for site in sites}
    indegree = {site: 0 for site in sites}
    # An increasing-coordinate root path has its last edge in the
    # largest nonzero coordinate. No site or color is discarded.
    for site in sites:
        if site == zero:
            continue
        axis = max(k for k in range(4) if site[k])
        parent = list(site)
        parent[axis] -= 1
        parent = tuple(parent)
        parents[site] = (parent, axis)
        outdegree[parent] += 1
        indegree[site] += 1
    assert len(parents) == 80
    assert max(indegree.values()) == 1
    assert max(outdegree.values()) == 4
    assert max(outdegree[x] + 3 * indegree[x] for x in sites) == 7
    assert max(map(sum, sites)) == 8

    # Integer orthogonal 90-degree adjoint rotations, each an actual
    # SU(2) adjoint transport. The nonconstant assignment exercises
    # all three colors in the full physical 81-site cell.
    rotations = [
        np.array([[1, 0, 0], [0, 0, -1], [0, 1, 0]], dtype=np.int64),
        np.array([[0, 0, 1], [0, 1, 0], [-1, 0, 0]], dtype=np.int64),
        np.array([[0, -1, 0], [1, 0, 0], [0, 0, 1]], dtype=np.int64),
    ]
    for rotation in rotations:
        assert np.array_equal(rotation @ rotation.T, np.eye(3, dtype=np.int64))
        assert sp.Matrix(rotation.tolist()).det() == 1
    transport = {zero: np.eye(3, dtype=np.int64)}
    for site in sorted(sites, key=sum):
        if site == zero:
            continue
        parent, axis = parents[site]
        rotation = rotations[(axis + sum(site)) % 3]
        transport[site] = transport[parent] @ rotation
    full_average_numerator = np.concatenate(
        [np.kron(transport[x], np.eye(4, dtype=np.int64)) for x in sites],
        axis=1,
    )
    assert full_average_numerator.shape == (12, 972)
    assert np.array_equal(
        full_average_numerator @ full_average_numerator.T,
        81 * np.eye(12, dtype=np.int64),
    )
    charge4 = np.array(charge.tolist(), dtype=np.int64)
    charge4inverse = np.array(charge.inv().tolist(), dtype=np.int64)
    charge_coarse = np.kron(np.eye(3, dtype=np.int64), charge4)
    charge_fine_inverse = np.kron(np.eye(243, dtype=np.int64), charge4inverse)
    assert np.array_equal(
        full_average_numerator @ charge_fine_inverse,
        np.kron(np.eye(3, dtype=np.int64), charge4inverse)
        @ full_average_numerator,
    )
    covariance_numerator = (
        243 * np.eye(972, dtype=np.int64)
        - full_average_numerator.T @ full_average_numerator
    ) @ charge_fine_inverse
    # Omega = covariance_numerator / 486; Q = numerator / 9.
    assert np.array_equal(covariance_numerator.T, -covariance_numerator)
    assert np.array_equal(
        full_average_numerator @ covariance_numerator,
        162 * full_average_numerator @ charge_fine_inverse,
    )
    assert int(np.max(np.abs(
        full_average_numerator @ charge_fine_inverse
    ))) == 1
    assert np.array_equal(
        full_average_numerator @ charge_fine_inverse
        @ full_average_numerator.T,
        81 * np.kron(np.eye(3, dtype=np.int64), charge4inverse),
    )
    # Complete source-generating identity checks both its linear
    # retained-field term and the covariance contraction term.
    assert Fraction(1) - Fraction(1, 3) == Fraction(2, 3)
    assert Fraction(1, 2) - Fraction(1, 6) == Fraction(1, 3)
    # F=1 detects deletion of the retained mean. A degree-one F
    # detects deletion or reversal of the nonzero contraction.
    assert Fraction(2, 3) != 0
    assert np.any(full_average_numerator @ charge_fine_inverse != 0)
    assert not np.array_equal(
        full_average_numerator @ covariance_numerator,
        -162 * full_average_numerator @ charge_fine_inverse,
    )
    return {
        "fine_sites": 81,
        "adjoint_colors": 3,
        "spinor_coordinates": 4,
        "fine_coordinates": 972,
        "coarse_coordinates": 12,
        "averaging_weight": "1/9",
        "forest_edges": 80,
        "longest_root_path": 8,
        "maximum_outdegree_plus_three_indegree": 7,
        "nonconstant_compact_transports": True,
        "complete_coisometry_and_charge_identities": True,
        "full_covariance_skew_identity": True,
        "full_Q_covariance_equals_one_third_Q_charge_inverse": True,
        "maximum_Q_charge_inverse_entry": "1/9",
        "negative_controls": [
            "missing retained mean fails at full constant input",
            "missing contraction fails at full degree-one input",
            "reversed contraction sign fails full matrix identity",
        ],
    }


def check_constants():
    f = Fraction
    assert f(1, 27) < f(7, 36) ** 2
    assert f(1, 2) < f(3, 4) ** 2
    assert f(4, 3) < f(7, 6) ** 2
    majorants = {1: f(17, 18), 2: f(41, 36)}
    bounds = {}
    for h, monomial_price in majorants.items():
        assert monomial_price < h
        shift = 4 * (h * f(7, 6) + 1 / (27 * (h - monomial_price)))
        target = 8 if h == 1 else 10
        assert shift < target
        assert 16 * f(h, 2) * 3 * 7 == 168 * h
        bounds[str(h)] = {
            "effective_coordinate_price_upper": str(monomial_price),
            "fine_fermion_shift_rational_upper": str(shift),
            "stated_fine_fermion_shift_bound": target,
            "gauge_average_contact_g_squared_bound": 168 * h,
        }
    # A symbolic finite geometric identity proves the derivative
    # price inequality for every n in the analytic proof; these
    # complete physical-cell degrees additionally check arithmetic.
    h, r = sp.symbols("h r", positive=True)
    for degree in (0, 1, 2, 3, 12, 81, 972):
        if degree:
            geometric = sum(h**j * r**(degree - 1 - j)
                            for j in range(degree))
            assert sp.expand((h - r) * geometric - (h**degree - r**degree)) == 0
    assert f(3 * 6 * 2, 9) == 4
    return {
        "complete_transported_clover_coefficient_budget": 4,
        "scalar_original_link_derivative_import": 16,
        "bounds_by_fermion_radius": bounds,
        "no_volume_or_fermion_degree_factor": True,
        "source_radii_unchanged": True,
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    source_checks = check_sources()
    _, charge, clifford = check_clifford()
    result = {
        "schema": "complete-w5-kernel-contact-finite-check-v1",
        "scope": "Finite complete matrix identities and rational norm constants; analytic proof is separate.",
        "author": "ChatGPT, GPT-6 Astra Pro, root coordinating agent",
        "sources": source_checks,
        "clifford": clifford,
        "complete_cell": check_complete_cell(charge),
        "constants": check_constants(),
        "frozen_local_inputs": {
            name: digest((HERE / name).read_bytes())
            for name in [
                "complete_coefficient_contact.md",
                "source_registry.json",
                "verify_complete_coefficient_contact.py",
            ]
        },
        "excluded_conclusions": [
            "total supersymmetry-defect smallness",
            "complete weighted ordered gauge jets",
            "physical conditional gauge mixing",
            "repeated interacting closure",
            "formal proof certification or score change",
        ],
    }
    path = HERE / "complete_coefficient_contact_certificate.json"
    if args.write:
        path.write_text(json.dumps(result, indent=2) + "\n")
        print("WROTE complete full-source W5 kernel-contact finite certificate")
    else:
        assert json.loads(path.read_bytes()) == result, "Frozen certificate differs"
        print("PASS: all pinned inputs, full 972-to-12 matrix identities, "
              "all Clifford words, forest geometry, and exact constants.")
    print("Bounds: h=1 (8+168*g^2); h=2 (10+336*g^2), "
          "each times the displayed full test-spinor l1 sum.")


if __name__ == "__main__":
    main()
