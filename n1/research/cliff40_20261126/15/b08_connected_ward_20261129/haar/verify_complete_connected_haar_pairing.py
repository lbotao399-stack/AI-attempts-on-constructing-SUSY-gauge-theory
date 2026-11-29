#!/usr/bin/env python3
"""Exact finite checks for the complete connected Haar pairing.

These checks do not evaluate a compact gauge integral or truncate a physical
Hilbert space. Matrix calculations concern the defining SU(2) generators;
the remaining checks concern original clover words and universal algebra.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parent
INPUT = "2ba2f6970e4f4ab87f25911f5f1dcb94287b9151"


def check_casimirs() -> dict:
    sigma = [
        sp.Matrix([[0, 1], [1, 0]]),
        sp.Matrix([[0, -sp.I], [sp.I, 0]]),
        sp.Matrix([[1, 0], [0, -1]]),
    ]
    generators = [-sp.I * matrix / 2 for matrix in sigma]
    assert sum((matrix * matrix for matrix in generators), sp.zeros(2)) == -sp.Rational(3, 4) * sp.eye(2)
    adjoints = []
    for generator in generators:
        adjoints.append(sp.Matrix(3, 3, lambda row, col: sp.simplify(
            -2 * sp.trace(generators[row] * (generator * generators[col] - generators[col] * generator))
        )))
    assert sum((matrix * matrix for matrix in adjoints), sp.zeros(3)) == -2 * sp.eye(3)
    # Forward derivatives insert the generator on the left. Two derivatives
    # of an inverse insert the two generators on the right with positive sign.
    fundamental = sp.Matrix(2, 2, sp.symbols("u0:4"))
    adjoint = sp.Matrix(3, 3, sp.symbols("a0:9"))
    for matrix, basis, eigenvalue, size in [
        (fundamental, generators, -sp.Rational(3, 4), 2),
        (adjoint, adjoints, -2, 3),
    ]:
        forward = sum((item * item * matrix for item in basis), sp.zeros(size))
        inverse = sum((matrix * item * item for item in basis), sp.zeros(size))
        assert sp.simplify(forward - eigenvalue * matrix) == sp.zeros(size)
        assert sp.simplify(inverse - eigenvalue * matrix) == sp.zeros(size)
    return {"fundamental_casimir": "-3/4", "adjoint_casimir": "-2", "link_orders": ["forward", "inverse"]}


def clover_paths(mu: int, nu: int) -> list[tuple[tuple[int, int], ...]]:
    return [
        ((mu, 1), (nu, 1), (mu, -1), (nu, -1)),
        ((nu, 1), (mu, -1), (nu, -1), (mu, 1)),
        ((mu, -1), (nu, -1), (mu, 1), (nu, 1)),
        ((nu, -1), (mu, 1), (nu, 1), (mu, -1)),
    ]


def original_word(origin: tuple[int, ...], steps: tuple[tuple[int, int], ...], period: int) -> list:
    location = list(origin)
    word = []
    for direction, orientation in steps:
        if orientation < 0:
            location[direction] = (location[direction] - 1) % period
        word.append((tuple(location), direction, orientation))
        if orientation > 0:
            location[direction] = (location[direction] + 1) % period
    assert tuple(location) == origin
    return word


def check_clover_support() -> dict:
    word_count = 0
    directional_counts = set()
    for period in (36, 39, 42):
        time = period // 3
        bands = []
        for origin_time in (0, time):
            support_times = set()
            for mu in range(4):
                for nu in range(mu + 1, 4):
                    for path in clover_paths(mu, nu):
                        word = original_word((origin_time, 0, 0, 0), path, period)
                        assert len({(site, direction) for site, direction, _ in word}) == 4
                        # The inverse clover word has all the same links in
                        # reversed order, with reversed occurrence orientation.
                        inverse = [(site, direction, -orientation) for site, direction, orientation in reversed(word)]
                        for full_word in (word, inverse):
                            temporal = sum(direction == 0 for _, direction, _ in full_word)
                            assert temporal == (2 if mu == 0 else 0)
                            total = -sp.Rational(3, 4) * len(full_word)
                            temporal_eigenvalue = -sp.Rational(3, 4) * temporal
                            spatial_eigenvalue = total - temporal_eigenvalue
                            assert total == -3
                            assert temporal_eigenvalue == (-sp.Rational(3, 2) if mu == 0 else 0)
                            assert spatial_eigenvalue == (-sp.Rational(3, 2) if mu == 0 else -3)
                            directional_counts.add((str(temporal_eigenvalue), str(spatial_eigenvalue)))
                            support_times.update(site[0] for site, _, _ in full_word)
                            word_count += 1
            assert support_times <= {(origin_time - 1) % period, origin_time, (origin_time + 1) % period}
            bands.append(support_times)
        assert not bands[0].intersection(bands[1])
        assert time >= 12 and period - time >= 24
    return {"periods": [36, 39, 42], "complete_oriented_clover_words": word_count, "temporal_spatial_eigenvalues": sorted(directional_counts), "support_intersections": 0}


def check_complete_score_algebra() -> dict:
    beta, gauge_first, gauge_second, fermion_first, fermion_second = sp.symbols(
        "beta gauge_first gauge_second fermion_first fermion_second"
    )
    # These placeholders are even Grassmann elements, so their products
    # commute. No square or mixed even source is set to zero.
    original = (beta * gauge_first + fermion_first / 2) ** 2 - beta * gauge_second - fermion_second / 2
    complete = beta**2 * gauge_first**2 - beta * gauge_second + beta * gauge_first * fermion_first + fermion_first**2 / 4 - fermion_second / 2
    assert sp.expand(original - complete) == 0
    assert sp.expand(complete).coeff(fermion_first, 2) == sp.Rational(1, 4)
    assert sp.expand(complete).coeff(gauge_first).coeff(fermion_first) == beta
    # The full Wilson hopping expression retains both orientations in each
    # of the four directions. Its global adjoint Casimir is exactly -2.
    mass = sp.symbols("m")
    forward = sp.symbols("forward0:4", commutative=False)
    backward = sp.symbols("backward0:4", commutative=False)
    full_hopping = sum(forward) + sum(backward)
    wilson = mass + 4 - full_hopping / 2
    haar_second = -sp.Rational(1, 2) * (-2) * full_hopping
    assert sp.expand(haar_second - 2 * (mass + 4 - wilson)) == 0
    # Connected subtraction kills the constant plaquette count. The
    # remaining gauge Hessian equals -3 beta times the beta-log response.
    response, force_square, mixed, quartic, hopping_hessian = sp.symbols(
        "response force_square mixed quartic hopping_hessian"
    )
    non_gauge_hessian = beta**2 * force_square + beta * mixed + quartic / 4 - hopping_hessian
    full_connected = non_gauge_hessian - 3 * beta * response
    reduced = sp.solve(sp.Eq(full_connected, -6), force_square)[0]
    assert sp.simplify((non_gauge_hessian / beta**2).subs(force_square, reduced) - (3 * response / beta - 6 / beta**2)) == 0
    period = sp.symbols("N", positive=True)
    assert sp.simplify((6 / beta**2).subs(beta, 4 * sp.log(period)) - sp.Rational(3, 8) / sp.log(period)**2) == 0
    return {"retained_fermion_degrees_in_even_insertion": [0, 2, 4], "retained_total_source_degrees": [2, 4, 6], "wilson_directions": 4, "wilson_orders_per_direction": 2, "full_connected_value": "-6", "running_normalized_modulus": "3/(8 log(N)^2)"}


def check_full_interference() -> dict:
    electric_t, magnetic_t, electric_0, magnetic_0 = sp.symbols(
        "electric_t magnetic_t electric_0 magnetic_0", commutative=False
    )
    full_t = electric_t + magnetic_t
    full_0 = electric_0 + magnetic_0
    temporal = sp.expand(-sp.Rational(3, 2) * (electric_t * full_0 + full_t * electric_0))
    expected = -3 * electric_t * electric_0 - sp.Rational(3, 2) * electric_t * magnetic_0 - sp.Rational(3, 2) * magnetic_t * electric_0
    assert sp.expand(temporal - expected) == 0
    spatial = sp.expand((-sp.Rational(3, 2) * electric_t - 3 * magnetic_t) * full_0 + full_t * (-sp.Rational(3, 2) * electric_0 - 3 * magnetic_0))
    assert sp.expand(temporal + spatial + 6 * full_t * full_0) == 0
    # One Haar integration by parts puts the full action score beside
    # either differentiated source. The other source has disjoint support.
    left_second = sp.expand((-3 * full_t) * full_0)
    right_second = sp.expand(full_t * (-3 * full_0))
    assert sp.expand(left_second + 3 * full_t * full_0) == 0
    assert sp.expand(right_second + 3 * full_t * full_0) == 0
    scalar = sp.symbols("real_polarization_parameter", real=True)
    polarized = ((1 + scalar) * electric_t + magnetic_t) * ((1 + scalar) * electric_0 + magnetic_0)
    differentiated = sp.diff(sp.expand(polarized), scalar).subs(scalar, 0)
    assert sp.expand(temporal + sp.Rational(3, 2) * differentiated) == 0
    # The original boundary powers still total (N-4)/2; the mark contributes
    # two unchanged transfer degrees. This is a normalization check only.
    period, time = sp.symbols("N t", integer=True, positive=True)
    assert sp.simplify((time - 2) / 2 + 2 + (period - time - 2) / 2 - period / 2) == 0
    return {"full_products": ["EE", "EB", "BE", "BB"], "temporal_coefficients": ["-3", "-3/2", "-3/2", "0"], "global_coefficients": ["-6", "-6", "-6", "-6"], "first_derivative_placements": ["-3", "-3"], "mixed_orders_kept_distinct": True, "original_arcs": ["(t-2)/2", "(N-t-2)/2"]}


def main() -> None:
    groups = [
        ("fundamental_adjoint_and_inverse_casimirs", check_casimirs),
        ("full_clover_paths_and_separated_support", check_clover_support),
        ("complete_even_score_and_response_algebra", check_complete_score_algebra),
        ("both_interference_orders_and_original_arcs", check_full_interference),
    ]
    results = [{"name": name, "passed": True, "details": function()} for name, function in groups]
    proof = ROOT / "complete_connected_haar_pairing.md"
    result = {
        "scientific_input_commit": INPUT,
        "human_operator": "Li Botao",
        "actual_ai_system": "GPT-6 Astra Pro",
        "author": "/root/connected_haar",
        "coanalysis": "/root",
        "exact_check_groups": len(results),
        "results": results,
        "proof_sha256": hashlib.sha256(proof.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "compact_gauge_integral_executed": False,
        "physical_mode_truncation": False,
        "formal_proof_kernel_verification": False,
        "native_ordered_remainder_bound_proved": False,
        "score_increment": "0",
    }
    target = ROOT / "connected_haar_checks.json"
    target.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"passed": True, "exact_check_groups": len(results), "receipt": str(target), "native_ordered_remainder_bound_proved": False}, sort_keys=True))


if __name__ == "__main__":
    main()
