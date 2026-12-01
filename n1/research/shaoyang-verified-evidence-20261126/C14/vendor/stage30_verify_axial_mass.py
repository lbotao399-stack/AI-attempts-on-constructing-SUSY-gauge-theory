#!/usr/bin/env python3
"""Finite checks for the Wilson center/axial identities and full source minors.

This certificate checks only the finite identities executed below.  The
thermal lower bound and the asymptotic mass estimate are analytic arguments
in thermal_mass_endpoint.md, not conclusions drawn from these examples.
"""

from itertools import combinations, product
from math import comb
from pathlib import Path
import json

import numpy as np
import sympy as sp


TOLERANCE = 2e-10
RNG = np.random.default_rng(20261124)
RESIDUALS = {}


def record(name, actual, expected):
    actual, expected = np.asarray(actual), np.asarray(expected)
    residual = float(np.max(np.abs(actual - expected), initial=0.0))
    scale = max(1.0, float(np.max(np.abs(expected), initial=0.0)))
    RESIDUALS[name] = residual / scale
    assert residual / scale < TOLERANCE, (name, residual, scale)


IDENTITY_TWO = np.eye(2, dtype=complex)
PAULI = [np.array([[0, 1], [1, 0]], complex),
         np.array([[0, -1j], [1j, 0]], complex),
         np.array([[1, 0], [0, -1]], complex)]
EPSILON = np.array([[0, 1], [-1, 0]], complex)
ZERO_TWO = np.zeros((2, 2), complex)
GAMMA = [np.diag([1, 1, -1, -1]).astype(complex)] + [
    np.block([[ZERO_TWO, 1j * sigma], [-1j * sigma, ZERO_TWO]])
    for sigma in PAULI
]
CHARGE = np.block([[ZERO_TWO, EPSILON], [EPSILON, ZERO_TWO]])
CHIRAL = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]


def su2(quaternion):
    return quaternion[0] * IDENTITY_TWO + 1j * sum(
        quaternion[j + 1] * PAULI[j] for j in range(3))


def adjoint(link):
    result = np.empty((3, 3), float)
    for i in range(3):
        for j in range(3):
            value = np.trace(PAULI[i] @ link @ PAULI[j] @ link.conj().T) / 2
            assert abs(value.imag) < TOLERANCE
            result[i, j] = value.real
    return result


QUATERNIONS = [[1, 0, 0, 0], [0, 1, 0, 0],
               [0.5, 0.5, 0.5, 0.5], [0.6, 0.8, 0, 0],
               [0.6, 0, 0.8, 0], [0.6, 0, 0, 0.8]]


def geometry(periods):
    sites = list(product(*(range(length) for length in periods)))
    index = {site: i for i, site in enumerate(sites)}

    def translate(site, direction):
        moved = list(site)
        moved[direction] = (moved[direction] + 1) % periods[direction]
        return tuple(moved)

    return sites, index, translate


def shifts(periods, links):
    sites, index, translate = geometry(periods)
    result = []
    for direction in range(4):
        shift = np.zeros((3 * len(sites), 3 * len(sites)), float)
        for site in sites:
            left = 3 * index[site]
            right = 3 * index[translate(site, direction)]
            seam = -1 if direction == 0 and site[0] == periods[0] - 1 else 1
            shift[left:left + 3, right:right + 3] = seam * adjoint(links[site, direction])
        result.append(shift)
    return result


def wilson(periods, links, mass):
    transports = shifts(periods, links)
    color_site_count = transports[0].shape[0]
    identity = np.eye(4 * color_site_count, dtype=complex)
    wilson_term = np.zeros_like(identity)
    kinetic_term = np.zeros_like(identity)
    for direction, transport in enumerate(transports):
        wilson_term += np.kron(np.eye(color_site_count) -
                               (transport + transport.T) / 2, np.eye(4))
        kinetic_term += np.kron((transport - transport.T) / 2, GAMMA[direction])
    return mass * identity + wilson_term + kinetic_term, wilson_term, kinetic_term


def pfaffian(matrix):
    matrix = np.array(matrix, dtype=complex, copy=True)
    order = matrix.shape[0]
    assert order % 2 == 0
    value = 1.0 + 0j
    for first in range(0, order, 2):
        partner = first + 1 + int(np.argmax(np.abs(matrix[first, first + 1:])))
        if abs(matrix[first, partner]) < 1e-24:
            return 0.0 + 0j
        if partner != first + 1:
            matrix[[first + 1, partner], :] = matrix[[partner, first + 1], :]
            matrix[:, [first + 1, partner]] = matrix[:, [partner, first + 1]]
            value = -value
        pivot = matrix[first, first + 1]
        value *= pivot
        if first + 2 < order:
            upper = matrix[first, first + 2:].copy()
            lower = matrix[first + 1, first + 2:].copy()
            matrix[first + 2:, first + 2:] += (
                np.outer(lower, upper) - np.outer(upper, lower)) / pivot
    return value


def full_source_coefficient(majorana, rows, normalization):
    degree = rows.shape[0]
    if degree % 2:
        return 0j
    bordered = np.block([[majorana, rows.T],
                         [-rows, np.zeros((degree, degree), complex)]])
    return pfaffian(bordered) / normalization


def all_even_subsets(count):
    for degree in range(0, count + 1, 2):
        yield from combinations(range(count), degree)


def verify_spinors():
    record("charge_skew", CHARGE.T, -CHARGE)
    record("charge_unitary", CHARGE.conj().T @ CHARGE, np.eye(4))
    record("chirality_square", CHIRAL @ CHIRAL, np.eye(4))
    record("chirality_trace", np.trace(CHIRAL), 0)
    record("charge_chirality", CHIRAL.T @ CHARGE, CHARGE @ CHIRAL)
    for i in range(4):
        record(f"charge_gamma_{i}", CHARGE @ GAMMA[i], -GAMMA[i].T @ CHARGE)
        for j in range(4):
            record(f"clifford_{i}_{j}", GAMMA[i] @ GAMMA[j] + GAMMA[j] @ GAMMA[i],
                   2 * np.eye(4) if i == j else np.zeros((4, 4)))


def verify_center_geometry():
    periods = (2, 2, 2, 2)
    sites, _, translate = geometry(periods)
    links = {(site, direction): su2(QUATERNIONS[int(RNG.integers(len(QUATERNIONS)))])
             for site in sites for direction in range(4)}
    signs = {(site, direction): int(RNG.choice([-1, 1]))
             for site in sites for direction in range(4)}
    moved_links = {key: signs[key] * value for key, value in links.items()}
    orientations = list(combinations(range(4), 2))
    background = {(site, mu, nu): (-1 if (mu, nu) == (0, 1) and site[0] == site[1] == 0 else 1)
                  for site in sites for mu, nu in orientations}

    def coboundary(site, mu, nu):
        return (signs[site, mu] * signs[translate(site, mu), nu] *
                signs[translate(site, nu), mu] * signs[site, nu])

    moved_background = {key: value * coboundary(*key) for key, value in background.items()}

    def plaquette(configuration, site, mu, nu):
        return (configuration[site, mu] @ configuration[translate(site, mu), nu] @
                configuration[translate(site, nu), mu].conj().T @
                configuration[site, nu].conj().T)

    cube_count = 0
    for site in sites:
        for triple in combinations(range(4), 3):
            for current in (background, moved_background):
                value = 1
                for mu, nu in combinations(triple, 2):
                    other = next(direction for direction in triple if direction not in (mu, nu))
                    value *= current[site, mu, nu] * current[translate(site, other), mu, nu]
                assert value == 1
            cube_count += 1
    for site in sites:
        for mu, nu in orientations:
            record(f"center_plaquette_{site}_{mu}_{nu}",
                   background[site, mu, nu] * plaquette(links, site, mu, nu),
                   moved_background[site, mu, nu] * plaquette(moved_links, site, mu, nu))
    for last_coordinates in product(range(2), repeat=2):
        for current in (background, moved_background):
            flux = 1
            for first_coordinates in product(range(2), repeat=2):
                flux *= current[first_coordinates + last_coordinates, 0, 1]
            assert flux == -1
    first, _, _ = wilson(periods, links, -1 / 2592)
    second, _, _ = wilson(periods, moved_links, -1 / 2592)
    record("center_full_wilson_matrix", first, second)
    return {"four_dimensional_sites": len(sites), "plaquettes": len(sites) * 6,
            "cube_closure_checks": cube_count * 2, "nontrivial_flux": -1,
            "full_majorana_matrix_dimension": first.shape[0]}


def verify_axial_and_sources():
    periods = (2, 1, 1, 1)
    sites, _, _ = geometry(periods)
    links = {(site, direction): su2(QUATERNIONS[int(RNG.integers(len(QUATERNIONS)))])
             for site in sites for direction in range(4)}
    dimension = 12 * len(sites)
    charge = np.kron(np.eye(3 * len(sites)), CHARGE)
    chirality = np.kron(np.eye(3 * len(sites)), CHIRAL)
    identity = np.eye(dimension)
    normalization = pfaffian(charge)
    source_rows = (RNG.normal(size=(6, dimension)) + 1j * RNG.normal(size=(6, dimension))) / 5
    angle = 0.371
    axial = np.cos(angle) * identity + 1j * np.sin(angle) * chirality
    record("full_axial_jacobian", np.linalg.det(axial), 1)
    alpha = np.kron(np.diag(np.repeat([0.217, -0.493], 3)), np.eye(4))
    linear_change = 1j * alpha @ chirality
    record("local_axial_infinitesimal_jacobian", np.trace(linear_change), 0)
    source_count = 0
    for mass in (-1 / 2592, 0, 1 / 2592):
        operator, wilson_term, kinetic_term = wilson(periods, links, mass)
        majorana = charge @ operator
        record(f"full_majorana_skew_{mass}", majorana.T, -majorana)
        record(f"wilson_commutes_chirality_{mass}",
               wilson_term @ chirality, chirality @ wilson_term)
        record(f"kinetic_anticommutes_chirality_{mass}",
               kinetic_term @ chirality, -chirality @ kinetic_term)
        record(f"global_axial_breaking_{mass}", axial.T @ majorana @ axial - majorana,
               charge @ (mass * identity + wilson_term) @ (axial @ axial - identity))
        local_variation = (kinetic_term @ alpha - alpha @ kinetic_term +
                           wilson_term @ alpha + alpha @ wilson_term + 2 * mass * alpha)
        record(f"local_axial_breaking_{mass}",
               linear_change.T @ majorana + majorana @ linear_change,
               1j * charge @ local_variation @ chirality)
        record(f"pfaffian_determinant_{mass}", pfaffian(majorana) ** 2,
               np.linalg.det(majorana))
        scale = mass + 4
        hopping_majorana = majorana / scale
        for subset in all_even_subsets(len(source_rows)):
            selected = source_rows[list(subset), :]
            coefficient = full_source_coefficient(majorana, selected, normalization)
            rescaled = full_source_coefficient(hopping_majorana, selected, normalization)
            record(f"source_field_rescaling_{mass}_{subset}", coefficient,
                   scale ** (dimension / 2 - len(subset) / 2) * rescaled)
            transformed = full_source_coefficient(axial.T @ majorana @ axial,
                                                   selected @ axial, normalization)
            record(f"source_axial_change_{mass}_{subset}", transformed, coefficient)
            bound = (comb(dimension, len(subset)) ** 0.5 *
                     9 ** (dimension // 2 - len(subset) // 2) *
                     np.prod(np.linalg.norm(selected, axis=1)))
            assert abs(coefficient) <= bound * (1 + TOLERANCE)
            source_count += 1
    return {"full_majorana_matrix_dimension": dimension,
            "masses": [-1 / 2592, 0, 1 / 2592],
            "full_source_coefficients_checked": source_count,
            "source_degrees": [0, 2, 4, 6]}


def verify_kernel_saturation():
    periods = (2, 1, 1, 1)
    sites, _, _ = geometry(periods)
    temporal_link = su2([2 ** -0.5, 0, 0, 2 ** -0.5])
    links = {(site, direction): temporal_link if direction == 0 else IDENTITY_TWO
             for site in sites for direction in range(4)}
    operator, _, _ = wilson(periods, links, 0)
    charge = np.kron(np.eye(3 * len(sites)), CHARGE)
    majorana = charge @ operator
    _, singular_values, right_vectors = np.linalg.svd(operator)
    nullity = int(np.count_nonzero(singular_values < 1e-12))
    assert nullity == 8
    rows = right_vectors[-nullity:, :]
    normalization = pfaffian(charge)
    values = []
    for subset in all_even_subsets(nullity):
        value = full_source_coefficient(majorana, rows[list(subset), :], normalization)
        values.append((len(subset), value))
        if len(subset) < nullity:
            record(f"unsaturated_kernel_{subset}", value, 0)
    saturated = values[-1][1]
    assert abs(saturated) > 1e-6
    return {"full_majorana_matrix_dimension": operator.shape[0],
            "kernel_dimension": nullity,
            "all_even_source_coefficients": len(values),
            "saturated_coefficient_absolute_value": float(abs(saturated)),
            "largest_unsaturated_coefficient_absolute_value": float(max(
                abs(value) for degree, value in values if degree < nullity))}


def verify_symbolic_normalization():
    mass, volume = sp.symbols("mass volume", real=True, positive=True)
    hopping = 1 / (2 * (mass + 4))
    assert sp.simplify((mass + 4) * (1 - 6 * hopping) - (mass + 1)) == 0
    dimension = sp.symbols("dimension", integer=True, positive=True)
    source_degree = sp.symbols("source_degree", integer=True, nonnegative=True)
    # Scaling Pfaffian degree n/2 and each source field by s^(-1/2)
    # produces the same s^((n-r)/2) as the complementary Pfaffian minors.
    assert sp.simplify(dimension / 2 - source_degree / 2 -
                       (dimension - source_degree) / 2) == 0
    # The endpoint bound uses N >= 2 C, hence -N^5+C N^4 <= -N^5/2.
    count, constant = sp.symbols("count constant", positive=True)
    assert sp.simplify((-count ** 5 + constant * count ** 4) -
                       (-count ** 5 / 2) - count ** 4 * (constant - count / 2)) == 0
    return {"exact_symbolic_identities": 3,
            "mass_interval": "[-1/2592,1/2592]",
            "thermal_partition_lower_bound": "exp(-12 beta V) (1-1/2592)^(6V)",
            "shared_mass_sequence": "N^(-N^5)"}


def main():
    verify_spinors()
    certificate = {
        "scope": "Finite identities only; analytic thermal and mass bounds are proved in the notes.",
        "center_geometry": verify_center_geometry(),
        "axial_and_sources": verify_axial_and_sources(),
        "kernel_saturation": verify_kernel_saturation(),
        "symbolic_normalization": verify_symbolic_normalization(),
        "relative_tolerance": TOLERANCE,
        "finite_residual_checks": len(RESIDUALS),
        "maximum_scaled_residual": max(RESIDUALS.values()),
        "status": "passed"
    }
    destination = Path(__file__).with_name("axial_mass_verification.json")
    destination.write_text(json.dumps(certificate, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(certificate, indent=2))


if __name__ == "__main__":
    main()
