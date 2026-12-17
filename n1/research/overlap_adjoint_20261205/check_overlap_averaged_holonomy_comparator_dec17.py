#!/usr/bin/env python3
"""Finite checks for the averaged-holonomy comparator correction."""

import itertools

import numpy as np


SIGMA = (
    np.array([[0.0, 1.0], [1.0, 0.0]], complex),
    np.array([[0.0, -1j], [1j, 0.0]], complex),
    np.array([[1.0, 0.0], [0.0, -1.0]], complex),
)
I2 = np.eye(2, dtype=complex)
EXTENT = 4
SITES = tuple(itertools.product(range(EXTENT), repeat=4))


def su2_exp(vector: np.ndarray) -> np.ndarray:
    radius = float(np.linalg.norm(vector))
    if radius == 0.0:
        return I2.copy()
    generator = sum(vector[index] * SIGMA[index] for index in range(3))
    return np.cos(radius) * I2 + 1j * np.sin(radius) * generator / radius


THETA = np.array((0.41, 0.67, 0.93, 1.19))
BACKGROUND = {
    (site, direction): su2_exp(
        np.array((0.0, 0.0, THETA[direction] / EXTENT))
    )
    for site in SITES
    for direction in range(4)
}


def shift_site(site: tuple[int, ...], direction: int, amount: int = 1):
    result = list(site)
    result[direction] = (result[direction] + amount) % EXTENT
    return tuple(result)


def polyakov(links, site, direction):
    result = I2.copy()
    current = site
    for _ in range(EXTENT):
        result = result @ links[(current, direction)]
        current = shift_site(current, direction)
    return result


def invariants(links):
    answer = []
    for direction in range(4):
        value = sum(
            0.5 * np.trace(polyakov(links, site, direction)).real
            for site in SITES
        ) / len(SITES)
        answer.append(value)
    return np.array(answer)


def translate(links, direction, amount=1):
    return {
        (site, mu): links[(shift_site(site, direction, -amount), mu)]
        for site in SITES
        for mu in range(4)
    }


def gauge_transform(links, gauges):
    return {
        (site, direction): (
            gauges[site]
            @ links[(site, direction)]
            @ gauges[shift_site(site, direction)].conj().T
        )
        for site in SITES
        for direction in range(4)
    }


def perturb(amplitudes, epsilon):
    return {
        key: su2_exp(epsilon * amplitudes[key]) @ BACKGROUND[key]
        for key in BACKGROUND
    }


def angle_derivative(amplitudes, epsilon=2.0e-5):
    plus = np.arccos(np.clip(invariants(perturb(amplitudes, epsilon)), -1.0, 1.0))
    minus = np.arccos(np.clip(invariants(perturb(amplitudes, -epsilon)), -1.0, 1.0))
    return (plus - minus) / (2.0 * epsilon)


def constant_neutral(direction, strength):
    return {
        key: np.array((0.0, 0.0, strength if key[1] == direction else 0.0))
        for key in BACKGROUND
    }


def transverse_mode(link_direction, momentum_direction, colour):
    return {
        key: (
            np.eye(3)[colour]
            * np.cos(2.0 * np.pi * key[0][momentum_direction] / EXTENT + 0.31)
            if key[1] == link_direction
            else np.zeros(3)
        )
        for key in BACKGROUND
    }


def main():
    base = invariants(BACKGROUND)
    assert np.max(np.abs(base - np.cos(THETA))) < 1.0e-14

    rng = np.random.default_rng(20261217)
    random_links = {
        key: su2_exp(0.12 * rng.normal(size=3)) @ BACKGROUND[key]
        for key in BACKGROUND
    }
    random_base = invariants(random_links)
    for direction in range(4):
        moved = invariants(translate(random_links, direction))
        assert np.max(np.abs(moved - random_base)) < 2.0e-14

    gauges = {site: su2_exp(0.2 * rng.normal(size=3)) for site in SITES}
    gauged = invariants(gauge_transform(random_links, gauges))
    assert np.max(np.abs(gauged - random_base)) < 2.0e-14

    for direction in range(4):
        strength = 0.17 + 0.03 * direction
        derivative = angle_derivative(constant_neutral(direction, strength))
        expected = np.zeros(4)
        expected[direction] = EXTENT * strength
        assert np.max(np.abs(derivative - expected)) < 2.0e-9

    neutral = angle_derivative(transverse_mode(0, 1, 2))
    charged_x = angle_derivative(transverse_mode(0, 1, 0))
    charged_y = angle_derivative(transverse_mode(2, 3, 1))
    assert np.max(np.abs(neutral)) < 2.0e-9
    assert np.max(np.abs(charged_x)) < 2.0e-9
    assert np.max(np.abs(charged_y)) < 2.0e-9

    print(
        "averaged-holonomy comparator checks: PASS; exact gauge/translation "
        "invariance, constant neutral extraction, nonzero-momentum and "
        "charged first-order cancellation verified"
    )


if __name__ == "__main__":
    main()
