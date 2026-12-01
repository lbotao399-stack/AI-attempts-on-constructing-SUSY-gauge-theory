"""Replay the Chebyshev contact removal on antiperiodic Wilson blocks."""

import numpy as np

from verify_shifted_ward_obstruction import (
    COLOR_ID, GAMMA, SPIN_ID, adjoint_rotation, wilson_block,
)


def temporal_shift(period, rotations):
    shift = np.zeros((3 * period, 3 * period))
    for time, rotation in enumerate(rotations):
        here = slice(3 * time, 3 * (time + 1))
        following = (time + 1) % period
        there = slice(3 * following, 3 * (following + 1))
        shift[here, there] = (-1 if following == 0 else 1) * rotation
    return shift


def compact_wilson_block(period, mass):
    """Spatial zero-momentum sector of spatially constant links on each slice."""
    rng = np.random.default_rng(24413)
    rotations = [
        [adjoint_rotation((axis + time) % 3, rng.uniform(-0.6, 0.6))
         for axis in range(4)]
        for time in range(period)
    ]
    shift = temporal_shift(period, [link[0] for link in rotations])
    temporal_hop = (
        np.kron(shift, (SPIN_ID - GAMMA[0]) / 2)
        + np.kron(shift.transpose(), (SPIN_ID + GAMMA[0]) / 2)
    )
    wilson = -temporal_hop
    for time, links in enumerate(rotations):
        local = wilson_block(mass, (0, 0, 0, 0), [COLOR_ID, *links[1:]])
        block = slice(12 * time, 12 * (time + 1))
        wilson[block, block] += local + np.eye(12)
    gamma5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]
    hermitian = np.kron(np.eye(3 * period), gamma5) @ wilson
    np.testing.assert_allclose(hermitian, hermitian.conjugate().transpose(), atol=1e-14)
    return hermitian


def chebyshev_filter(points, degree, width, norm_bound):
    x = (
        (norm_bound**2 + width**2 - 2 * points**2)
        / (norm_bound**2 - width**2)
    )
    scale = np.cosh(2 * degree * np.arctanh(width / norm_bound))
    values = np.empty_like(points)
    high = np.abs(points) >= width
    values[high] = np.cos(degree * np.arccos(np.clip(x[high], -1, 1))) / scale
    low_parameter = 2 * np.arcsinh(
        np.sqrt((width**2 - points[~high]**2) / (norm_bound**2 - width**2))
    )
    values[~high] = np.cosh(degree * low_parameter) / scale
    return values


def verify_wilson_contact(period, width, norm_bound):
    distance = period // 3 - 1
    degree = distance // 2
    h = compact_wilson_block(period, -0.6514025 / np.log(period))
    values, vectors = np.linalg.eigh(h)
    assert np.max(np.abs(values)) < norm_bound
    assert np.min(np.abs(values)) > 1e-12
    q = chebyshev_filter(values, degree, width, norm_bound)
    high = np.abs(values) >= width
    high_bound = 2 * np.exp(-2 * degree * width / norm_bound) / width
    assert np.max(np.abs(q[high] / values[high])) <= high_bound
    contact = (vectors * ((1 - q) / values)) @ vectors.conjugate().transpose()
    direct = (vectors / values) @ vectors.conjugate().transpose()
    filtered = (vectors * (q / values)) @ vectors.conjugate().transpose()
    endpoint_errors = []
    for time in (distance, distance + 1, distance + 2):
        endpoint = slice(12 * time, 12 * (time + 1))
        endpoint_errors.append(np.linalg.norm(contact[endpoint, :12]))
        np.testing.assert_allclose(contact[endpoint, :12], 0, atol=2e-13)
        np.testing.assert_allclose(
            direct[endpoint, :12], filtered[endpoint, :12], atol=2e-13, rtol=2e-12
        )
    print(f"N={period}, deg q={2 * degree}, max separated contact="
          f"{max(endpoint_errors):.3e}")


def verify_zero_minor_and_low_weight(norm_bound):
    # A skew operator with two exact zero modes and a nonzero two-coordinate minor.
    h = np.diag([0.0, 0.0, 2.0, 2.0])
    pairing = np.kron(np.eye(2), np.array([[0, 1], [-1, 0]]))
    pf_minor = np.zeros_like(h)
    pf_minor[:2, :2] = -2 * pairing[:2, :2]
    l_matrix = pf_minor @ pairing
    np.testing.assert_array_equal(l_matrix @ h, np.zeros_like(h))
    q = chebyshev_filter(np.diag(h), 5, 0.4, norm_bound)
    np.testing.assert_allclose(l_matrix * q, l_matrix, atol=2e-15)

    for period in (27**2, 27**3, 27**4):
        degree = (period // 3 - 1) // 2
        width = np.log(period)**2 / period
        small = np.array([0.0, 1.0, 2.0]) / period
        q = chebyshev_filter(small, degree, width, norm_bound)
        np.testing.assert_allclose(q[0], 1, atol=2e-10)
        error = np.max(np.abs(1 - q))
        assert error <= 3 * degree * max(small)**2 / (norm_bound * width)
        print(f"N={period}, max |1-q| on three thermal modes={error:.3e}")


if __name__ == "__main__":
    for period in (27, 36, 45):
        verify_wilson_contact(period, width=0.35, norm_bound=9)
    verify_zero_minor_and_low_weight(norm_bound=9)
