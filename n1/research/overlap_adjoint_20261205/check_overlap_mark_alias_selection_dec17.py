#!/usr/bin/env python3
"""Finite checks for overlap_mark_alias_selection_dec17.md.

These are exact symmetry/finite-matrix diagnostics. They do not sample the
interacting gauge law or bound the surviving alias coefficients.
"""

import itertools

import numpy as np


def check_four_dimensional_alias_support() -> None:
    extent = 12
    block = 3
    rng = np.random.default_rng(20261217)
    cell = rng.normal(size=(block,) * 4)
    weights = np.tile(cell, (extent // block,) * 4)
    transform = np.fft.fftn(weights)
    allowed = {0, extent // block, 2 * extent // block}
    largest_forbidden = 0.0
    smallest_allowed = np.inf
    for momentum in itertools.product(range(extent), repeat=4):
        value = abs(transform[momentum])
        if all(component in allowed for component in momentum):
            if value > 1.0e-9:
                smallest_allowed = min(smallest_allowed, value)
        else:
            largest_forbidden = max(largest_forbidden, value)
    assert largest_forbidden < 2.0e-10
    assert np.isfinite(smallest_allowed)

    # Removing the constant toron coefficient deletes precisely p=0 while
    # leaving nonzero block aliases available.
    centered = weights - np.mean(weights)
    centered_transform = np.fft.fftn(centered)
    assert abs(centered_transform[(0, 0, 0, 0)]) < 2.0e-10
    nonzero_alias = max(
        abs(centered_transform[momentum])
        for momentum in itertools.product(allowed, repeat=4)
        if momentum != (0, 0, 0, 0)
    )
    assert nonzero_alias > 1.0


def rotation_z(angle: float) -> np.ndarray:
    return np.array(
        [
            [np.cos(angle), -np.sin(angle), 0.0],
            [np.sin(angle), np.cos(angle), 0.0],
            [0.0, 0.0, 1.0],
        ]
    )


def check_stabilizer_selection() -> None:
    vector = np.array((0.7, -1.3, 0.4))
    cartan_average = sum(
        rotation_z(k * np.pi / 2.0) @ vector for k in range(4)
    ) / 4.0
    assert np.linalg.norm(cartan_average[:2]) < 2.0e-15
    assert abs(cartan_average[2] - vector[2]) < 2.0e-15

    rotations = (
        np.eye(3),
        np.diag((1.0, -1.0, -1.0)),
        np.diag((-1.0, 1.0, -1.0)),
        np.diag((-1.0, -1.0, 1.0)),
    )
    central_average = sum(rotation @ vector for rotation in rotations) / 4.0
    assert np.linalg.norm(central_average) < 2.0e-15


def check_longitudinal_ward_contraction() -> None:
    momentum = np.array((0.0, 2.0 * np.pi / 3.0, 4.0 * np.pi / 3.0, 0.0))
    gradient = np.exp(1j * momentum) - 1.0
    rng = np.random.default_rng(17012026)
    response = rng.normal(size=4) + 1j * rng.normal(size=4)
    pivot = int(np.argmax(np.abs(gradient)))
    other = sum(
        np.conj(response[direction]) * gradient[direction]
        for direction in range(4)
        if direction != pivot
    )
    response[pivot] = np.conj(-other / gradient[pivot])
    contraction = np.vdot(response, gradient)
    assert abs(contraction) < 2.0e-14


def random_unitary(rng: np.random.Generator, size: int) -> np.ndarray:
    matrix = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    unitary, triangular = np.linalg.qr(matrix)
    phases = np.diag(triangular)
    phases = np.where(abs(phases) > 0.0, phases / abs(phases), 1.0)
    return unitary @ np.diag(np.conj(phases))


def terminal_mark(matrix: np.ndarray) -> float:
    size = matrix.shape[0]
    return float(np.trace(np.eye(size) - (matrix + matrix.conj().T) / 2.0).real / 4.0)


def check_terminal_circle_conjugacy() -> None:
    rng = np.random.default_rng(20261712)
    size = 12
    hermitian = rng.normal(size=(size, size)) + 1j * rng.normal(size=(size, size))
    hermitian = (hermitian + hermitian.conj().T) / 2.0
    circle = np.linalg.inv(np.eye(size) + 1j * hermitian)
    assert np.linalg.norm(
        (circle + circle.conj().T) / 2.0 - circle @ circle.conj().T
    ) < 2.0e-13

    unitary = random_unitary(rng, size)
    conjugate = unitary @ circle @ unitary.conj().T
    assert abs(terminal_mark(circle) - terminal_mark(conjugate)) < 2.0e-13

    # Kernel blocks are finite in the bounded mark and remain conjugacy
    # invariant; no inverse moment is used by this check.
    reduced_hermitian = rng.normal(size=(8, 8)) + 1j * rng.normal(size=(8, 8))
    reduced_hermitian = (reduced_hermitian + reduced_hermitian.conj().T) / 2.0
    reduced_circle = np.linalg.inv(np.eye(8) + 1j * reduced_hermitian)
    kernel_circle = np.zeros((size, size), complex)
    kernel_circle[4:, 4:] = reduced_circle
    assert np.linalg.norm(
        (kernel_circle + kernel_circle.conj().T) / 2.0
        - kernel_circle @ kernel_circle.conj().T
    ) < 2.0e-13
    kernel_conjugate = unitary @ kernel_circle @ unitary.conj().T
    assert 0.0 <= terminal_mark(kernel_circle) <= size / 4.0
    assert abs(
        terminal_mark(kernel_circle) - terminal_mark(kernel_conjugate)
    ) < 2.0e-13


def main() -> None:
    check_four_dimensional_alias_support()
    check_stabilizer_selection()
    check_longitudinal_ward_contraction()
    check_terminal_circle_conjugacy()
    print(
        "bounded-mark alias selection checks: PASS; "
        "4D support, toron subtraction, colour stabilizers, "
        "Ward contraction, and circle conjugacy verified"
    )


if __name__ == "__main__":
    main()
