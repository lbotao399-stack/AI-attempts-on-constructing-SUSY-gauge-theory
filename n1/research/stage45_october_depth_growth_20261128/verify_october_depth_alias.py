"""Check the exact cell-average inverse and scale-uniform alias bounds."""

from itertools import product

import numpy as np


def clifford():
    zero = np.zeros((2, 2))
    pauli = [
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    ]
    return np.array([
        np.diag([1, 1, -1, -1]),
        *(np.block([[zero, -1j * matrix], [1j * matrix, zero]]) for matrix in pauli),
    ])


GAMMA = clifford()
SPIN = np.eye(4)
GAMMA5 = GAMMA[0] @ GAMMA[1] @ GAMMA[2] @ GAMMA[3]


def aliases(side, momentum):
    labels = np.arange(-(side // 2), side // 2 + 1)
    coordinates = [(value + 2 * np.pi * labels) / side for value in momentum]
    fine = np.stack(np.meshgrid(*coordinates, indexing="ij"), axis=-1).reshape(-1, 4)
    # Fourier coefficient of the exact normalized cube average on each alias.
    weight = np.abs(np.sinc(side * fine / (2 * np.pi))
                    / np.sinc(fine / (2 * np.pi)))**2
    return fine, np.prod(weight, axis=1)


def free_alias(side, momentum):
    fine, weight = aliases(side, momentum)
    sine = np.sin(fine)
    hat_squared = np.sum((2 * np.sin(fine / 2))**2, axis=1)
    wilson = hat_squared / 2
    denominator = wilson**2 + np.sum(sine**2, axis=1)
    sigma = np.sum(weight * wilson / denominator)
    b = np.sum(weight[:, None] * sine / denominator[:, None], axis=0)
    return sigma, b, weight, hat_squared


def verify_uniform_alias_bounds():
    rng = np.random.default_rng(4954)
    momenta = [
        np.array([1.0, 0.0, 0.0, 0.0]),
        np.array([1e-5, -2e-5, 0.0, 3e-5]),
        np.array([np.pi - 1e-5, -np.pi + 1e-4, 0.0, -1e-5]),
        np.array([np.pi / 3] * 4),
        *(rng.uniform(-np.pi, np.pi, size=4) for _ in range(5)),
    ]
    for side in (3, 9, 27):
        ratio = []
        for momentum in momenta:
            sigma, b, weight, hat_squared = free_alias(side, momentum)
            np.testing.assert_allclose(weight.sum(), 1, atol=3e-15)
            assert 0 <= sigma <= 0.5 + 5e-15
            r = np.linalg.norm(momentum)
            with_coord = np.abs(momentum)
            lower = side * with_coord * (np.pi - with_coord) / r**2
            active = lower > 0
            assert np.all(np.sign(b[active]) == np.sign(momentum[active]))
            ratio.extend(np.abs(b[active] / lower[active]))
            assert np.sum(1 / hat_squared) / side**4 <= 4 * (1 + 1 / r**2)
            assert np.sum(weight / hat_squared**2) / side**4 <= 10 / r**4
        smallest = min(ratio)
        assert smallest >= 1 / 500
        print(f"L={side:2d}, smallest tested coordinate lower-bound ratio={smallest:.5g}")


def verify_woodbury(side, momentum):
    fine, weight = aliases(side, momentum)
    d = (
        np.sum(1 - np.cos(fine), axis=1)[:, None, None] * SPIN
        + 1j * np.einsum("pi,iab->pab", np.sin(fine), GAMMA)
    )
    shape = len(fine) * len(SPIN)
    d_full = np.zeros((shape, shape), dtype=complex)
    # The cell coefficient may carry an alias phase. A unitary diagonal change
    # on the alias basis makes all coefficients sqrt(weight) and preserves D.
    q = np.kron(np.sqrt(weight)[None, :], SPIN)
    for idx, block in enumerate(d):
        segment = slice(4 * idx, 4 * (idx + 1))
        d_full[segment, segment] = block
    g0 = np.linalg.inv(d_full)
    sigma, b, _, _ = free_alias(side, momentum)
    np.testing.assert_allclose(
        q @ g0 @ q.conjugate().T,
        sigma * SPIN - 1j * np.einsum("i,iab->ab", b, GAMMA), atol=2e-14
    )
    for strength in (0.02, 0.4, 5.0):
        effective = np.linalg.inv(SPIN / strength + q @ g0 @ q.conjugate().T)
        exact = np.linalg.inv(d_full + strength * q.conjugate().T @ q)
        formula = g0 - g0 @ q.conjugate().T @ effective @ q @ g0
        np.testing.assert_allclose(formula, exact, atol=3e-14)
        np.testing.assert_allclose(
            np.linalg.norm(effective, ord=2),
            1 / np.sqrt(np.sum(b**2) + (1 / strength + sigma)**2),
            rtol=3e-14,
        )
    print(f"L={side}, checked positive-strength Woodbury identity against direct inverse")


def verify_spin_parity(side, momentum):
    rng = np.random.default_rng(892)
    fine, weight = aliases(side, momentum)
    gauge = rng.normal(size=fine.shape)
    hat = 2 * np.sin(fine / 2)
    gauge -= (
        np.sum(gauge * hat, axis=1) / np.sum(hat**2, axis=1)
    )[:, None] * hat
    np.testing.assert_allclose(np.sum(gauge * hat, axis=1), 0, atol=5e-15)
    vertex = np.einsum("pi,iab->pab", np.cos(fine / 2) * gauge, GAMMA)
    np.testing.assert_allclose(GAMMA5 @ vertex @ GAMMA5, -vertex, atol=2e-15)
    w = np.sum(1 - np.cos(fine), axis=1)
    sine = np.sin(fine)
    denominator = w**2 + np.sum(sine**2, axis=1)
    free_even = w[:, None, None] * SPIN / denominator[:, None, None]
    free_odd = -1j * np.einsum("pi,iab->pab", sine, GAMMA) / denominator[:, None, None]
    effective_row = np.sqrt(weight)
    even = np.einsum("p,pab->ab", effective_row, free_odd @ vertex) + 0.5 * SPIN
    odd = np.einsum("p,pab->ab", effective_row, free_even @ vertex)
    np.testing.assert_allclose(GAMMA5 @ even @ GAMMA5, even, atol=1e-14)
    np.testing.assert_allclose(GAMMA5 @ odd @ GAMMA5, -odd, atol=1e-14)
    sigma, b, _, _ = free_alias(side, momentum)
    a_inverse = 7.0
    pin_denominator = (a_inverse + sigma)**2 + b @ b
    pin_even = (a_inverse + sigma) * SPIN / pin_denominator
    pin_odd = 1j * np.einsum("i,iab->ab", b, GAMMA) / pin_denominator
    correction = np.trace((even - odd).conj().T @ (pin_even + pin_odd) @ (even + odd))
    parity_terms = np.trace(
        even.conj().T @ pin_even @ even - odd.conj().T @ pin_even @ odd
        + even.conj().T @ pin_odd @ odd - odd.conj().T @ pin_odd @ even
    )
    np.testing.assert_allclose(correction, parity_terms, atol=2e-14)
    print(f"L={side}, checked the spin-trace parity cancellation")


if __name__ == "__main__":
    verify_uniform_alias_bounds()
    for point in product((0.11, 1.32), repeat=2):
        verify_woodbury(3, np.array([*point, -0.51, 1.23]))
    verify_spin_parity(9, np.array([0.11, 1.32, -0.51, 1.23]))
