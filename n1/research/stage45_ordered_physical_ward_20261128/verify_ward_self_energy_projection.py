import numpy as np


def clifford():
    zero = np.zeros((2, 2))
    pauli = (
        np.array([[0, 1], [1, 0]]),
        np.array([[0, -1j], [1j, 0]]),
        np.diag([1, -1]),
    )
    return np.array([np.diag([1, 1, -1, -1]), *(
        np.block([[zero, -1j * s], [1j * s, zero]]) for s in pauli
    )])


GAMMA = clifford()
IDENTITY = np.eye(4)


def gauge_modes(period):
    axes = 2 * np.pi * np.fft.fftfreq(period)
    q = np.stack(np.meshgrid(axes, axes, axes, axes, indexing="ij"), axis=-1)
    q = q.reshape(-1, 4)[1:]
    hat = 2 * np.sin(q / 2)
    q2 = np.sum(hat**2, axis=1)
    covariance = (
        np.eye(4)[None, :, :] - hat[:, :, None] * hat[:, None, :] / q2[:, None, None]
    ) / q2[:, None, None]
    return q, covariance / period**4


def free_inverse(p, mass):
    sine = np.sin(p)
    wilson = mass + np.sum(1 - np.cos(p), axis=-1)
    numerator = wilson[..., None, None] * IDENTITY
    numerator = numerator - 1j * np.einsum("...i,iab->...ab", sine, GAMMA)
    denominator = wilson**2 + np.sum(sine**2, axis=-1)
    return numerator / denominator[..., None, None]


def self_energy(p, mass, q, covariance):
    tad_diagonal = np.diag(covariance.sum(axis=0))
    tadpole = sum(
        tad_diagonal[mu] * (
            np.cos(p[mu]) * IDENTITY - 1j * np.sin(p[mu]) * GAMMA[mu]
        ) for mu in range(4)
    )
    half_angle = p + q / 2
    vertices = (
        -1j * np.sin(half_angle)[:, :, None, None] * IDENTITY
        + np.cos(half_angle)[:, :, None, None] * GAMMA[None, :, :, :]
    )
    propagator = free_inverse(p + q, mass)
    exchange = np.zeros((4, 4), dtype=complex)
    for mu in range(4):
        first = vertices[:, mu] @ propagator
        for nu in range(4):
            exchange += np.einsum(
                "q,qij->ij", covariance[:, mu, nu], first @ vertices[:, nu]
            )
    return tadpole + 2 * exchange


def temporal_variations(period):
    q, covariance = gauge_modes(period)
    mass = -1.2 / period
    angles = (2 * np.pi * np.arange(period) + np.pi) / period
    momenta = np.column_stack((angles, np.zeros((period, 3))))
    sigma = np.array([self_energy(p, mass, q, covariance) for p in momenta])
    first = np.roll(sigma, -1, axis=0) - sigma
    second = np.roll(first, -1, axis=0) - first
    constant = 0.6514025 * IDENTITY
    G = free_inverse(momenta, mass)
    residual = G @ (sigma - constant) @ G
    differentiated = 1j * np.sin(angles)[:, None, None] * residual
    t = period // 3
    phase = np.exp(1j * angles * t)
    factor = np.exp(-2j * np.pi * t / period) - 1
    direct = np.einsum("p,pij->ij", phase, residual) / period
    residual_difference = np.roll(residual, -1, axis=0) - residual
    transferred = np.einsum("p,pij->ij", phase, residual_difference) / (period * factor)
    np.testing.assert_allclose(direct, transferred, rtol=2e-12, atol=1e-12)
    direct_derivative = np.einsum("p,pij->ij", phase, differentiated) / period
    derivative_difference = (
        np.roll(differentiated, -2, axis=0) - 2 * np.roll(differentiated, -1, axis=0)
        + differentiated
    )
    transferred_derivative = np.einsum(
        "p,pij->ij", phase, derivative_difference
    ) / (period * factor**2)
    np.testing.assert_allclose(
        direct_derivative, transferred_derivative, rtol=2e-12, atol=1e-12
    )
    scalar = np.trace(sigma[0]).real / 4
    max_first = np.max(np.linalg.norm(first, axis=(1, 2)))
    max_second = np.max(np.linalg.norm(second, axis=(1, 2)))
    print(
        f"N={period:2}, Sigma scalar at lowest AP momentum={scalar:.9f}, "
        f"N*max second difference={period * max_second:.6f}, "
        f"rescaled first={period * max_first / (1 + np.log(period)):.6f}, "
        f"mixed-time residual={np.linalg.norm(direct):.6f}, "
        f"N*central difference={period * np.linalg.norm(direct_derivative):.6f}"
    )


if __name__ == "__main__":
    for n in (6, 9, 12):
        temporal_variations(n)
    print("Exact Wilson exchange and tadpole contraction and AP summations by parts replayed.")
