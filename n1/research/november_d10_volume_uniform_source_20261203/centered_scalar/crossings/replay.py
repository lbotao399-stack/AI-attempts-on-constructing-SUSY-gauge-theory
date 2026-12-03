"""Free identity AP scalar propagation and flat SU(2) holonomy obstruction."""

import itertools
import math

import numpy as np
import sympy as sp


def repr_gamma():
    identity = np.eye(2)
    zero = np.zeros((2, 2))
    sigma = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
    return [np.block([[identity, zero], [zero, -identity]])] + [np.block([[zero, s], [s, zero]]) for s in sigma]


def compare_propagators():
    gamma = repr_gamma()
    identity = np.eye(4)
    max_error = 0.0
    n = 8
    for k in itertools.product(range(4), repeat=3):
        p = 2 * np.pi * np.array(k) / 4
        spatial_sine = sum(np.sin(q) * g for q, g in zip(p, gamma[1:]))
        w = np.sum(1 - np.cos(p))
        for m in [-1 / 2592, 0, 1 / 2592]:
            b = 1 + m + w
            energy = 2 * np.arcsinh(np.hypot(b - 1, np.linalg.norm(np.sin(p))) / (2 * np.sqrt(b)))
            assert energy >= np.linalg.norm(np.angle(np.exp(1j * p))) / 12 - 1e-14
            ap_modes = (2 * np.arange(n) + 1) * np.pi / n
            Dinv = [np.linalg.inv((b - np.cos(q)) * identity + 1j * (spatial_sine + np.sin(q) * gamma[0])) for q in ap_modes]
            for d in range(1, n):
                direct = sum(np.exp(1j * q * d) * v for q, v in zip(ap_modes, Dinv)) / n
                if energy < 1e-14:
                    images = gamma[0] / 2
                else:
                    residue = ((b - np.cosh(energy)) * identity - 1j * spatial_sine) / np.sinh(energy)
                    plus = (residue + gamma[0]) / (2 * b)
                    minus = (residue - gamma[0]) / (2 * b)
                    assert max(np.linalg.norm(plus, 2), np.linalg.norm(minus, 2)) <= 1 / b + 3e-12
                    images = (np.exp(-d * energy) * plus - np.exp(-(n - d) * energy) * minus) / (1 + np.exp(-n * energy))
                max_error = max(max_error, np.linalg.norm(direct - images, 2))
                assert np.linalg.norm(images, 2) <= 2 / b * np.exp(-min(d, n - d) * energy) + 1e-13
    assert max_error < 3e-12
    print(f"AP Matsubara vs residue, 64 momenta × 3 cap masses × 7 lags: max norm error {max_error:.2e}")


def check_toron_pole():
    b = sp.symbols('b')
    # Ns=2, Nt=4, d=2, unit source at the spatial origin.  For gamma eigenvalues
    # +/-1 the exact temporal inverse is the geometric series for B-U^*/B-U.
    Ns, Nt = 2, 4
    volume = Ns ** 3
    F = sum(sp.binomial(3, j) * (1 + 2 * j) / ((1 + 2 * j) ** Nt - b) for j in range(4)) / volume
    residue = sp.limit((1 - b) * F, b, 1)
    # The neutral color has phase -1. Charged colors provide b and b^{-1},
    # each twice after grouping gamma0 multiplicity and the Majorana -1/2.
    pole_part = -2 * ((1 - b) ** 2 * b * F ** 2 + (1 - b) ** 2 / b * F.subs(b, 1 / b) ** 2)
    coefficient = -sp.limit(pole_part, b, 1)
    assert residue == sp.Rational(1, volume)
    assert coefficient == sp.Rational(4, volume ** 2)
    # Independently invert all temporal matrices and verify the full mixed
    # coefficient at a rational unit phase. The Majorana spin trace is exact.
    b0 = sp.Rational(3, 5) + sp.Rational(4, 5) * sp.I
    def propagated(phase):
        u = sp.zeros(Nt)
        for t in range(Nt - 1):
            u[t, t + 1] = 1
        u[Nt - 1, 0] = phase
        return sum((sp.binomial(3, j) * ((1 + 2 * j) * sp.eye(Nt) - u).inv() for j in range(4)), sp.zeros(Nt)) / volume
    wick = 0
    for phase in [-1, b0, sp.conjugate(b0)]:
        for chirality in [phase, sp.conjugate(phase)]:
            kernel = propagated(chirality)
            wick -= kernel[0, 2] * kernel[2, 0]
    predicted = 2 * F.subs(b, -1) ** 2 - 2 * sum(p * F.subs(b, p) ** 2 for p in [b0, sp.conjugate(b0)])
    assert sp.simplify(wick - predicted) == 0
    print(f"Exact 2³ × 4 two-cut mixed Majorana coefficient: direct temporal inversion agrees; lim ε² C₂(δ₀)={coefficient}")


if __name__ == '__main__':
    compare_propagators()
    check_toron_pole()
