"""Free side-three Wilson replay and exact normalized kernel attenuation."""

from itertools import product

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ive


def attenuation(t):
    if t == 0:
        return 0.0
    return ive(3, t) / ive(1, t)


def check_link_normalization():
    for t in (0.05, 0.25, 2.0, 8.0, 40.0):
        def weight(v):
            return np.exp(t * (v - 1)) * np.sqrt(1 - v**2)

        denominator = quad(weight, -1, 1, epsabs=2e-14, epsrel=1e-12)[0]
        adjoint_trace = quad(lambda v: (4 * v**2 - 1) * weight(v) / 3,
                             -1, 1, epsabs=2e-14, epsrel=1e-12)[0]
        assert abs(adjoint_trace / denominator - attenuation(t)) < 3e-12
    print("Exact-kernel adjoint expectation verified at five concentrations.")


def scalar_schur(coarse_momentum, mass):
    """Normalized scalar trace of I-Q(D+Q^*Q)^-1Q^* in its 3^4 alias fiber."""
    count = coarse_momentum.shape[0]
    scalar = np.zeros(count)
    vector = np.zeros((count, 4))
    singular = np.zeros(count, dtype=bool)
    for alias in product(range(3), repeat=4):
        p = (coarse_momentum + 2 * np.pi * np.array(alias)) / 3
        cosine, sine = np.cos(p), np.sin(p)
        w = np.prod((1 + 2 * cosine)**2 / 9, axis=1)
        re = mass + np.sum(1 - cosine, axis=1)
        den = re**2 + np.sum(sine**2, axis=1)
        zero = den == 0
        singular |= zero & (w > 0)
        inverse = np.divide(w, den, out=np.zeros_like(w), where=~zero)
        scalar += inverse * re
        vector += inverse[:, None] * sine
    re_inverse = 1 + scalar
    out = re_inverse / (re_inverse**2 + np.sum(vector**2, axis=1))
    # At the massless identity constant mode use the pinned definition.
    out[singular] = 0
    return out


def check_free_projection():
    side = 8
    indices = np.arange(side)
    momenta = 2 * np.pi * indices / side
    length = np.minimum(indices, side - indices)
    for mu in range(4):
        axial = np.zeros((side, 4))
        axial[:, mu] = momenta
        values = scalar_schur(axial, 0.0)
        assert np.max(abs(values - (1 - np.cos(momenta)) / 3)) < 2e-14
        assert abs(np.dot(length, np.fft.ifft(values).real) + 1 / 3) < 2e-14
    grid_indices = np.array(list(product(indices, repeat=4)))
    q = momenta[grid_indices]

    def transported_scalar(mass, a):
        weights_1d = np.fft.fft(a**length).real
        weights = np.prod(weights_1d[grid_indices], axis=1)
        return np.dot(weights, scalar_schur(q, mass)) / side**4

    for kappa in (0.75, 1.25):
        for g in (0.008, 0.004):
            a = attenuation(4 * kappa / g**2)
            at_zero = transported_scalar(0.0, a)
            root = brentq(lambda m: transported_scalar(m, a), -1 / 5184, 0, xtol=2e-15)
            expected = 4 / (3 * kappa)
            assert abs(at_zero / g**2 - expected) < 3e-4
            assert abs(root / g**2 + expected) < 5e-4
            print(f"kappa={kappa:.2f}, g={g:.3f}: M(0)/g²={at_zero/g**2:.8f}, "
                  f"flat root/g²={root/g**2:.8f}, limit magnitude={expected:.8f}")


if __name__ == "__main__":
    check_link_normalization()
    check_free_projection()
