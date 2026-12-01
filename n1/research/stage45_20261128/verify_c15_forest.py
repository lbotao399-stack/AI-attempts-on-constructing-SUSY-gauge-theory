"""Exact forest certificate and thermal Bloch replay for the physical fine block."""

from fractions import Fraction
from itertools import combinations, product
from math import pi

import numpy as np


def parent(x):
    last = max(i for i, v in enumerate(x) if v)
    return x[:last] + (x[last] - 1,) + x[last + 1:]


def pivots(dimension, threshold):
    """Eliminate leaf to root in the tree Laplacian with unit root penalty."""
    vertices = tuple(product(range(3), repeat=dimension))
    root = vertices[0]
    children = {x: [] for x in vertices}
    for x in vertices[1:]:
        children[parent(x)].append(x)
    diagonal = {}
    for x in sorted(vertices, key=sum, reverse=True):
        degree_with_root_penalty = len(children[x]) + 1
        diagonal[x] = (degree_with_root_penalty - threshold
                       - sum(1 / diagonal[y] for y in children[x]))
    assert len(diagonal) == 3 ** dimension
    return diagonal[root], all(v > 0 for x, v in diagonal.items() if x != root)


def check_geometry():
    low, inner = pivots(3, Fraction(19073, 10**6))
    assert low > 0 and inner
    high, inner = pivots(3, Fraction(19074, 10**6))
    assert high < 0 and inner
    print(f"exact 27-pivot signs certify 0.019073 < tree gap < 0.019074")
    assert parent((1, 1, 0, 0)) != (0, 1, 0, 0)
    cubes = tuple(product(range(3), repeat=4))
    assert len({(parent(x), x) for x in cubes[1:]}) == 80
    plaquettes_containing_edit = 0
    for x, (mu, nu) in product(cubes, combinations(range(4), 2)):
        x_plus_mu = tuple((a + (j == mu)) % 3 for j, a in enumerate(x))
        x_plus_nu = tuple((a + (j == nu)) % 3 for j, a in enumerate(x))
        edges = ((x, mu), (x_plus_mu, nu), (x_plus_nu, mu), (x, nu))
        edits = edges.count(((0, 1, 0, 0), 0))
        assert edits <= 1
        plaquettes_containing_edit += edits
    assert plaquettes_containing_edit == 6
    assert Fraction(19, 2000) - Fraction(1, 2592) > Fraction(1, 110)
    print("80 tree edges, 6 plaquettes per edited edge, old-domain inverse norm < 110")


def gamma_matrices():
    pauli = (np.array([[0, 1], [1, 0]]),
             np.array([[0, -1j], [1j, 0]]),
             np.diag([1, -1]))
    zero = np.zeros((2, 2))
    gamma = [np.diag([1, 1, -1, -1])]
    gamma.extend(np.block([[zero, 1j*p], [-1j*p, zero]]) for p in pauli)
    return np.array(gamma)


COORDS = np.asarray(tuple(product(range(3), repeat=4)))
GAMMA = gamma_matrices()
I4 = np.eye(4)
X, Y = (0, 1, 0, 0), (1, 1, 0, 0)
EDIT_SITES = [next(i for i, x in enumerate(COORDS) if tuple(x) == target)
              for target in (X, Y)]


def derivatives():
    """First and second derivative of one charged off-forest hopping pair."""
    minus = (I4 - GAMMA[0]) / 2
    plus = (I4 + GAMMA[0]) / 2
    zero = np.zeros((4, 4))
    return (np.block([[zero, -1j*minus], [1j*plus, zero]]),
            np.block([[zero, minus], [plus, zero]]))


def fine_momenta(coarse_momentum):
    return (coarse_momentum + 2*pi*COORDS) / 3


def blocks(coarse_momentum, mass):
    """Compute the free pinned G and G^2 restricted to both edit endpoints."""
    momenta = fine_momenta(coarse_momentum)
    diagonal = mass + np.sum(1 - np.cos(momenta), axis=1)
    odd = np.sin(momenta)
    symbol_numerator = diagonal[:, None, None] * I4 - 1j*np.einsum(
        "pd,dab->pab", odd, GAMMA)
    inverse = symbol_numerator / (diagonal**2 + np.sum(odd**2, axis=1))[:, None, None]
    inverse_squared = inverse @ inverse

    fft = np.exp(1j * COORDS @ momenta.T) / 9
    work_rows = np.vstack([fft[EDIT_SITES], fft.sum(axis=0) / 9])
    raw = np.einsum("ip,pab,jp->iajb", work_rows, inverse, work_rows.conj(),
                    optimize=True).reshape(12, 12)
    raw2 = np.einsum("ip,pab,jp->iajb", work_rows, inverse_squared,
                     work_rows.conj(), optimize=True).reshape(12, 12)
    left, right = raw[:8, 8:], raw[8:, :8]
    small = np.linalg.inv(I4 + raw[8:, 8:])
    g = raw[:8, :8] - left @ small @ right
    g2 = (raw2[:8, :8] - raw2[:8, 8:] @ small @ right
          - left @ small @ raw2[8:, :8]
          + left @ small @ raw2[8:, 8:] @ small @ right)
    return g, g2


def dense_blocks(coarse_momentum, mass):
    """Independent direct 324 by 324 matrix for a single small replay."""
    mat = np.kron(np.eye(len(COORDS)), (mass+4)*I4).astype(complex)
    for i, x in enumerate(COORDS):
        for mu, k in enumerate(coarse_momentum):
            y = tuple((n + (a == mu)) % 3 for a, n in enumerate(x))
            j = next(j for j, n in enumerate(COORDS) if tuple(n) == y)
            phase = np.exp(1j*k) if x[mu] == 2 else 1
            mat[4*i:4*i+4, 4*j:4*j+4] -= (I4-GAMMA[mu])/2 * phase
            mat[4*j:4*j+4, 4*i:4*i+4] -= (I4+GAMMA[mu])/2 * phase.conjugate()
    mat += np.kron(np.ones((81, 81))/81, I4)
    basis = np.eye(len(mat))[:, [4*i+j for i in EDIT_SITES for j in range(4)]]
    inverse = np.linalg.inv(mat)
    return basis.T @ inverse @ basis, basis.T @ inverse @ inverse @ basis


def coefficient(side, mass):
    d1, d2 = derivatives()
    total = 0.0
    for j in product(range(side), repeat=4):
        k = 2*pi*(np.asarray(j)+[.5, 0, 0, 0])/side
        g, g2 = blocks(k, mass)
        # The two charged colors yield the same second derivative. This
        # factor two cancels the Taylor factorial in the full coefficient.
        term = 2*np.trace(g2 @ d1 @ g @ d1) - np.trace(g2 @ d2)
        assert abs(term.imag) < 5e-11
        total += term.real
    return total / side**4


def main():
    check_geometry()
    sample = np.array([pi/3, pi/5, -pi/7, pi/11])
    np.testing.assert_allclose(blocks(sample, 0), dense_blocks(sample, 0),
                               atol=2e-12, rtol=2e-12)
    np.testing.assert_allclose(10000**3*coefficient(1, 10000), 8/81,
                               rtol=.05, atol=0)
    for side in (1, 2, 3, 4, 6):
        alpha = coefficient(side, 0)
        assert alpha != 0
        print(f"thermal N={3*side:2d}, scalar-source angle coefficient at m=0: {alpha:.12f}")


if __name__ == "__main__":
    main()
