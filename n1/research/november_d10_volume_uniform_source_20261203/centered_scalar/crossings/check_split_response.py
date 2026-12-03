"""Exact finite checks for disconnected conditional mass-source poles."""

from fractions import Fraction as F

import sympy as sp


def spin_matrix(scalar_masses, cosine, sine):
    """Reduced Wilson stencil with periodic spinors after the charged AP phase."""
    side = len(scalar_masses)
    D = sp.zeros(2 * side)
    for t, mass in enumerate(scalar_masses):
        a = mass + 1 - cosine[t]
        D[2 * t, 2 * t] += a
        D[2 * t + 1, 2 * t + 1] += a
        D[2 * t, 2 * t + 1] += sine[t]
        D[2 * t + 1, 2 * t] -= sine[t]
        D[2 * t, 2 * ((t - 1) % side)] -= 1
        D[2 * t + 1, 2 * ((t + 1) % side) + 1] -= 1
    return D


def slice_derivative(matrix, t):
    # A scalar mass changes both diagonal spin entries. Jacobi by cofactors
    # applies also when the unperturbed matrix is singular.
    return sum(matrix.minor_submatrix(i, i).det(method='domain-ge') for i in [2 * t, 2 * t + 1])


def verify_cyclic_formula():
    q, Y, z = sp.symbols('q Y z', nonzero=True)
    X = (1 - q**2) / Y
    M = sp.Matrix([[X / z, q / z], [-q * z, Y * z]])
    characteristic = (sp.eye(2) - M).det()
    assert sp.factor(characteristic - (q**2 - (Y * z - 1)**2) / (Y * z)) == 0
    for sigma in [-1, 1]:
        root = (1 + sigma * q) / Y
        assert sp.factor(characteristic.subs(z, root)) == 0
        assert sp.factor((z * sp.diff(characteristic, z)).subs(z, root)) == -2 * sigma * q
    print('Both homogeneous split root branches: exact d/d(log z) det(I−M) = −2σq.')


def verify_direct_cofactors(side, sigma):
    # One free layer is chosen independently to hit a rational root; the
    # symbolic identity above and upstream root brackets cover homogeneous u.
    h = F(1, 32)
    cos_eta = (1 - h**2) / (1 + h**2)
    sin_eta = 2 * h / (1 + h**2)
    u = F(1001, 1000)
    a = u + 1 - cos_eta
    A, B, C = 1 / a, -sin_eta / a, a + sin_eta**2 / a
    Y, q = C**2 - B**2, B * (A - C)
    assert q != 0
    z_root = (1 + sigma * q) / Y
    masses = [u] * side
    masses[-1] = z_root / u**(side - 3)
    cosines = [cos_eta, cos_eta] + [F(1)] * (side - 2)
    sines = [sin_eta, -sin_eta] + [F(0)] * (side - 2)
    D = spin_matrix(masses, cosines, sines)
    assert D.det(method='domain-ge') == 0
    pivot_product = a**2 * z_root
    derivatives = [slice_derivative(D, t) for t in range(2, side)]
    expected = [2 * sigma * q * pivot_product / masses[t] for t in range(2, side)]
    assert derivatives == expected
    # Mixed log derivative multiplied by det(D)^2 at the crossing. The first
    # term det(D) det(D)_ij vanishes; the remaining product is nonzero.
    assert -derivatives[0] * derivatives[-1] < 0
    print(f'N_t={side}, σ={sigma:+}: full {2*side}×{2*side} stencil is singular; '
          f'{side-2} exact independent unmarked-layer mass cofactors agree and are nonzero.')


def verify_double_zero():
    side = 9
    masses = [F(1)] * side
    masses[2], masses[4] = F(101, 100), F(99, 100)
    masses[6] = 1 / (masses[2] * masses[4])
    b, c = {2: 1, 3: -1}, {4: 1, 5: -1}
    assert sum(b.values()) == sum(c.values()) == 0
    D = spin_matrix(masses, [F(1)] * side, [F(0)] * side)
    assert D.rank() == 2 * side - 2
    assert all(slice_derivative(D, t) == 0 for t in [*b, *c])
    # Differentiating two distinct diagonal entries gives a principal double
    # minor. Both temporal smears have zero ordinary mean and disjoint support.
    mixed = F(0)
    for i, bi in b.items():
        for j, cj in c.items():
            for ia in [2 * i, 2 * i + 1]:
                for jb in [2 * j, 2 * j + 1]:
                    kept = [k for k in range(2 * side) if k not in [ia, jb]]
                    mixed += bi * cj * D.extract(kept, kept).det(method='domain-ge')
    predicted = 2 * sum(bi / masses[i] for i, bi in b.items()) * sum(cj / masses[j] for j, cj in c.items())
    assert mixed == predicted != 0
    print(f'N_t={side}, unsplit two-spin charge, disjoint zero-mean probes: '
          f'first cofactors vanish and direct mixed cofactor {mixed} agrees exactly.')


if __name__ == '__main__':
    verify_cyclic_formula()
    for n in [6, 9]:
        for branch in [-1, 1]:
            verify_direct_cofactors(n, branch)
    verify_double_zero()
