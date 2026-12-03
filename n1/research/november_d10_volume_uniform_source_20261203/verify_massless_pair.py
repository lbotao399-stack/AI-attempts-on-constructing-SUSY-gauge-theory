"""Exact 2^4 identity-link three-color Wilson scalar-Hessian check.

The two spatial sine hops cancel at this small period. The four spin
components consist of two copies of each gamma_0 eigenvalue. The temporal
shift is antiperiodic. The calculation tests finite normalization/contact
signs; the analytic real-space bounds require the separate all-N proof.
"""
from itertools import product

import sympy as sp


def precision():
    sites = list(product(range(2), repeat=4))
    dimension = len(sites)
    d = 4 * sp.eye(dimension)
    t = sp.zeros(dimension)
    for i, point in enumerate(sites):
        for mu in range(4):
            neighbor = list(point)
            neighbor[mu] ^= 1
            j = sites.index(tuple(neighbor))
            if mu == 0:
                t[i,j] = 1 if point[0] == 0 else -1
            else:
                d[i,j] -= 1
    # T_t^* = -T_t; W_t=I and the antisymmetric hop is T_t.
    return sites, d+t


def fourier_inverse(sites):
    g = sp.zeros(len(sites))
    for i, y in enumerate(sites):
        for j, z in enumerate(sites):
            for k in product(range(2), repeat=3):
                b = 4 - sum((-1)**p for p in k)
                sign = (-1)**(sum(k[l]*(y[l+1]-z[l+1]) for l in range(3)) % 2)
                # Inverse of (bI+T_t) on the two temporal AP modes.
                coeff = b if y[0] == z[0] else (1 if y[0] else -1)
                g[i,j] += sp.Rational(sign*coeff, 8*(b*b+1))
    return g


def det_readings(d, y, z, u, v):
    changed = d.copy()
    changed[y,y] += u
    changed[z,z] += v
    # The two spin signs have transposed blocks and identical determinants.
    # The oriented full Pfaffian is det(changed)^6 near the origin.
    return changed.det(method="domain-ge")


def run():
    sites, d = precision()
    g = fourier_inverse(sites)
    assert d*g == sp.eye(16) and g*d == sp.eye(16)
    vacuum = d.det(method="domain-ge")
    assert vacuum > 0
    all_pairs = 0
    # The undivided determinant in each local tag is affine, also when
    # two tags coincide (the coincident determinant mixed coefficient is 0).
    for y in range(len(sites)):
        for z in range(len(sites)):
            dy = det_readings(d,y,z,1,0)-vacuum
            dz = det_readings(d,y,z,0,1)-vacuum
            dyz = det_readings(d,y,z,1,1)-vacuum-dy-dz
            assert y != z or dyz == 0
            hess = 6 * (dyz/vacuum - dy*dz/vacuum**2)
            assert hess == -6*g[y,z]*g[z,y]
            assert 6*dy/vacuum == 6*g[y,y]
            # Half spin-color trace, with the negative spin block g^T.
            assert -sp.Rational(1,2)*(6*g[y,z]*g[z,y] + 6*g[z,y]*g[y,z]) == hess
            all_pairs += 1
    print(f"{all_pairs} complete additive-scalar Hessian pairs on the 2^4 thermal Wilson torus;"
          " 16 coincident marks; spatial Fourier/temporal AP inverse;"
          " oriented determinant power and contact signs: PASS")


if __name__ == "__main__":
    run()
