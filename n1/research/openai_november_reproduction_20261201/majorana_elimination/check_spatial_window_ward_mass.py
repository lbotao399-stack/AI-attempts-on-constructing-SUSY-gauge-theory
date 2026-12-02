"""Exact Ward spin and Wilson coefficients; optional free lattice pole quadrature."""

import argparse
from fractions import Fraction
from itertools import combinations
from math import factorial

import sympy as sp


def spin_table():
    eye, zero = sp.eye(2), sp.zeros(2)
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    gamma = [zero.row_join(eye).col_join(eye.row_join(zero))]
    gamma.extend(zero.row_join(-sp.I*s).col_join((sp.I*s).row_join(zero)) for s in pauli)
    planes = list(combinations(range(4), 2))
    words = [gamma[i]*gamma[j] for i, j in planes]
    table = {}
    for i, left in enumerate(words):
        for j, right in enumerate(words):
            for projection, trace in enumerate((sp.eye(4), gamma[0])):
                table[i, j, projection] = tuple((trace*left*b*(-right)).trace()/4
                                                for b in (sp.eye(4), *gamma))
            assert table[i, j, 0] == (int(i == j), 0, 0, 0, 0)
    for axis in (1, 2, 3):
        for transverse in (1, 2, 3):
            if axis == transverse:
                continue
            electric = gamma[0]*gamma[transverse]
            magnetic = gamma[axis]*gamma[transverse]
            residue = gamma[0]+sp.I*gamma[axis]
            for left, first in ((electric, -1), (magnetic, sp.I)):
                for right, last in ((electric, 1), (magnetic, -sp.I)):
                    assert (gamma[0]*left*residue*(-right)).trace()*first*last/4 == 1
    return planes, table


def coefficients():
    m, x, y, z = sp.symbols("m x y z")
    w = x+y+z
    b, d = 1+m+w, 2*w-(x*x+y*y+z*z)
    assert sp.expand(b*b-1-d-2*m-m*m-2*m*w-w*w-x*x-y*y-z*z) == 0
    angular = 3*sp.integrate(z**4/2, (z, -1, 1))
    assert angular == sp.Rational(3, 5)
    moment = lambda order: sp.Rational(factorial(order), 2**(order+1))
    norm = moment(3)
    spin = sp.Rational(1, 8)*(1+angular)
    assert sp.Rational(3, 4)*norm == sp.Rational(9, 32)  # b0 times pi^2
    scalar = m*moment(2)/norm + spin*moment(6)/norm
    derivative = -2*(m*moment(3)+spin*moment(7))/norm
    assert scalar == 2*m/3+3 and derivative == -2*m-21
    numerator = -(-16)*(-derivative)
    denominator = -4*(-8)
    assert sp.expand(numerator/denominator-m) == sp.Rational(21, 2)
    r = Fraction(1, 11)
    assert 1-11*r == 0 and Fraction(2, 3)-5*r > 0 and 1-7*r > 0
    profile = {i: (4-i*i)**2 for i in range(-2, 3)}
    squared = sum(v*v for v in profile.values())
    for lag in range(9):
        overlap = sum(v*profile.get(i+lag, 0) for i, v in profile.items())
        difference = sum((profile.get(i, 0)-profile.get(i+lag, 0))**2
                         for i in range(-2-lag, 3))
        assert difference == 2*(squared-overlap)


def quadrature(planes, table, nodes, contrast=False):
    """Unrestricted spatial integral of the free lattice kernel at disjoint lags."""
    import numpy as np

    points, weights = np.polynomial.legendre.leggauss(nodes)
    momenta = np.meshgrid((points+1)*np.pi/2, (points+1)*np.pi/2,
                          (points+1)*np.pi/2, indexing="ij")
    # Each octant has the same complete spin trace; spatial measure dp/(2pi)^3.
    weight = np.einsum("i,j,k->ijk", weights, weights, weights)/8
    half = [2*np.sin(k/2) for k in momenta]
    sine = [np.sin(k) for k in momenta]
    square = sum(v*v for v in half)
    w = square/2
    d = sum(v*v for v in sine)
    eg = 2*np.arcsinh(np.sqrt(square)/2)
    wave = [1j*np.sqrt(square), *half]
    cosine = [np.cosh(eg/2), *(np.cos(k/2) for k in momenta)]
    clover = [cosine[i]*cosine[j] for i, j in planes]

    # Photon residue times each of the five possible gluino residue components.
    # Row zero is the total source, row one its electric part. The probe is the total or electric-minus-magnetic source.
    summed = np.zeros((2, 2, 5, *w.shape), dtype=complex)
    for i, (a, b) in enumerate(planes):
        for j, (c, e) in enumerate(planes):
            curl = ((b == e)*wave[a]*wave[c] - (b == c)*wave[a]*wave[e]
                    -(a == e)*wave[b]*wave[c] + (a == c)*wave[b]*wave[e])
            photon = 3*weight*curl*clover[i]*clover[j]/(2*np.sinh(eg))
            if contrast and c != 0:
                photon = -photon
            for projection in range(2):
                for idx, coeff in enumerate(table[i, j, projection]):
                    if coeff:
                        val = complex(coeff)*photon
                        summed[0, projection, idx] += val
                        if a == 0:
                            summed[1, projection, idx] += val
    if contrast:
        print("electric-minus-magnetic probe: nodes, R, m R^4, R^4 Ward mass, R^2 mixing")
    else:
        print("free lattice quadrature: nodes, R, m R^4, R^4 (Ward mass - m)")
    for lag in (12, 24, 48):
        for mu in ((0, 1, 60) if contrast else (0, 1)):
            mass = mu/lag**4
            occ = 1+mass+w
            ef = 2*np.arcsinh(np.sqrt(((mass+w)**2+d)/(4*occ)))
            sw = (2*mass+mass**2+2*mass*w+w*w+sum(v**4/4 for v in half))
            rows = [sw/(2*occ*np.sinh(ef)), np.ones(w.shape),
                    *(1j*v/np.sinh(ef) for v in sine)]
            pole = np.exp(-lag*(eg+ef))/(2*occ)
            readings = np.einsum("abkxyz,kxyz->abxyz", summed, np.asarray(rows))*pole
            deriv = (readings*(-np.sinh(eg+ef))).sum(axis=(2, 3, 4)).real
            c1, c2 = readings[0].sum(axis=(1, 2, 3)).real
            dc1, dc2 = deriv[0]
            tau2, tau1 = deriv[1]
            ratio = (dc1*tau1-dc2*tau2)/(c1*tau2-c2*tau1)
            if contrast:
                mixing = -(dc2-2*tau1+ratio*c1)/tau1
                print(f"{nodes:3d} {lag:3d} {mu:2d} {lag**4*ratio:.8f} {lag**2*mixing:.8f}")
            else:
                print(f"{nodes:3d} {lag:3d} {mu:2d} {lag**4*(ratio-mass):.8f}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quadrature", type=int, metavar="NODES",
                        help="also integrate the two free lattice poles using NumPy")
    parser.add_argument("--contrast", action="store_true",
                        help="use the electric-minus-magnetic probe in the optional quadrature")
    args = parser.parse_args()
    planes, table = spin_table()
    coefficients()
    print("PASS: 36 plane pairs, transverse spin signs, Wilson pole, angular and "
          "radial moments, mass secant coefficient, and spatial overlap")
    if args.quadrature:
        quadrature(planes, table, args.quadrature, args.contrast)
