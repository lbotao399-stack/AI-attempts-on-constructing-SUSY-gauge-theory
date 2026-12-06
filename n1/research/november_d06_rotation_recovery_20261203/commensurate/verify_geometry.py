"""Finite exact controls for the triadic spin and graph-distance calculations."""

from collections import Counter
from fractions import Fraction as F
from itertools import product

import sympy as sp


def quaternion_matrix(b, c, right=False):
    """Numerator for left multiplication, or right multiplication by conjugate."""
    if right:
        return sp.Matrix([[1, b, c, 0], [-b, 1, 0, c],
                          [-c, 0, 1, -b], [0, -c, b, 1]])
    return sp.Matrix([[1, -b, -c, 0], [b, 1, 0, c],
                      [c, 0, 1, -b], [0, -c, b, 1]])


def large_mass_error(d):
    eta = 1 / (1 - F(16, d*d))
    mixed = F(1024, d*d)*eta
    internal = F(256, d)*eta
    error = 3*mixed*(F(1, 2)+mixed)**2 + mixed**3
    error += 9*internal**2*(F(1, 2)+2*mixed)
    return mixed, internal, error


def check_geometry():
    eye4 = sp.eye(4)
    q0 = sp.eye(2)
    q1 = sp.Matrix([[0, -sp.I], [-sp.I, 0]])
    q2 = sp.Matrix([[0, -1], [1, 0]])
    q3 = sp.Matrix([[-sp.I, 0], [0, sp.I]])
    quat = [q0, q1, q2, q3]
    assert q1*q2 == q3 and q2*q1 == -q3
    gamma = [sp.zeros(2).row_join(q).col_join(q.H.row_join(sp.zeros(2))) for q in quat]
    for j, g in enumerate(gamma):
        for k, h in enumerate(gamma):
            assert g*h+h*g == (2*eye4 if j == k else sp.zeros(4))
    for c in (2, -2):
        u = (q0 + 2*q1 + c*q2)/3
        for right in (False, True):
            A = quaternion_matrix(2, c, right)
            S = sp.diag(q0, u) if right else sp.diag(u, q0)
            assert A.T*A == 9*eye4 and A.det() == 81
            assert all(n % 2 == 0 for n in (A-eye4))
            assert (S.H*S-eye4).applyfunc(sp.simplify) == sp.zeros(4) and sp.simplify(S.det()) == 1
            for j, g in enumerate(gamma):
                image = sum((A[i, j]*gamma[i]/3 for i in range(4)), sp.zeros(4))
                assert (S*g*S.H-image).applyfunc(sp.simplify) == sp.zeros(4)
            coincidences = sum(all(x % 3 == 0 for x in A.T*sp.Matrix(v))
                               for v in product(range(3), repeat=4))
            assert coincidences == 9
    A = quaternion_matrix(2, 2)
    assert tuple(A[:,1]) == (-2, 1, 0, -2)
    G = A*quaternion_matrix(2, -2, right=True)
    assert G == sp.Matrix([[1,0,-4,8], [0,9,0,0], [4,0,-7,-4], [8,0,4,1]])
    assert tuple(G[:, 2]) == (-4, 0, -7, 4)
    p_left = (q0 + q1 + q2)/sp.sqrt(3)
    p_right = (q0 + q1 - q2)/sp.sqrt(3)
    G3 = sp.Matrix([[1,0,-2,2], [0,3,0,0], [2,0,-1,-2], [2,0,2,1]])
    S = sp.diag(p_left, p_right)
    for j, g in enumerate(gamma):
        image = sum((G3[i, j]*gamma[i]/3 for i in range(4)), sp.zeros(4))
        assert (S*g*S.H-image).applyfunc(sp.simplify) == sp.zeros(4)
    assert all(n % 2 == 0 for n in (G3-eye4))
    assert G3*G3 == G.T
    assert tuple(G3[:, 2]) == (-2, 0, -1, 2)
    residues = list(product(range(3), repeat=4))
    for m in residues:
        in_both = all(z % 3 == 0 for z in G3.T*sp.Matrix(m))
        assert in_both == ((m[0]-m[2]-m[3]) % 3 == 0)
        if in_both:
            n = G3.T*sp.Matrix(m)/3
            assert all(int(a-b) % 2 == 0 for a,b in zip(n,m))
    assert sum((m[0]-m[2]-m[3]) % 3 == 0 for m in residues) == 27
    s = sp.Matrix([1, 0, 0, 0])
    p = (eye4-gamma[2])/2
    assert p*p == p and (s.H*p*s)[0] == F(1, 2)
    for signs in product((-1, 1), repeat=6):
        product_spin = eye4
        for sign in signs:
            product_spin = product_spin*((eye4 + sign*gamma[2])/2)
        if len(set(signs)) > 1:
            assert product_spin == sp.zeros(4)
    print("Four triadic Spin(4) generators, chiral Clifford intertwining, "
          "odd AP character, auxiliary index 9 and principal index 3 passed.")


def check_cut_fixture():
    # Unique-geodesic length-three chain with a square detour and a leaf.
    # Every hop multiplicity above three can be dropped for this minimal example.
    edges = [(0,1),(1,2),(2,3),(0,4),(4,5),(5,1),(2,6)]
    compatible = []
    for occupancy in product(range(4), repeat=len(edges)):
        if 1 in occupancy:
            continue
        degree = Counter()
        for (u, v), n in zip(edges, occupancy):
            degree[u] += n
            degree[v] += n
        if all(degree[v] % 2 == (v in (0, 3)) for v in range(7)):
            compatible.append((sum(occupancy), occupancy))
    minimum = min(x[0] for x in compatible)
    assert minimum == 9
    assert [p for total, p in compatible if total == minimum] == [(3,3,3,0,0,0,0)]
    print(f"Seven-edge occupancy fixture passed: {len(compatible)} Haar/parity-compatible "
          f"patterns in the checked multiplicity range; unique minimum {minimum}.")


def check_rosters():
    e, v, error = large_mass_error(4096)
    assert e <= F(1,8192) and v <= F(1,15) and error < F(1,16)
    print(f"d=4096 exact cubic error {error} < 1/16.")
    rho = F(2,5)
    for j in range(6):
        M = 3**j
        scaled_radius = rho*M
        k = (scaled_radius.numerator - 1) // scaled_radius.denominator
        axial = 3*M-2*k
        tilt_lower = (5-4*rho)*M
        assert F(axial) < tilt_lower
        print(f"a=1/{M}: least axial distance {axial}, tilted distance >= {tilt_lower}.")


if __name__ == "__main__":
    check_geometry()
    check_cut_fixture()
    check_rosters()
