#!/usr/bin/env python3
"""Exact finite examples for low-modes.md. Run with python3 -I -B."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from math import prod

import sympy as sp


def three_squares():
    # Do not force the potential and the positive Wilson factor to commute.
    unit = sp.eye(3)
    rotation = sp.Matrix([[0, 1, 0], [0, 0, 1], [1, 0, 0]])
    D = (unit + rotation)/2
    R = sp.diag(1, 2, 3)/30
    x = sp.Matrix([1, 2, 3])
    A = unit + x*x.T/100
    W = unit + D*A + A*D.H - A
    assert A*R != R*A and D*A != A*D and D*R != R*D
    assert rotation.H*rotation == unit and D.H*D == D*D.H == (D+D.H)/2
    factors = ((D, 14*unit-A-2*R), (unit-D, A-unit+R), (unit+D, R))
    for B in (W, A, *(B for _, B in factors)):
        assert B.is_positive_definite
    S = sum((X*B*X.H for X, B in factors), sp.zeros(3))
    assert S == 15*D.H*D + 2*R - W


def step(x, i, side):
    return tuple((z+int(i == j)) % side for j, z in enumerate(x))


def curvature():
    # A doubled lattice at matter period one. The two noncommuting links
    # start at the matter site and both are first links in their products.
    pauli = (sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -sp.I], [sp.I, 0]]),
             sp.diag(1, -1))
    I = sp.eye(2)
    root = (1,)*4

    def turn(axis, k):
        U = ((k*k-1)*I + 2*k*sp.I*pauli[axis])/(k*k+1)
        assert (U.H*U).applyfunc(sp.expand) == I and U.det().expand() == 1
        return U

    def adj(U):
        return sp.Matrix([[(x*U*y*U.H).trace().expand()/2 for y in pauli] for x in pauli])

    active = {(root, 0): turn(0, 8192), (root, 1): turn(2, 16384)}

    def link(x, i):
        return active.get((x, i), I)

    def face(x, i, j):
        return link(x, i)*link(step(x, i, 2), j)*(link(x, j)*link(step(x, j, 2), i)).H

    costs = {(x, i, j): (2-face(x, i, j).trace()).expand()
             for x in product(range(2), repeat=4) for i, j in combinations(range(4), 2)}
    assert sum(v != 0 for v in costs.values()) == 11
    assert len(costs) == 96 and 0 < max(costs.values()) <= Q(1, 1000)**2
    links = [link(root, i)*link(step(root, i, 2), i) for i in range(4)]
    T = [-adj(V) for V in links]  # Every shift crosses a seam.
    assert all(A.T*A == sp.eye(3) and A.det() == -1 for A in T)
    assert T[0]*T[1] != T[1]*T[0]
    for i, j in combinations(range(4), 2):
        B = T[i]*T[j] - T[j]*T[i]
        # The nonzero squared singular values of a difference of two
        # rotations in dimension three coincide.
        d = (B.H*B).trace()/2
        assert (B.H*B)**2 == d*(B.H*B)
        assert d <= 16*sum(v for (x, r, s), v in costs.items() if (r, s) == (i, j))

    kron = sp.kronecker_product
    spin = [-sp.I*x for x in pauli] + [I]
    gamma = [sp.zeros(2).row_join(x).col_join(x.H.row_join(sp.zeros(2))) for x in spin]
    H0 = -sp.eye(12)
    pos = sp.zeros(12)
    lap = [sp.eye(3)-(A+A.H)/2 for A in T]
    for i in range(4):
        H0 += kron(sp.eye(4), lap[i]) + kron(gamma[i], (T[i]-T[i].H)/2)
        for j in range(i+1, 4):
            D = sp.eye(3)-T[i]
            pos += kron(sp.eye(4), D.H*lap[j]*D)
    H = kron(prod(gamma), sp.eye(3))*H0
    assert H.H == H
    E = (H**2 - sp.eye(12) - pos).applyfunc(sp.expand)
    assert E.H == E
    # A stronger check at this field using the squared Frobenius norm.
    frob = (E.H*E).trace().expand()
    assert 0 < frob <= min(Q(30, 125)**2, 120**2*sum(costs.values()))
    print(f"Noncommuting field with {sum(v != 0 for v in costs.values())} nonflat fine plaquettes")


def walk_moments():
    # Count paths directly with integer weights. The Fourier calculation
    # has the same factor 2^r on both sides.
    for side, twice_cos in ((1, [2]), (2, [2, -2]), (3, [2, -1, -1]),
                            (4, [2, 0, -2, 0]), (6, [2, 1, -1, -2, -1, 1])):
        spectrum = Counter(map(sum, product(twice_cos, repeat=4)))
        origin = (0,)*4
        periodic = {origin: 1}
        anti = {origin: 1}
        cut = tuple(i % side for i in range(4))
        for r in range(11):
            assert side**4*periodic.get(origin, 0) == sum(k**r*n for k, n in spectrum.items())
            assert all(abs(v) <= periodic[x] for x, v in anti.items())
            p, q = defaultdict(int), defaultdict(int)
            for x, count in periodic.items():
                for i, sign in product(range(4), (-1, 1)):
                    y = tuple((z+sign*int(j == i)) % side for j, z in enumerate(x))
                    crosses = (x if sign == 1 else y)[i] == cut[i]
                    p[y] += count
                    q[y] += (-1 if crosses else 1)*anti.get(x, 0)
            periodic, anti = p, q
        assert sum(periodic.values()) == 8**11
    print("All periodic return moments and signed path bounds passed through degree ten")


def flat_spectrum():
    # Matter period two, with i sigma_3 on all four seams. Two colors
    # are periodic, one remains antiperiodic. Eight singular values vanish.
    eigen = []
    for signs in product((-1, 1), repeat=4):
        eigen.extend([int(sum(1-k for k in signs) > 0)]*8)
    # The antiperiodic angles are ±pi/2. B=3 and the Wilson modulus is sqrt(13).
    eigen.extend([(1+3/sp.sqrt(13))/2]*64)
    assert len(eigen) == 12*2**4 and eigen.count(0) == 8
    for s in (Q(0), Q(1, 16), Q(1, 2), Q(1)):
        count = sum(1 for x in eigen if x <= s*s)
        assert Q(count, len(eigen)) <= 72*(15*s*s+Q(1, 4))**2
    m = sp.Symbol('m', real=True, positive=True)
    den = Counter(m**2+(1-m**2)*x for x in eigen)
    total = sum(n/v for v, n in den.items())
    logarithmic = sum(n*sp.diff(v, m)/(4*v) for v, n in den.items())
    assert sp.simplify(logarithmic - m*(total-len(eigen))/(2*(1-m*m))) == 0
    for mass in (sp.Rational(1, 100), sp.Rational(1, 4), 1):
        assert total.subs(m, mass)/len(eigen) <= 360+144*sp.Rational(1, 4)**2/mass**2
    print("Eight zero modes and the logarithmic derivative of the absolute Pfaffian passed")


def one_step():
    # The three antiperiodic angles are pi/3, pi and -pi/3. Compute
    # the Fourier coefficients in both directions before tracing.
    p = [(sp.Rational(1, 2), s*sp.sqrt(3)/2) for s in (-1, 1)] + [(-sp.S.One, 0)]
    scalar = sp.S.Zero
    vectors = [[sp.S.Zero]*4 for _ in range(2)]
    c = sp.S.Zero
    for point in product(p, repeat=4):
        cos, sin = zip(*point)
        B = 3-sum(cos)
        R = sp.sqrt(B*B+sum(y*y for y in sin))
        c += (R-B)/(4*81)
        scalar += cos[0]/81
        for row, sign in enumerate((-1, 1)):
            phase = cos[0]+sp.I*sign*sin[0]
            for i in range(4):
                vectors[row][i] -= sp.I*phase*sin[i]/((R+B)*81)
    assert scalar == 0
    assert Q(1, 28) < c < (sp.sqrt(13)-3)/4
    for row, sign in enumerate((-1, 1)):
        assert all(sp.simplify(x-sign*c*int(i == 0)) == 0
                   for i, x in enumerate(vectors[row]))
    gamma = sp.Matrix([[0, 0, 0, -sp.I], [0, 0, -sp.I, 0],
                       [0, sp.I, 0, 0], [sp.I, 0, 0, 0]])
    plus = sp.diag(1, 1, 0, 0)
    minus = sp.eye(4)-plus
    test = -(plus*(-c*gamma)*minus*(c*gamma)).trace()/4
    assert sp.simplify(test-c**2/2) == 0 and test > Q(1, 1568)
    print("Both orientations and the chiral trace passed on the antiperiodic grid at period three")


if __name__ == "__main__":
    three_squares()
    curvature()
    walk_moments()
    flat_spectrum()
    one_step()
    assert 2*18/(1-Q(2, 4)) == 72
    assert 2*72*15**2 == 180**2 and 180+Q(32400, 180) == 360
