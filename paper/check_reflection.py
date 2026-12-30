#!/usr/bin/env python3
"""Exact two-plane tests for reflection.md. Run python3 -I -B paper/check_reflection.py."""
from itertools import product

import sympy as sp

I = sp.I
kron = sp.kronecker_product
one = sp.eye(4)
pauli = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
gamma = [sp.zeros(2).row_join(s).col_join(s.H.row_join(sp.zeros(2)))
         for s in [-I*x for x in pauli] + [sp.eye(2)]]
G = gamma[0]*gamma[1]*gamma[2]*gamma[3]
J = sp.diag(*([sp.Matrix([[0, 1], [-1, 0]])]*2))
C = J*G


def adjoint(U):
    return sp.Matrix(3, 3, lambda i, j: sp.expand((pauli[i]*U*pauli[j]*U.H).trace()/2))


def check_halves():
    u = (3*sp.eye(2)+4*I*pauli[0])/5
    v = (5*sp.eye(2)+12*I*pauli[2])/13
    assert adjoint(u*v) != adjoint(v*u)
    for j, g in enumerate(gamma):
        R = g*G
        S = J*R
        assert R.H == -R and R*R == -one and R.T*J*R == J
        assert S == -C*g and S.T == S and S.conjugate()*S == one and S.T*C*S == -C
        assert S.T*C*((one+G)/2)*S == -C*((one-G)/2)
        # The negative-side half-link is reflected before taking its inverse.
        for exit_plane in [False, True]:
            sign = 1 if exit_plane else -1
            proj = (one+sign*g)/2
            Dneg = kron(proj, adjoint(u.H if exit_plane else u))
            Dpos = kron(proj, adjoint(v if exit_plane else v.H))
            channels = -kron(R, sp.eye(3))*Dneg*Dpos.H
            transport = adjoint((v*u).H if exit_plane else u*v)
            assert channels == sign*kron(G*proj, transport) and channels != -channels
        # The hopping coefficients transform to the negative of the reflected ones.
        for k, h in enumerate(gamma):
            assert R*G*(one-h)*R.H == -G*(one+(1 if k == j else -1)*h)
    print("4 reflection normals, 2 seams, noncommuting adjoint half-links")


def create(i):
    # Four positive modes followed by four reflected modes.
    bit = 1 << i
    return sp.SparseMatrix(256, 256, {
        (k+bit, k): (-1)**(k & (bit-1)).bit_count() for k in range(256) if not k & bit})


def linear(A, ops):
    return [sum((A[i, j]*ops[j] for j in range(A.cols) if A[i, j]), sp.SparseMatrix.zeros(256))
            for i in range(A.rows)]


def check_channels():
    R = gamma[3]*G
    pc = [create(i) for i in range(4)]
    nc = [create(i) for i in range(4, 8)]
    pa, na = [x.H for x in pc], [x.H for x in nc]
    tc, ta = linear(I*R, na), linear(-I*R, nc)
    for raw in [False, True]:
        neg = [x+y for x, y in zip(na, linear(J, nc))] if raw else linear(J, nc)[:2]+na[2:]
        reflected = [x+y for x, y in zip(ta, linear(J, tc))] if raw else linear(J, tc)[:2]+ta[2:]
        assert reflected == linear(I*J*R, neg)
    assert -ta[0]*ta[1]+tc[2]*tc[3] == -na[0]*na[1]+nc[2]*nc[3]
    for sign in (-1, 1):
        proj = (one+sign*gamma[3])/2
        crossing = sp.SparseMatrix.zeros(256)
        for i in range(4):
            for image, original in [(tc, pc), (ta, pa)]:
                crossing += I*linear(proj, image)[i]*linear(proj, original)[i]
        block = sign*G*proj
        hopping = sum((block[i, j]*(nc[i]*pa[j]+pc[j]*na[i])
                       for i, j in product(range(4), repeat=2)), sp.SparseMatrix.zeros(256))
        assert crossing == hopping and hopping != -hopping
    # Two successive odd crossings. The intermediate parity must be retained.
    assert (I*tc[0]*pc[0])*(I*ta[0]*pa[0]) == tc[0]*ta[0]*pc[0]*pa[0]
    for k in range(17):
        assert (-I)**k*(-1)**(k*(k-1)//2) == (-I)**(k % 2)
    print("256 occupation states, both crossing operators, source and both insertion columns")


def check_scalar():
    # Matter period two, all fine plaquettes one. The spatial momenta have sin = ±1.
    # Diagonalize the actual two-site time hop with its antiperiodic sign.
    assert adjoint(I*pauli[2]) == sp.diag(-1, -1, 1)
    for character in (-1, 1):
        hop = sp.Matrix([[0, 1], [-character, 0]])
        assert hop.H*hop == sp.eye(2)
        for signs in product((-1, 1), repeat=3):
            spatial = sum((I*e*g for e, g in zip(signs, gamma)), sp.zeros(4))
            H = kron(3*G+G*spatial, sp.eye(2))-kron(G, (hop+hop.H)/2)+kron(
                G*gamma[3], (hop-hop.H)/2)
            assert H == H.H and (H*H).expand() == kron(one, 13*sp.eye(2)-3*(hop+hop.H))
            x = sp.Symbol("x")
            roots = (13, 13) if character == 1 else (7, 19)
            assert H.charpoly(x).as_expr() == sp.expand((x**2-roots[0])**2*(x**2-roots[1])**2)
    assert 7+19 == 2*13 and 7*19 < 13**2
    print("flat two-site time holonomies, 16 exact Wilson spectra, indefinite reciprocal scalar")


if __name__ == "__main__":
    check_halves()
    check_channels()
    check_scalar()
