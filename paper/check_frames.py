#!/usr/bin/env python3
"""Finite checks of (117.1), (117.7), (117.9), (117.13) and (117.16)."""
from itertools import combinations, product
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential
from check_fock import letter, scale, wedge
from check_reflection import G, I, J, gamma, one


def grid(H, period):
    """Elect from all centers, without using the threshold formula."""
    c = H // 4
    w = H-c
    choices = []
    for z in range(period):
        row = []
        for j in range(w):
            elected, = [i for i in range(period//H)
                        if min((z-i*H) % period, (i*H-z) % period)
                        <= (c+j if i % 2 == 0 else w-j-1)]
            row.append(elected)
        choices.append(row)
    for z, row in enumerate(choices):
        changes = [(x, y) for x, y in zip(row, row[1:]) if x != y]
        assert len(changes) <= 1
        for x, y in changes:
            assert x % 2 and not y % 2
            assert (x-y) % (period//H) in (1, period//H-1)
        assert sum(x != y for x, y in zip(row, choices[(z+1) % period])) <= 1
    return choices


def chains():
    for H in range(1, 41):
        for cells in (4, 8, 12):
            grid(H, cells*H)
    # Each axis has one threshold or none. Subdivide each layer into thirds
    # independently of the mesh, so both row cuts can occur inside one layer.
    height = 6
    rows = grid(height, 4*height)
    w = len(rows[0])
    thresholds = {sum(x % 2 for x in row) for row in rows}
    assert thresholds == set(range(w+1))
    top = 0
    count = 0
    for t in product(sorted(thresholds), repeat=4):
        cuts = {3*x for x in t if 0 < x < w}
        for i, j in combinations(range(1, 3*w), 2):
            terms = 1 + len(cuts | {i, j})
            assert terms <= 7
            top = max(top, terms)
            count += 1
    assert top == 7
    print(f"120 periodic grids, {count} four-axis and row choices, maximum {top}")


def reflection():
    axes = [sp.eye(4)[:, j] for j in range(4)]
    normals = axes + [(x-y)/sp.sqrt(2) for x, y in combinations(axes, 2)]
    for n in normals:
        g = sum((n[i]*gamma[i] for i in range(4)), sp.zeros(4))
        V = G*g
        assert (V.H*V).expand() == one and (V*J*V.T).expand() == J and (V*G*V.H).expand() == -G
        for i, a in enumerate(gamma):
            assert (V*a*V.H-a+2*n[i]*g).expand() == sp.zeros(4)
    for z in [I, (3+4*I)/5, -1]:
        filled = {3: z}
        removed = scale(-sp.conjugate(z), letter(letter(filled, 1, False), 0, False))
        assert {**removed, **filled} == exponential(z*J[:2, :2])
    print("10 spin reflections and 3 ordered filled pairs")


def pf(A):
    return exponential(A).get(2**A.rows-1, 0)


def projection():
    U = sp.eye(4)
    U[0, 0], U[0, 2], U[2, 0], U[2, 2] = 24, -7, 7, 24
    U[1, 1] = U[3, 3] = 25
    U /= 25
    C = U*J*U.T
    W = sp.eye(4)[:, :2]
    P = W*W.H
    Q = one-P
    D = P*C*P.conjugate()+Q*C*Q.conjugate()
    assert C.T == -C and C.H*C == one
    assert (C-D).H*(C-D) == sp.Rational(49, 625)*one
    V = sp.diag(I, 1)*sp.Matrix([[3, -4], [4, 3]])/5
    B = W.H*C*W.conjugate()
    WV = W*V
    z = pf(B)
    moved = pf(WV.H*C*WV.conjugate())
    assert z == sp.Rational(24, 25)
    assert moved == sp.conjugate(V.det())*z and moved != V.det()*z
    assert scale(z, wedge(W)) == scale(moved, wedge(WV))

    # The short affine segment has a genuinely complex Pfaffian ratio.
    t = sp.symbols("t", real=True)
    Y = sp.diag((99+20*I)/101, 1, 1, 1)
    E = Y*C*Y.T
    assert (Y*Y.H).expand() == one
    assert (one/16-(E-C).H*(E-C)).expand().is_positive_definite
    cut = C+t*(P*E*P.conjugate()+Q*C*Q.conjugate()-C)
    R = P*cut*P.conjugate()*D.inv()+Q
    ratio = pf(W.H*cut*W.conjugate())/z
    assert sp.simplify(R.det()-ratio**2) == 0
    assert ratio.subs(t, 0) == 1 and sp.simplify(ratio.subs(t, 1)-Y.det()) == 0

    # A horizontal moving basis. Both the frame and the occupied plane change.
    A = sp.zeros(4)
    A[2, 0] = A[0, 2] = I
    assert A.H == -A
    dW = A*W
    dP = A*P-P*A
    assert W.H*dW == sp.zeros(2) and dW == dP*W
    Y = sp.diag(I, 0, 0, 0)
    dC = Y*C+C*Y.T
    dB = dW.H*C*W.conjugate()+W.H*dC*W.conjugate()+W.H*C*dW.conjugate()
    lhs = 2*dB[0, 1]/z
    left = P.conjugate()*D.inv()*P
    rhs = (left*(dP*C+dC+C*dP.conjugate())*P.conjugate()).trace()
    wrong = (left*(dP*C+dC+C*dP)*P.conjugate()).trace()
    assert lhs == rhs and lhs != wrong
    print(f"Occupied phase, squared ratio and horizontal derivative {lhs}, wrong conjugation {wrong}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    chains()
    reflection()
    projection()
