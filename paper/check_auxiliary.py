#!/usr/bin/env python3
"""Exact tests of auxiliary.md. No cutoffs or floating point tolerances."""
from functools import lru_cache
from itertools import product
from math import factorial, prod
from pathlib import Path
import sys

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_finite import exponential
from check_fock import amplitude, pair, rotation
from check_reflection import G, J, adjoint, gamma, kron, pauli


def check_mass():
    """Compare creation and removal, paired principal minors and raw Pfaffians."""
    m = sp.Symbol("m", real=True)
    T = sp.diag(rotation(), rotation().T) * sp.diag(sp.eye(2), rotation(), sp.eye(2))
    spin = pair(8)
    grade = sp.diag(sp.eye(4), -sp.eye(4))
    charge = grade*spin
    assert (T.H*T).expand() == sp.eye(8) and (T*spin*T.T).expand() == spin
    total = 0
    for v in [(1, 1, 1, 1), (2, 3, sp.Rational(1, 2), sp.Rational(1, 3)),
              (sp.Rational(1, 6), 3, 4, sp.Rational(1, 2))]:
        assert prod(v) == 1
        E = (T*sp.diag(*(w*sp.eye(2) for w in v))*T.H).expand()
        state = exponential(E*spin)
        D = ((sp.eye(8)+grade*(E-sp.eye(8))*(E+sp.eye(8)).inv())/2).expand()
        assert (charge*D).T == -charge*D
        series = 0
        for selected in product((0, 1), repeat=4):
            word = [j for i, b in enumerate(selected) if b for j in [2*i, 2*i+1]]
            occupied = [j for i, b in enumerate(selected) if bool(b) != (i < 2)
                        for j in [2*i, 2*i+1]]
            coeff = sp.expand((-1)**sum(selected[2:])*amplitude(state, word, 4))
            assert coeff > 0
            assert coeff**2 == sp.expand(E.extract(occupied, occupied).det())
            series += coeff*m**sum(selected)
            total += 1
        ref = exponential(charge)[255]
        assert sp.expand(series.subs(m, 1)) == prod(1+w for w in v)
        # A degree-four polynomial is determined by five distinct masses.
        for mass in [-2, -1, 0, 1, 2]:
            M = charge*(mass*sp.eye(8)+(1-mass)*D)
            assert ref*series.subs(m, mass) == prod(1+w for w in v)*exponential(M).get(255, 0)
        if v == (1, 1, 1, 1):
            assert sp.expand(series-(1+m)**4) == 0
    full = {255: 1}
    assert amplitude(full, [4, 5, 6, 7], 4) == 1
    assert not amplitude(full, [4, 5], 4) and not amplitude(full, [0, 1, 4, 5, 6, 7], 4)
    print(f"{total} paired occupations, 15 massive Pfaffians and the full half-wedge")


@lru_cache(maxsize=None)
def simplex(powers):
    """Integrate exp(sum powers[i] s[i]) at 0 < s[0] < ... < s[-1] < log(2)."""
    # The primitive at t is a linear combination of t^k exp(h t).
    # Integrate exactly from zero. No cube or symmetry factor in this calculation.
    terms = {(0, 0): sp.S.One}
    for power in powers:
        nxt = {}

        def add(k, h, coeff):
            nxt[k, h] = nxt.get((k, h), 0) + coeff
        for (k, h), coeff in terms.items():
            h += power
            if h == 0:
                add(k + 1, 0, coeff / (k + 1))
            else:
                for j in range(k, -1, -1):
                    add(j, h, coeff / h)
                    if j == 0:
                        add(0, 0, -coeff / h)
                    coeff *= -sp.Rational(j, h)
        terms = nxt
    return sum(c * sp.log(2)**k * sp.Integer(2)**h for (k, h), c in terms.items())


def check_ordered_integral():
    """Four slots, two channels. Integrate the expanded determinants independently."""
    I = sp.I
    left = sp.Matrix([[3*I, -4], [4, -3*I]])/5
    right = sp.Matrix([[5, 12*I], [12*I, 5]])/13
    ev = (-1, 1)
    # u=log 2. Integrals of exp(j s) for j in {-2,0,2}.
    moment = {-2: sp.Rational(3, 8), 0: sp.log(2), 2: sp.Rational(3, 2)}

    def columns(q):
        zero = sp.zeros(2)
        H = zero.row_join(q).col_join(q.H.row_join(zero))
        assert H == H.H and H**2 == sp.eye(4) and H*J == J*H.conjugate()
        return {t: (sp.eye(4)+t*H)[:, :2]/2 for t in ev}

    L, R = columns(left), columns(right)
    K = sum((moment[t+s]*L[t]*R[s].H for s, t in product(ev, repeat=2)), sp.zeros(4))
    K = K.expand()
    assert K != K.H and K*J == J*K.conjugate()
    assert (K*J*K.T).expand() == (J*(K*K.H).T).expand()
    assert sp.expand(K.det(method="berkowitz")-((sp.Rational(3, 4)**2-sp.log(2)**2)/4)**2) == 0
    assert sp.expand(exponential(K*J*K.T)[15]-K.det(method="berkowitz")) == 0

    def terms(cols, js):
        for signs in product(ev, repeat=4):
            a = sp.Matrix.hstack(*(cols[t][:, j] for t, j in zip(signs, js))).det(method="berkowitz")
            a = sp.expand(a)
            if a:
                yield signs, a

    cube = ordered = 0
    assert simplex((0, 0, 0, 0)) == sp.log(2)**4/factorial(4)
    assert simplex((2, -2)) != simplex((-2, 2))
    for js in product(range(2), repeat=4):
        for (s, a), (t, b) in product(terms(L, js), terms(R, js)):
            powers = tuple(x + y for x, y in zip(s, t))
            cube += a*sp.conjugate(b)*prod(moment[p] for p in powers)
            ordered += a*sp.conjugate(b)*simplex(powers)
    assert sp.expand(cube/factorial(4)-ordered) == 0
    assert sp.expand(ordered-K.det(method="berkowitz")) == 0
    print("16 channel lists, ordered integral, non-Hermitian mixed determinant and sign")


def check_entry():
    """Free spatial Fourier blocks with antiperiodic momenta and noncommuting time links."""
    u = (sp.eye(2)+sp.I*(pauli[0]+pauli[1]+pauli[2]))/2
    v = (sp.eye(2)+sp.I*(pauli[0]-pauli[1]+pauli[2]))/2
    moves = [adjoint(x) for x in [u, v]]
    assert moves[0]*moves[1] != moves[1]*moves[0]
    I = sp.eye(4)
    # Columns ordered by the two gamma_3 eigenspaces, without the common sqrt(2).
    U = sp.eye(2)
    P = U.row_join(U).col_join((-U).row_join(U))
    assert P.T*P == 2*I and gamma[3]*P == P*sp.diag(-U, U)
    for N in [2, 4, 6]:
        # One actual spatial momentum. All its coordinates are pi/2 or pi/4.
        c = sp.sqrt(2)/2 if N == 4 else 0
        sn = sp.sqrt(2)/2 if N == 4 else 1
        assert sp.expand((c+sp.I*sn)**N) == -1
        A = G*((3-3*c)*I+sp.I*sn*(gamma[0]-gamma[1]+gamma[2]))
        on = kron((P.T*A*P/2).expand(), sp.eye(3))
        H = sp.diag(*([on]*(N//2)))
        for t in range(N//2-1):
            L = kron((P.T*(-G*(I-gamma[3])/2)*P/2).expand(), moves[t % 2])
            H[12*t:12*t+12, 12*t+12:12*t+24] = L
            H[12*t+12:12*t+24, 12*t:12*t+12] = L.H
        assert H.H == H
        assert on[6:, :6] == (3-3*c)*sp.eye(6)
        cols = [sp.eye(H.rows)[:, :6]]
        D = sp.eye(6)
        for k in range(1, N):
            cols.append((H*cols[-1]).expand())
            step = (3-3*c)*sp.eye(6) if k % 2 else -kron(U, moves[(k//2-1) % 2].T)
            D = (step*D).expand()
            assert cols[-1][k*6:k*6+6, :] == D
            assert cols[-1][k*6+6:, :] == sp.zeros(6*(N-k-1), 6)
        W = sp.Matrix.hstack(*cols)
        expected = (3-3*c)**(6*(N//2)**2)
        assert sp.expand(W.det(method="domain-ge")-expected) == 0 and expected > 0
        print(f"N={N}, entry spans {W.rows} slots at the specified momentum")


if __name__ == "__main__":
    check_mass()
    check_ordered_integral()
    check_entry()
