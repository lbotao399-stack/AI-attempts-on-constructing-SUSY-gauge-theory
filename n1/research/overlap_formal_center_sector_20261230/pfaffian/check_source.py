"""Exact tests of source order, mass contacts, kernel strata and adjoint basis."""
from itertools import combinations, product
from math import comb
import json
import sympy as s

m, t = s.symbols("m t")
J = s.Matrix([[0, 1], [-1, 0]])
C = s.diag(-J, J, -J, J)
n = C.rows//2
eye = s.eye(2*n)
G = s.diag(1, 1, -1, -1, 1, 1, -1, -1)
S = s.diag(J, J, J, J)


def pf(M):
    # Laplace expansion in the given order.
    if M.rows == 0:
        return s.Integer(1)
    out = 0
    for j in range(1, M.rows):
        if M[0, j] != 0:
            rest = [i for i in range(1, M.rows) if i != j]
            out += (-1)**(j-1)*M[0, j]*pf(M.extract(rest, rest))
    return s.expand(out)


def border(A, rows, contact=None):
    if not rows.rows:
        return pf(A)
    return pf(s.Matrix.vstack(s.Matrix.hstack(
        contact if contact is not None else s.zeros(rows.rows), rows),
        s.Matrix.hstack(-rows.T, A)))


def field(A, rows):
    # Independent ordered-field expansion in coordinate monomials.
    b = rows.rows
    total = 0
    for slots in combinations(range(A.rows), b):
        rest = [j for j in range(A.rows) if j not in slots]
        sign = (-1)**(sum(slots)-b*(b-1)//2)
        total += sign*rows.extract(range(b), slots).det()*pf(A.extract(rest, rest))
    return s.expand(total)


def adr():
    I = s.I
    q = s.sqrt(2)
    pauli = [s.Matrix([[0, 1], [1, 0]]), -I*J, s.diag(1, -1)]
    B = s.Matrix.hstack(*(s.Matrix([Y[0, 0], q*Y[0, 1], Y[1, 1]])
                            for Y in [-I*X*J/q for X in pauli]))
    P = s.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    assert B.T*P*B == B.H*B == s.eye(3) and B.det()**4 == 1
    a, b, c, d = s.symbols("a b c d", real=True)
    g = a*s.eye(2)-I*(b*pauli[0]+c*pauli[1]+d*pauli[2])

    def square(U):
        # Independent definition by tensoring and compressing to Sym^2.
        E = s.Matrix([[1, 0, 0], [0, 1/q, 0], [0, 1/q, 0], [0, 0, 1]])
        return (E.T*s.kronecker_product(U, U)*E).applyfunc(s.expand)

    adj = s.Matrix(3, 3, lambda i, j: s.expand(
        s.trace(pauli[i]*g*pauli[j]*g.H)/2))
    assert square(-g) == square(g)
    assert (square(g)*B-B*adj).applyfunc(s.expand) == s.zeros(3)
    assert (adj.T*adj-(a*a+b*b+c*c+d*d)**2*s.eye(3)).applyfunc(s.expand) == s.zeros(3)
    assert s.expand(adj.det()-(a*a+b*b+c*c+d*d)**3) == 0
    assert (square(g).T*P*square(g)-g.det()**2*P).applyfunc(s.expand) == s.zeros(3)
    return {"basis_det": str(B.det()), "symbolic_quaternion_checks": 5}


def chiral_pencils():
    # Quaternionic skew pencils, synthetic subblocks only. No lattice realization assumed.
    a, b = s.Rational(9, 25), s.Rational(12, 25)
    U = s.kronecker_product(s.Matrix([[a, b], [-b, a]]), s.eye(2))
    X = s.diag(0, 0, 1, 1)
    return [s.diag(U, U), s.diag(X, U), s.diag(s.zeros(4), U),
            s.diag(X, s.zeros(4)), s.zeros(8)]


def hard_mass():
    # Free N=4 with four AP cuts. Enumerate all Fourier momenta by cosines.
    # Each color contributes a four-slot quartet. Use rational bounds for
    # 1-b/r >= (r^2-b^2)/(2r^2), without numerical spectral roots.
    N = 4
    M = 12*N**4
    values = [s.sqrt(2)/2, -s.sqrt(2)/2, -s.sqrt(2)/2, s.sqrt(2)/2]
    momenta = list(product(values, repeat=4))
    deficits = 0
    for p in momenta:
        b = 3-sum(p)
        r2 = s.expand(b*b+2)
        # guaranteed 1 <= r2 <= 49
        assert 1 <= r2 <= 49
        deficits += 12*s.Rational(1, 2)/r2
    lower = s.radsimp(deficits).expand()
    assert lower >= s.Rational(M, 98)
    assert (s.Rational(M, 98)-2)/4 >= s.Rational(N**4, 40)
    # The N=2 degeneracy is genuine: + and - nearest neighbors coincide.
    for side in [2, 4, 6]:
        moves = {tuple((sgn*int(i == j)) % side for j in range(4))
                 for i in range(4) for sgn in (-1, 1)}
        assert len(moves) == (4 if side == 2 else 8)
    return {"N": N, "slots": M, "trace_lower": str(lower)}


def run():
    assert pf(C) == 1 and C == S.inv()*G
    V = s.Matrix([[1, 0, 1, 0, 2, 0, 0, 0], [0, 1, 0, 1, 0, 0, 0, 1],
                  [1, 0, 0, 0, 0, 1, 0, 1], [0, 0, 0, 0, 0, 1, 1, 0]])
    F, W = 2*V[:2, :], V[2:, :]/2
    values = []
    tests = 0
    for kz, D in enumerate(chiral_pencils()):
        assert D.H == G*D*G and D*S == S*D.conjugate()
        assert (2*D-eye).H*(2*D-eye) == eye and D.rank() == 8-2*kz
        Dm = D + m*(eye-D)
        A, A0 = C*Dm, C*D
        assert A.T == -A
        p = pf(A)
        assert p.subs(m, 1) == 1 and p.coeff(m, kz) > 0
        assert all(p.coeff(m, i) == 0 for i in range(kz))
        assert p.subs(m, -m) == (-1)**kz*p
        Pi = s.diag(*[int(D[:, j].is_zero_matrix) for j in range(8)])
        assert Pi.trace() == 2*kz and D*Pi == s.zeros(8)
        power = pf(A0+t*C).coeff(t, kz)
        assert power == p.coeff(m, kz)
        words = [s.zeros(0, 8), *[V[:i, :] for i in (2, 4)],
                 V[:2, :][::-1, :], s.Matrix.vstack(V[:1, :], V[:1, :]),
                 eye[:6, :], eye]
        for rows in words:
            r = rows.rows//2
            d = n-r
            f = border(A, rows)
            g = border(A0+t*C, rows)
            assert f == (-1)**r*field(A, rows)
            assert s.expand(f-sum(g.coeff(t, j)*m**j*(1-m)**(d-j)
                                  for j in range(d+1))) == 0
            assert all(g.coeff(t, j) == sum(comb(d-i, j-i)*f.coeff(m, i)
                       for i in range(j+1)) for j in range(d+1))
            assert f.coeff(m, 1) + d*f.coeff(m, 0) == g.coeff(t, 1)
            assert all(f.coeff(m, j) == 0 for j in range(max(kz-r, 0)))
            tests += 1
        if kz % 2:
            assert border(A0, V[:2, :]) == p.coeff(m, 1)*(V[:2, :]*Pi*C.inv()*V[:2, :].T)[0, 1]
        # Correct equation/equation subtraction and full m-dependent differentiation.
        contact = -F*Dm*C.inv()*F.T
        K = F*C.inv()*W.T
        rows = s.Matrix.vstack(F*Dm, W)
        target = -K.det()*p
        mixed = border(A, rows, s.diag(contact, s.zeros(2)))
        assert s.expand(mixed-target) == 0
        assert border(A, F*Dm, contact) == 0
        wrong = border(A, rows.subs(m, 0), s.diag(contact.subs(m, 0), s.zeros(2)))
        if kz == 1:
            assert mixed.coeff(m, 1) != wrong.coeff(m, 1)
            assert border(A0, eye[:2, :]) != 0
        values.append({"q": 2*kz, "vacuum": str(p), "mixed_m1": str(mixed.coeff(m, 1)),
                       "frozen_m1": str(wrong.coeff(m, 1))})
    return {"word_checks": tests, "pencils": values, "adjoint": adr(), "hard_mass": hard_mass()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    print(json.dumps(run(), sort_keys=True))
