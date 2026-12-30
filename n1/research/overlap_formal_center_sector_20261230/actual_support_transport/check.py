"""Independent exact tests for Fock transport, the Pauli adjoint basis and charge.

Run python3 -I -B check.py with SymPy 1.14.0. No donor code or precomputed
matrices are read. The one-site singular pencil tests multilinear algebra.
It is not a lattice field, a physical spectral estimate or a flux comparison.
"""
from functools import lru_cache
import json

import sympy as s


def same(lhs, rhs):
    diff = lhs - rhs
    terms = list(diff) if isinstance(diff, s.MatrixBase) else [diff]
    for entry in terms:
        residual = s.expand(entry)
        if residual != 0:
            raise AssertionError(str(residual))


i = s.I
pauli = [s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -i], [i, 0]]), s.diag(1, -1)]
gen = [-i * X / 2 for X in pauli]
J = i * pauli[1]
Q = s.Matrix([[1, 0, 0], [0, 1 / s.sqrt(2), 0], [0, 1 / s.sqrt(2), 0], [0, 0, 1]])
P = s.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
I2, I3 = s.eye(2), s.eye(3)


def symmetric_square(A):
    return (Q.T * s.kronecker_product(A, A) * Q).expand()


def adjoint(A):
    # For 2x2 matrices the adjugate is multiplicative in reverse order.
    # It is the Hermitian adjoint on SU(2), including at the two central lifts.
    return s.Matrix(3, 3, lambda a, b: s.expand(-2 * s.trace(
        gen[a] * A * gen[b] * A.adjugate())))


def basis():
    same(s.Matrix(3, 3, lambda a, b: -2 * s.trace(gen[a] * gen[b])), I3)
    same(Q.T * Q, I3)
    # Build the columns from normalized Lie generators, in x, y, z order.
    cols = [Q.T * (s.sqrt(2) * X * J).reshape(4, 1) for X in gen]
    B = s.Matrix.hstack(*cols)
    q = 1 / s.sqrt(2)
    same(B, s.Matrix([[i*q, q, 0], [0, 0, -i], [-i*q, q, 0]]))
    same(B.H * B, I3)
    same(B.T * P, B.H)
    same(B.T * P * B, I3)
    same(B.det(), -1)
    # Four free entries. No specialization to diagonal matrices.
    A = s.Matrix(2, 2, s.symbols("a b c d"))
    S, R = symmetric_square(A), adjoint(A)
    same(S * B, B * R)
    same(S.T * P * S, A.det()**2 * P)
    same(s.trace(R), s.trace(A)**2 - A.det())
    same(R.T * R, A.det()**2 * I3)
    same(R.det(), A.det()**3)
    same(symmetric_square(-A), S)
    same(adjoint(-A), R)
    same(adjoint(-I2), I3)
    # The induced Lie action has four times the doublet trace form.
    t = s.Symbol("t")
    X = sum((v * g for v, g in zip(s.symbols("h k l"), gen)), s.zeros(2))
    dR = adjoint(I2 + t * X).diff(t).subs(t, 0)
    same(dR.T, -dR)
    same(s.trace(dR**2), 4 * s.trace(X**2))
    return B


def norm_identity(B):
    # U=aI+i v.sigma, q=a^2+|v|^2. We keep q arbitrary until the last step.
    a, x, y, z, L = s.symbols("a x y z L", real=True)
    v = s.Matrix([x, y, z])
    r2 = v.dot(v)
    q = a*a + r2
    U = a * I2 + i * sum((w * p for w, p in zip(v, pauli)), s.zeros(2))
    same(U.adjugate(), U.H)
    same(U.H * U, q * I2)
    same(U.det(), q)
    R = adjoint(U)
    same(R.conjugate(), R)
    same(R, B.H * symmetric_square(U) * B)
    same(3 - s.trace(R), 4*(1 - a*a) + (q - 1))
    # A fixed forward AP seam sign multiplies the entire hop and does not
    # modify the color map. Check the adjoint hop as well as the forward one.
    for seam in (-1, 1):
        H = s.kronecker_product(s.eye(4), seam * symmetric_square(U))
        K = s.kronecker_product(s.eye(4), seam * R)
        T = s.kronecker_product(s.eye(4), B)
        same(H*T, T*K)
        same(H.H*T, T*K.H)
    gram = ((R - I3).H * (R - I3)).expand()
    rem = (q - 1)**2
    same(gram, rem * I3 + 4 * (r2 * I3 - v*v.T))
    # The two transverse squared singular values coincide. The longitudinal
    # one is zero when q=1. This includes v=0 without dividing by its length.
    same((L * I3 - 4 * (r2 * I3 - v*v.T)).det(), L * (L - 4*r2)**2)
    for sign in (1, -1):
        H = sign * U
        fd = 1 + q - 2*sign*a
        same((H - I2).H * (H - I2), fd * I2)
        same(4 * fd * I3 - gram,
             (4 * (1 - sign*a)**2 - rem) * I3 + 4 * v*v.T)
        # On q=1 the squared operator norms are 2(1-sign*a) and 4(1-a^2).
        f2 = 2 * (1 - sign*a)
        same(4*(1 - a*a), f2*(4 - f2))
        same(4*f2 - 4*(1 - a*a), f2**2)
    cap = s.Rational(1, 120)
    at_cap = (cap**2)*(4 - cap**2)
    same(at_cap, s.Rational(1, 60)**2 - cap**4)
    if not 0 < at_cap < s.Rational(1, 60)**2:
        raise AssertionError("closed cap")
    return str(at_cap)


def pf(M):
    """One signed Pfaffian by expansion on ordered remaining coordinates."""
    same(M.T, -M)

    @lru_cache(None)
    def visit(xs):
        if not xs:
            return s.S.One
        first = xs[0]
        return s.expand(sum(((-1)**(j-1) * M[first, xs[j]] *
                             visit(xs[1:j] + xs[j+1:]) for j in range(1, len(xs))
                             if M[first, xs[j]] != 0), s.S.Zero))

    return visit(tuple(range(M.rows)))


def sourced(M, rows):
    # Sources eta precede all physical fields in the augmented form.
    # Swapping the first field across eta_2 converts the two-row sign.
    full = s.zeros(2).row_join(rows).col_join((-rows.T).row_join(M))
    return pf(full)


def charge_and_rows(B):
    spinJ = s.diag(J, J)
    gamma = s.diag(1, 1, -1, -1)
    Cspin = -spinJ * gamma
    same(spinJ * Cspin, gamma)
    real = s.kronecker_product(Cspin, I3)
    port = s.kronecker_product(Cspin, P)
    T = s.kronecker_product(s.eye(4), B)
    W = T.T
    same(W * port * W.T, real)
    same(W * W.H, s.eye(12))
    same(W.det(), 1)
    same(pf(port), -1)
    same(pf(real), -1)
    # The smallest physical even side has 16 copies of the one-site charge.
    same(pf(s.diag(*([port] * 16))), 1)
    same(pf(s.diag(*([real] * 16))), 1)

    # Deliberately singular algebraic pencil, with one spin pair
    # missing at m=0 in a real color direction mixing x and y.
    a = s.Matrix([3, 4, 0]) / 5
    proj = I3 - a*a.T
    A = real * s.diag(proj, proj, I3, I3)
    same(A.rank(), 10)
    m, t = s.symbols("m t")
    u = s.Matrix([[1, i, 0]])
    v = s.Matrix([[1, 0, 1]])
    rows = s.diag(u, v).row_join(s.zeros(2, 6))
    K = (u*a)[0] * (v*a)[0]
    same(K, (9 + 12*i)/25)
    r = rows * T.H
    same(r * W.T, rows)
    mass = A + m*(real - A)
    raw = A + t*real
    same(pf(mass), -m)
    same(pf(raw), -t*(1+t)**5)
    for M, expected in ((mass, K + (1-K)*m), (raw, (K+t)*(1+t)**4)):
        src_first = sourced(M, rows)
        same(src_first, -expected)
        # The direct two-field convention is the oriented sum over the
        # selected 2-column minors, independently of the augmented form.
        direct = 0
        for j in range(12):
            for k in range(j+1, 12):
                minor = rows[0, j]*rows[1, k] - rows[0, k]*rows[1, j]
                if minor != 0:
                    keep = [a for a in range(12) if a not in (j, k)]
                    direct += (-1)**(j+k-1) * minor * pf(M.extract(keep, keep))
        same(direct, expected)
        in_port = (W.H * M * W.conjugate()).expand()
        same(W * in_port * W.T, M)
        same(pf(in_port), pf(M))
        same(sourced(in_port, r), src_first)
        same(sourced(in_port, r[::-1, :]), -src_first)
        # A complex determinant factor and a singular one-particle map.
        for c in (i, 0):
            V = s.diag(c, *([1]*11)) * W
            same(V.det(), c)
            same(sourced((V * in_port * V.T).expand(), r * V.T), c * src_first)
        if M is mass:
            # This fixture detects the wrong pullback T^T in place of T^dagger.
            wrong = sourced(in_port.subs(m, 0), rows * T.T)
            same(wrong, -K.conjugate())
            if s.expand(wrong + K) == 0:
                raise AssertionError("incorrect row map survived")
    return {"one_site_pf": -1, "side_two_charge_pf": 1,
            "singular_rank": 10, "massless_two_fields": str(K),
            "massless_sources_first": str(-K), "wrong_pullback": str(wrong)}


if __name__ == "__main__":
    B = basis()
    print(json.dumps({"sympy": s.__version__, "det_B": str(B.det()),
                      "ratio_of_Lie_trace_forms": 4,
                      "norm_squared_at_cap": norm_identity(B),
                      "checks": charge_and_rows(B)}, sort_keys=True, indent=2))
