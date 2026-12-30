"""Exact #1655 gauge-dependent source tests. Run python3 -I -B gauge_checks.py.

Main 2132234d97c878a75827fbc268fe8642d228f42d, relative to n1/research/
  overlap_adjoint_20261205/ward20_current_and_defect.md:34-44,62-72
  overlap_adjoint_20261205/overlap_spin_regulator_dec25.md:19-64,73-100
  overlap_adjoint_20261205/quantitative_normalization.md sections 1-3
  overlap_d11_nonexact_center_flux_20261226/sources.md:44-49,91-104,176-220.

Sparse SU(2) links on a periodic N^4 torus with four AP spin cuts. Gauge
clovers have no spin signs. Check all four oriented fundamental leaves of
each of six planes, compensating binary face signs, exact color covariance,
a proper axis rotation, and the prescribed zero polar matrix at rank loss.
At m=1 the actual D_m = D+m(1-D) is the identity, so all spectator sites
are integrated exactly by their one-field charge Pfaffians. Compare the
corrected top coefficients to the formula of (16). The final average is a
two-atom diagnostic, explicitly NOT Haar integration or an estimate of it.
"""

from functools import lru_cache
from itertools import combinations, product
import sympy as s

N = 32
a = s.Rational(1, 32)
beta = 16
g = 2/s.sqrt(beta)
t = s.Rational(1, 2**16)
origin = (0, 0, 0, 0)
axes = (1, 2, 3, 4)
planes = tuple(combinations(axes, 2))
Id = (1, 0, 0, 0)
pauli = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -s.I], [s.I, 0]]),
         s.diag(1, -1))
T = tuple(-s.I*p/2 for p in pauli)
assert g*g == s.Rational(4, beta)


def eq(x, y):
    diff = x-y
    if isinstance(diff, s.MatrixBase):
        assert all(s.simplify(v) == 0 for v in diff), diff
    else:
        assert s.simplify(diff) == 0, diff


def mat(q):
    return q[0]*s.eye(2) + sum((2*x*A for x, A in zip(q[1:], T)), s.zeros(2))


def adj(q):
    return (q[0], -q[1], -q[2], -q[3])


def sign(q):
    return tuple(-x for x in q)


def mul(p, q):
    u, x, y, z = p
    v, X, Y, Z = q
    return (u*v-x*X-y*Y-z*Z, u*X+v*x+y*Z-z*Y,
            u*Y+v*y+z*X-x*Z, u*Z+v*z+x*Y-y*X)


def turn(j, z):
    # A rational parametrization of one Pauli circle.
    return ((1-z*z)/(1+z*z),) + tuple(
        2*z/(1+z*z) if k == j else 0 for k in range(3))


def step(x, i):
    y = list(x)
    y[abs(i)-1] = (y[abs(i)-1]+(1 if i > 0 else -1)) % N
    return tuple(y)


def loop(U, x, steps):
    start, q = x, Id
    for i in steps:
        y = step(x, i)
        link = U.get((x if i > 0 else y, abs(i)), Id)
        q = mul(q, link if i > 0 else adj(link))
        x = y
    assert x == start
    return q


def leaves(U, i, j, B):
    out = []
    for r, d in ((i, j), (j, -i), (-i, -j), (-j, i)):
        y = origin
        for v in (r, d):
            if v < 0:
                y = step(y, v)
        q = loop(U, origin, (r, d, -r, -d))
        out.append(sign(q) if (y, min(i, j), max(i, j)) in B else q)
    return out


def column(U, i, j, B):
    qs = leaves(U, i, j, B)
    # The original difference of a leaf and its inverse divided by eight.
    F = sum((mat(q)-mat(adj(q)) for q in qs), s.zeros(2))/8
    Y = s.Matrix([-2*s.trace(A*F)/g for A in T])
    eq(Y, s.sqrt(beta)*sum((s.Matrix(q[1:]) for q in qs), s.zeros(3, 1))/4)
    return Y


def clover(U, B=frozenset()):
    cols = []
    for i, j in planes:
        v = column(U, i, j, B)
        eq(v, -column(U, j, i, B))
        cols.append(v)
    return s.Matrix.hstack(*cols)


def field(u, v):
    """One private j-link per leaf of plane i<j at the origin.

    In the middle two leaves the j-link is traversed backwards. These
    nonincident links are all distinct and do not enter any other leaf.
    """
    U = {}
    data = ((0, t), (1, 2*t), (2, u), (0, t), (1, -2*t), (2, v))
    for (i, j), (color, angle) in zip(planes, data):
        right, left = step(origin, i), step(origin, -i)
        q = turn(color, angle)
        for x, r in ((right, q), (left, adj(q)), (step(left, -j), adj(q)),
                     (step(right, -j), q)):
            assert (x, j) not in U
            U[x, j] = r
    assert len(U) == 24
    for (i, j), (color, angle) in zip(planes, data):
        assert leaves(U, i, j, set()) == [turn(color, angle)]*4
    return U


def affected(U):
    # All other positive faces are exactly the identity.
    return {(y, min(i, j), max(i, j)) for x, i in U for j in axes if j != i
            for y in (x, step(x, -j))}


def support(U):
    # At N=32, sin(pi/N) >= 2/N, so the old link-ball radius is 1/3840.
    assert s.Rational(1, 3840) <= s.Rational(2, N*64)
    for q in U.values():
        assert mul(q, adj(q)) == Id
        assert 2-2*q[0] < s.Rational(1, 3840)**2
    faces = affected(U)
    for x, i, j in faces:
        q = loop(U, x, (i, j, -i, -j))
        assert mul(q, adj(q)) == Id
        assert 2-2*q[0] < s.Rational(1, 960)**2
    return len(faces)


def polar(Y, H=None):
    # H is an exact certificate for the unique positive square root of YY^T.
    if Y.rank() < 3:
        return s.zeros(3, 6)
    assert H is not None and H.T == H
    assert all(s.simplify(H[:j, :j].det()).is_positive for j in (1, 2, 3))
    eq(H*H, Y*Y.T)
    P = (H.inv()*Y).applyfunc(s.simplify)
    eq(P*P.T, s.eye(3))
    return P


def root(u, v):
    def y(w):
        return s.sqrt(beta)*2*w/(1+w*w)
    return s.diag(s.sqrt(2)*y(t), s.sqrt(2)*y(2*t),
                  s.sqrt(y(u)**2+y(v)**2))

def transformations(U, Y, H, P):
    # Site changes at the base and at a neighbor. Rotating only the former
    # would not test cancellation of changes to intermediate frames.
    A = tuple(s.Rational(x, 5) for x in (1, 2, 2, 4))
    B = tuple(s.Rational(x, 5) for x in (4, 2, 2, 1))
    assert mul(A, adj(A)) == mul(B, adj(B)) == Id
    gauge = {origin: A, step(origin, -1): B}
    keys = set(U) | {(y, i) for x in gauge for i in axes
                     for y in (x, step(x, -i))}
    rotated = {(x, i): mul(mul(gauge.get(x, Id), U.get((x, i), Id)),
                           adj(gauge.get(step(x, i), Id))) for x, i in keys}
    R = s.Matrix(3, 3, lambda i, j: s.expand(
        -2*s.trace(T[i]*mat(A)*T[j]*mat(A).H)))
    assert R.T*R == s.eye(3) and R.det() == 1
    Yr = clover(rotated)
    eq(Yr, R*Y)
    eq(polar(Yr, R*H*R.T), R*P)

    # A fixed nontrivial coboundary. Compute its positive plaquette values
    # independently of indexing the four based leaves.
    flips = {(step(origin, 1), 2), (step(origin, -1), 3),
             (step(step(origin, -2), -4), 4), (step(step(origin, 3), -4), 4)}
    assert flips <= set(U)
    changed = {e: sign(q) if e in flips else q for e, q in U.items()}
    faces = set()
    for x, i, j in affected(flips):
        boundary = ((x, i), (step(x, i), j), (step(x, j), i), (x, j))
        if sum(e in flips for e in boundary) % 2:
            faces.add((x, i, j))
        q = loop(changed, x, (i, j, -i, -j))
        restored = sign(q) if (x, i, j) in faces else q
        assert restored == loop(U, x, (i, j, -i, -j))
    assert faces and clover(changed) != Y
    eq(clover(changed, faces), Y)
    eq(polar(clover(changed, faces), H), P)

    # Proper quarter turn e1 -> e2, e2 -> -e1. For a reversed direction
    # store the inverse on the translated positive link.
    axis_map = (2, -1, 3, 4)
    turned = {}
    for (x, j), q in U.items():
        y = ((-x[1]) % N, x[0], x[2], x[3])
        d = axis_map[j-1]
        turned[(y if d > 0 else step(y, d), abs(d))] = q if d > 0 else adj(q)
    Omega = s.zeros(6)
    for k, (i, j) in enumerate(planes):
        r, d = axis_map[i-1], axis_map[j-1]
        l = planes.index(tuple(sorted((abs(r), abs(d)))))
        Omega[k, l] = (-1 if r*d < 0 else 1)*(-1 if abs(r) > abs(d) else 1)
    assert Omega*Omega.T == s.eye(6) and Omega.det() == 1
    Yt = clover(turned)
    eq(Yt, Y*Omega)
    eq(polar(Yt, H), P*Omega)
    return Yr, R*P


def discontinuity():
    u = s.Symbol("u", positive=True)
    Y = clover(field(u, u))
    P = polar(Y, root(u, u))
    Y0 = clover(field(s.S.Zero, s.S.Zero))
    eq(Y.subs(u, 0), Y0)
    assert Y0.rank() == 2 and Y0[:, 0] != s.zeros(3, 1)
    # P is constant on the whole positive parameter ray, even as u -> 0.
    assert u not in P.free_symbols
    assert P[:, 0].dot(P[:, 0]) == s.Rational(1, 2)
    assert polar(Y0) == s.zeros(3, 6)
    # Dropping only the vanishing singular direction gives a different tag.
    assert Y0.T*(Y0*Y0.T).pinv()*Y0 != polar(Y0).T*polar(Y0)


@lru_cache(None)
def pf(A):
    if A.rows == 0:
        return s.S.One
    value = s.S.Zero
    for j in range(1, A.rows):
        if A[0, j] != 0:
            keep = [i for i in range(1, A.rows) if i != j]
            value += (-1)**(j-1)*A[0, j]*pf(A.extract(keep, keep))
    return s.simplify(value)


# Charge in actual spin then color order, positive quadratic exponent.
J = s.Matrix([[0, 1], [-1, 0]])
Cs = -s.diag(J, J)*s.diag(1, 1, -1, -1)
C = s.kronecker_product(Cs, s.eye(3))
assert C.T == -C and C*(-C) == s.eye(12)
assert pf(s.ImmutableMatrix(C)) == -1


def balanced(tag):
    # f(X)=(a/16) max(1-4|X|^2/a^2,0)^2 on the compact chart. Only
    # the origin is sampled. This C^1 profile has gradient norm <= 1/2.
    col = tag[:, planes.index((1, 4))]
    spin = s.eye(4)
    v = a**2*(a/16)*s.kronecker_product(spin, col.T)
    E = v[[0, 1], :]
    O = J*E
    F = E/s.sqrt(a)
    W = O*s.sqrt(a)
    M = F*(-C)*W.T
    H = s.simplify(a**4*(a/16)**2*col.dot(col))
    eq(M, H*s.eye(2))
    eq(F*(-C)*F.T, H*J/a)

    def read(k, correction):
        # Variables xi, eta, lambda in that order. At m=1 the moving
        # force FD_m is F. Equation contact alone gets the minus sign.
        rows = F[:k, :].col_join(W[:k, :])
        U = s.zeros(2*k)
        U[:k, :k] = -correction*F[:k, :]*(-C)*F[:k, :].T
        A = U.row_join(rows).col_join((-rows.T).row_join(C))
        assert A.T == -A
        # Site orientation is negative; all spectator sites combined
        # also contribute -1. The full unsquared vacuum at m=1 is +1.
        return (-1)**(N**4-1)*pf(s.ImmutableMatrix(A))

    eq(read(0, 1), 1)
    eq(read(1, 1), H)
    eq(read(2, 1), -H**2)
    eq(read(2, 0), 0)
    return H


def quadrature(left, right, name):
    # Equal atomic probabilities at two actual fields. Never claim these
    # are probabilities of singleton fields under Haar. At m=1 p_1=1.
    A, B = balanced(left), balanced(right)
    assert A == 0 and B > 0
    mean = (A+B)/2
    integrated = -(A**2+B**2)/2
    extracted = -mean**2
    eq(extracted-integrated, (B-A)**2/4)
    assert integrated < extracted
    print(f"{name}: atomic k=2 coefficient={integrated}, from mean M={extracted}")


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    # Bilinear check of the quaternion implementation in the Pauli basis.
    basis = tuple(tuple(int(i == j) for j in range(4)) for i in range(4))
    for p, q in product(basis, repeat=2):
        eq(mat(mul(p, q)), mat(p)*mat(q))
        eq(mat(adj(p)), mat(p).H)
    left, right = field(s.S.Zero, t), field(t, t)
    print("N=32, face superset sizes", support(left), support(right))
    A, B = clover(left), clover(right)
    assert A.rank() == B.rank() == 3
    P, Q = polar(A, root(s.S.Zero, t)), polar(B, root(t, t))
    Yr, Pr = transformations(right, B, root(t, t), Q)
    eq(balanced(Yr), balanced(B))
    eq(balanced(Pr), balanced(Q))
    discontinuity()
    quadrature(A, B, "Y")
    quadrature(P, Q, "polar")
    print("PASS: 24 leaves, center pullback, color and axis rotations, rank loss")
    print("PASS: mass-one source minors and two-atom quadrature only")


if __name__ == "__main__":
    main()
