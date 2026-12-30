"""Exact independent cut checks, with no numerical tolerances.

Run python3 -I -B check.py with SymPy 1.14.0. The formal Taylor calculation
tests a two-mode compression only. It does not establish a lattice limit,
control a remainder, or compare partition functions.
"""
from itertools import combinations, product

import sympy as s

if s.__version__ != "1.14.0" or not __debug__:
    raise RuntimeError("Use SymPy 1.14.0 with assertions enabled")

I, eye, zero = s.I, s.eye, s.zeros
sx, sy, sz = s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -I], [I, 0]]), s.diag(1, -1)
pauli = (sx, sy, sz)
# YM.CF.gammaOp convention, constructed from the two spin blocks.
gamma = tuple(s.kronecker_product(sy, m) for m in pauli) + (s.kronecker_product(sx, eye(2)),)
axes = range(4)
for i, j in product(axes, repeat=2):
    assert gamma[i].H == gamma[i]
    assert gamma[i]*gamma[j] + gamma[j]*gamma[i] == 2*int(i == j)*eye(4)
assert gamma[0]*gamma[1]*gamma[2]*gamma[3] == s.diag(1, 1, -1, -1)


def adjoint(g):
    return s.Matrix(3, 3, lambda i, j: (pauli[i]*g*pauli[j]*g.H).trace()/2)


def geometry():
    """SeamChoice, QSeam, CutPath, JetDefs and JetModes conventions."""
    N = s.Symbol("N", integer=True, positive=True)  # physical case N even, N >= 2
    phi, t, h = s.symbols("phi t h", real=True)
    theta = s.pi/N
    assert s.cancel(N**4*(1/N**2)**2) == 1
    assert s.cancel(N**4*(1/N)**2) != 1
    assert s.trigsimp(N**4*(s.sin(phi)**2+s.cos(phi)**2)/N**4) == 1
    for size in (1, 2):
        w0 = -1+size*(1-s.cos(theta))
        r0sq = w0**2 + size*s.sin(theta)**2
        # N=2 is a physical endpoint. N=1 is excluded, with zero sine gap.
        assert (r0sq-w0**2).subs(N, 2) == size
        assert (r0sq-w0**2).subs(N, 1) == 0
        assert s.trigsimp(r0sq-(1+size*(size-1)*(1-s.cos(theta))**2)) == 0
    # Four original AP seams. The seam lifts act by conjugation on x,y,z.
    right, left = I*sy, I*sx
    assert right*left == -left*right
    signs = [-adjoint(right), -adjoint(left)]
    assert signs == [s.diag(1, -1, 1), s.diag(-1, 1, 1)]
    # turn(t*h/2) on the LEFT of the link at a or b, both in R.
    g = s.cos(t*h/2)*eye(2) - I*s.sin(t*h/2)*sy
    for wrap in (False, True):
        U = (-1)**wrap * adjoint(g*(right if wrap else eye(2)))
        fwd, bwd = U.diff(t).subs(t, 0), U.H.diff(t).subs(t, 0)
        assert fwd[:, 2] == s.Matrix([h, 0, 0]) == -bwd[:, 2]
        assert (fwd+bwd)[:, 2] == zero(3, 1)
        assert (fwd-bwd)[:, 2]/2 == s.Matrix([h, 0, 0])
        assert U[2, 2].diff(t, 2).subs(t, 0)/2 == -h**2/2
    # Both orientations, with and without the wrap at the periodic boundary.
    # ±3 also check the sign law away from the chosen first harmonic.
    checked = 0
    for n, d, in_L, wrap in product((1, -1, 3, -3), (-1, 1), (0, 1), (0, 1)):
        shift = n*d*theta*in_L
        stored = phi + n*d*theta*(1-N*wrap)*in_L
        for wave in (s.cos, s.sin):
            assert s.simplify(signs[in_L][0, 0]**wrap*wave(s.expand(stored))
                              - wave(phi+shift)) == 0
            checked += 1
    # At a forward wrap in L the unsigned cosine is the negative of the target.
    wrong = s.cos(s.expand(phi+theta*(1-N)))
    assert s.simplify(wrong+s.cos(phi+theta)) == 0
    assert (wrong-s.cos(phi+theta)).subs(phi, -theta) == -2
    # Paired shifts give the flat Wilson sine and Laplacian coefficients.
    R = lambda z: s.Matrix([[s.cos(z), -s.sin(z)], [s.sin(z), s.cos(z)]])
    for angle in (0, theta, -theta):
        assert eye(2)-(R(angle)+R(-angle))/2 == (1-s.cos(angle))*eye(2)
        assert (R(angle)-R(-angle))/2 == s.sin(angle)*s.Matrix([[0, -1], [1, 0]])
    return checked


def spin_tests():
    """Compare cosine and sine coefficients before any site sum.

    A wave M cos(phi) + Q sin(phi) has coefficient pair (M,Q).
    The difference part of A0 sends it to sin(theta)*(G0 Q,-G0 M).
    G0 is G with the common sin(theta) divided out.
    """
    labels, cases = set(), 0
    for bits in product((0, 1), repeat=3):
        L = {i+1 for i, bit in enumerate(bits) if bit}
        if not L:
            continue
        if len(L) > 2:
            L = set(axes)-L
        a, b = sorted(set(axes)-L)[:2]
        label = tuple(int((i in L) != (j in L)) for i, j in combinations(axes, 2))
        assert label[:3] == bits
        assert not (label[0]*label[5] ^ label[1]*label[4] ^ label[2]*label[3])
        labels.add(label)
        for signs, eta in product(product((-1, 1), repeat=4), (-1, 1)):
            g = tuple(signs[i]*gamma[i] for i in axes)
            g0 = sum((g[i] for i in L), zero(4))
            m, q = g[a], eta*g[b]  # eta reverses the sine harmonic.
            assert m.H*m == q.H*q == eye(4)
            assert m.H*q + q.H*m == zero(4)  # Local Gram = cos² + sin².
            zm, zq = (g0*q).expand(), (-g0*m).expand()
            assert ((g0*zq).expand(), (-g0*zm).expand()) == (-len(L)*m, -len(L)*q)
            k = (m.H*zm).expand()
            assert k == (q.H*zq).expand() == (-eta*g0*g[a]*g[b]).expand()
            assert (m.H*zq + q.H*zm).expand() == zero(4)
            assert (zm, zq) == ((m*k).expand(), (q*k).expand())
            assert k.H == -k and (k*k).expand() == -len(L)*eye(4) and k.det().expand() == len(L)**2
            assert k[0, 2].expand() != 0
            assert k != (-eta*g0*g[b]*g[a]).expand()  # Wrong axis ordering.
            # The normalized constant z and the x waves have disjoint colours.
            assert eye(3)[:, 2].dot(eye(3)[:, 0]) == 0
            cases += 1
    assert len(labels) == 7
    return len(labels), cases


def polar_test():
    """Formal polar series on X,Y through degree two.

    In the second block k = Y†Z = -G gamma_a gamma_b, k† = -k.
    Work over independent r,w with r > |w|, so q = r²-w² > 0.
    Scalar k represents the commutative algebra generated by this block.
    No value of r or w, or particular lattice size, is substituted.
    """
    w, p, z = s.symbols("w p z", real=True)
    r = s.Symbol("r", positive=True)
    k = s.Symbol("k", imaginary=True)
    q = r**2-w**2
    relation = k**2 + q

    def red(x):
        num, den = s.cancel(x).as_numer_denom()
        assert not den.has(k)  # only rational functions of r,w,p,z below
        return s.cancel(s.rem(num, relation, k)/den)

    def mod(M):
        return M.applyfunc(red)

    # Coefficients of t^j, equal to derivative j divided by j!. Arbitrary real p,z in the
    # diagonal quadratic term test independence of the skew response.
    E, X, Y = eye(2), eye(2)[:, 0], eye(2)[:, 1]
    P, Z = X*X.H, Y*k
    A = [s.diag(-1, w+k), s.Matrix([[0, -1], [1, 0]]), s.diag(p, z)]
    assert A[0]*Y == w*Y + Z and mod(A[0]*Z-w*Z+q*Y) == zero(2, 1)
    assert A[1]*X == Y == -A[1].H*X
    assert mod(A[0].H*A[0]) == s.diag(1, r**2)

    def coeff(B, C, j):
        return mod(sum((B[i]*C[j-i] for i in range(j+1)), zero(2)))

    # Solve R² = A†A by Sylvester equations, then U R = A.
    adj = [M.H for M in A]
    root = [s.diag(1, r)]
    U = [A[0]*root[0].inv()]
    for j in (1, 2):
        rhs = coeff(adj, A, j)-sum((root[i]*root[j-i] for i in range(1, j)), zero(2))
        root.append(mod(s.Matrix(2, 2, lambda i, h: rhs[i, h]/(root[0][i, i]+root[0][h, h]))))
        U.append(mod((A[j]-sum((U[i]*root[j-i] for i in range(j)), zero(2)))*root[0].inv()))
    D = [(U[i]+(E if i == 0 else zero(2)))/2 for i in range(3)]
    one_plus = lambda M: [M[0]+E, *M[1:]]
    H = [mod(coeff(root, one_plus(adj), i)+coeff(adj, one_plus(A), i)) for i in range(3)]
    AD = [coeff(adj, D, i) for i in range(3)]
    for i in range(3):
        assert mod(root[i]-root[i].H) == zero(2)
        assert mod(coeff(root, root, i)-coeff(adj, A, i)) == zero(2)
        assert mod(coeff(U, root, i)-A[i]) == zero(2)
        assert mod(coeff([W.H for W in U], U, i)-(E if i == 0 else zero(2))) == zero(2)
        assert mod(H[i]-2*coeff(one_plus(root), AD, i)) == zero(2)
    # Direct and adjoint normalized lifts. Check uniqueness via |D_YY|².
    assert red(D[0][1, 1]*D[0].H[1, 1]-(r+w)/(2*r)) == 0
    c = 1/((1+r)*(r+w))
    u = c*Z
    S2 = -k*(1+2/(r+w))/(2*(1+r)**2)
    for B, expected in ((D, S2), ([M.H for M in D], -S2)):
        assert (B[0]+P)*X == X
        # (B0+P) u + B1 X = 0 determines the normalized lift velocity.
        assert mod((B[0]+P)*u+B[1]*X) == zero(2, 1)
        assert mod((B[0]+P)*(-u)+B[1]*X) != zero(2, 1)
        residual = (X.H*(B[2]*X+B[1]*u))[0]
        assert red(residual-expected) == 0
    assert mod((H[0]+P)*u+H[1]*X) == zero(2, 1)
    assert mod((H[0]+P)*u-root[0]*Y+adj[0]*Y) == zero(2, 1)
    skew = lambda v, f: red((v.H*((A[0]-adj[0])*v+f)-f.H*v)[0])
    test = skew(u, 2*Y)
    assert red(test-4*S2) == red(test+(4*c-2*q*c**2)*k) == 0
    # Generic inequalities below mean not identically equal as rational functions.
    assert all(red(test-bad) != 0 for bad in (0, 2*S2, -4*S2, skew(-u, 2*Y), skew(u, Y)))
    wrong_order = mod(H[1]-2*coeff(AD, one_plus(root), 1))
    assert red(wrong_order[0, 1]-2*(w+1)/(r+1)) == 0
    assert mod(H[0]-coeff(one_plus(root), AD, 0)) != zero(2)
    # A full (1+U) instead of half-overlap leaves the lift velocity unchanged
    # while doubling the unregularized Schur block.
    full = [E+U[0], *U[1:]]
    assert mod((full[0]+P)*u+full[1]*X) == zero(2, 1)
    doubled = (X.H*(full[2]*X+full[1]*u))[0]
    assert red(doubled-2*S2) == 0 and red(doubled-S2) != 0


if __name__ == "__main__":
    seams = geometry()
    labels, cases = spin_tests()
    polar_test()
    print(f"SymPy {s.__version__} exact: {labels} cuts, {cases} signed spin/harmonic cases, "
          f"{seams} symbolic seam continuations")
    print("independent r,w polar coefficients 0..2: right +S2, left -S2, skewTest 4*S2")
    print("wrong orientation, seam, normalization, factor and multiplication order controls passed")
