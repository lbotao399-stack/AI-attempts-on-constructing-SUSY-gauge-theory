"""Exact polynomial checks for one adjoint Majorana field.

Run python3 -I -B check.py with SymPy 1.14.0. The identity-link N=2
calculation uses all four antiperiodic cuts. The other examples are finite
matrix tests of the hypotheses in spectral_mass.md §§1–3. They do not
claim a lattice realization, an index theorem or any estimate on a sector.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, product
import json
import sympy as s

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

m, x, y, t = s.symbols("m x y t")
I = s.I
J = s.Matrix([[0, 1], [-1, 0]])
K = s.diag(J, J)
G = s.diag(1, 1, -1, -1)
C = -K * G
kron = s.kronecker_product


def eq(a, b):
    gap = a - b
    for v in list(gap) if isinstance(gap, s.MatrixBase) else [gap]:
        if s.expand(v) != 0:
            raise AssertionError(v)


def pf(A):
    """Ordered first-row expansion. No pivots, square roots or division."""
    n = A.rows
    assert n == A.cols and n % 2 == 0
    eq(A.T, -A)

    @lru_cache(None)
    def visit(indices):
        if not indices:
            return s.S.One
        i, *tail = indices
        return s.expand(sum(
            (-1)**j * A[i, k] * visit(tuple(tail[:j] + tail[j+1:]))
            for j, k in enumerate(tail) if A[i, k] != 0
        ))

    return visit(tuple(range(n)))


def free_ap():
    """One actual identity-link fixture. Sites, spin and color appear in that order."""
    sites = list(product((0, 1), repeat=4))
    momenta = list(product((-1, 1), repeat=4))
    F = s.Matrix(16, 16, lambda a, b:
                 I**sum(u*v for u, v in zip(sites[a], momenta[b])) / 4)
    eq(F.H * F, s.eye(16))
    # F^T F pairs opposite momenta. Its determinant checks the bilinear
    # change of variables for all twelve components per site.
    eq(F.T * F, s.eye(16)[:, ::-1])
    eq(F.det(method="domain-ge")**12, 1)
    for axis in range(4):
        shift = s.zeros(16)
        for a, u in enumerate(sites):
            v = list(u)
            v[axis] ^= 1
            shift[a, sites.index(tuple(v))] = (-1)**u[axis]
        eq(shift**2, -s.eye(16))
        eq(shift * F, F * s.diag(*(I*p[axis] for p in momenta)))

    # Build the Euclidean Clifford matrices from Pauli matrices.
    X, Y, Z = s.Matrix([[0, 1], [1, 0]]), -I*J, s.diag(1, -1)
    gamma = [kron(Y, a) for a in (X, Y, Z)] + [kron(X, s.eye(2))]
    eq(s.prod(gamma), G)
    g = lambda p: sum((j*a for j, a in zip(p, gamma)), s.zeros(4))
    a = (1 + 3/s.sqrt(13)) / 2
    b = 1/s.sqrt(13)
    eq(a*a + b*b, a)
    eq((a+I*b)*(a-I*b), a)
    u, v = m + (1-m)*a, (1-m)/(2*s.sqrt(13))
    q = a + (1-a)*m**2
    eq(u*u + 4*v*v, q)

    # H0 = 3 + i gamma.p, H^2 = 13. The determinant below comes
    # from 4 by 4 spin matrices before introducing the three colors.
    for p in momenta:
        H = G * (3*s.eye(4) + I*g(p))
        eq(H.H, H)
        eq(H**2, 13*s.eye(4))
        D = (s.eye(4) + G*H/s.sqrt(13))/2
        eq(m*s.eye(4) + (1-m)*D, u*s.eye(4) + I*v*g(p))
        eq(D.charpoly(t).as_expr(), ((t-a)**2+b*b)**2)
        eq((x*s.eye(4)+I*y*g(p)).det(), (x*x+4*y*y)**2)

    # Reordering momentum blocks of length 12 preserves the orientation.
    # Perform the full ordered Pfaffian on each paired block. x,y are
    # independent here, before the mass substitution x=u and y=v.
    pair_pfs = []
    for p, opposite in zip(momenta[:8], reversed(momenta[8:])):
        assert all(i == -j for i, j in zip(p, opposite))
        L = kron(C*(x*s.eye(4) + I*y*g(p)), s.eye(3))
        R = kron(C*(x*s.eye(4) + I*y*g(opposite)), s.eye(3))
        block = s.zeros(24)
        block[:12, 12:] = R
        block[12:, :12] = L
        direct = pf(block)
        eq(direct, (x*x+4*y*y)**6)
        pair_pfs.append(s.factor(direct))
    # Eight factors represent exactly 16*4*3 real-space coordinates.
    # The positive imaginary eigenvalue has multiplicity 16*2*3 = 96.
    assert len(pair_pfs) == 8
    eq(pair_pfs[0].subs({x: u, y: v}), q**6)
    assert s.prod(pair_pfs) == (x*x+4*y*y)**48
    assert 2*8*6 == 16*2*3 == 96
    assert a > 0 and 1-a > 0
    return {"ap_shifts": 4, "slots": 192, "paired_pfaffians": 8,
            "nonreal_multiplicity_each": 96, "vacuum_factor_exponent": 48}


def quartet(p, q):
    """Zero and one in either chirality or a rational point on the overlap circle."""
    if p in (0, 1) and q in (0, 1):
        return s.diag(p, p, q, q)
    a, b = s.Rational(p*p, p*p+q*q), s.Rational(p*q, p*p+q*q)
    return kron(s.Matrix([[a, b], [-b, a]]), s.eye(2))


def test_site(D, padding):
    """A 12-slot test block, plus 15 identity blocks for even-volume orientation.

    Padding is algebraic. The synthetic matrices do not claim to be lattice kernels.
    """
    eye = s.eye(12)
    chir, spin, charge = (kron(M, s.eye(3)) for M in (G, K, C))
    A = chir * spin
    sign = chir*(2*D-eye)
    eq(sign.H, sign)
    eq(sign**2, eye)
    eq(D.H, chir*D*chir)
    eq(D.H*D, D*D.H)
    eq(D*spin, spin*D.conjugate())
    eq(A*A.conjugate(), -eye)
    eq(D*A, A*D.T)
    # Compute eigenvalues independently of the block recipe.
    eigen = D.eigenvals()
    assert sum(eigen.values()) == 12
    n0 = 12-D.rank()
    assert n0 == eigen.get(0, 0) and n0 % 2 == 0
    nplus = 6-D[:, :6].rank()
    nminus = 6-D[:, 6:].rank()
    assert nplus+nminus == n0 and nplus % 2 == nminus % 2 == 0
    index = (chir*(eye-D)).trace().expand()
    assert index == nplus-nminus
    spectral = m**(n0//2)
    for z, count in eigen.items():
        assert count % 2 == 0 and count == eigen[s.conjugate(z)]
        eq((2*z-1)*(2*s.conjugate(z)-1), 1)
        if s.im(z) > 0:
            w = s.expand(z*s.conjugate(z))
            assert 0 < w < 1
            spectral *= (w+(1-w)*m**2)**(count//2)

    Dm = m*eye + (1-m)*D
    direct = s.expand(pf(charge*Dm)*padding)
    eq(direct, spectral)
    eq(Dm.det(method="domain-ge"), direct**2)
    eq(direct.subs(m, 1), 1)
    eq(direct.subs(m, 0), pf(charge*D)*padding)
    eq(direct.subs(m, -m), (-1)**((nplus-nminus)//2 % 2)*direct)
    polynomial = s.Poly(direct, m, domain=s.QQ)
    assert polynomial.degree() <= 6
    assert min(d[0] for d in polynomial.monoms()) == n0//2
    assert all(c >= 0 for c in polynomial.all_coeffs())
    assert sum(polynomial.all_coeffs()) == 1
    for mass in (s.Rational(1, 3), 1, 2):
        val = polynomial.eval(mass)
        assert 0 < min(1, mass**6) <= val <= max(1, mass**6)
    return direct, n0, int(index)


def synthetic():
    recipes = [(0, 0), (0, 1), (1, 0), (1, 1), (1, 2), (2, 3), (3, 2)]
    blocks = [quartet(*pair) for pair in recipes]
    # From color-major diagonal blocks to the spin-major order.
    order = [4*c+j for j in range(4) for c in range(3)]
    charge = kron(C, s.eye(3))
    assert pf(charge) == -1
    padding = pf(charge)**15
    nullities, indices = set(), set()
    examples = {}
    for case in combinations_with_replacement(range(len(recipes)), 3):
        D = s.diag(*(blocks[j] for j in case)).extract(order, order)
        direct, nullity, index = test_site(D, padding)
        nullities.add(nullity)
        indices.add(index)
        examples[case] = direct
    assert nullities == set(range(0, 13, 2)) and indices == set(range(-6, 7, 2))
    # Break the visible direct-sum structure with a complex unitary that
    # preserves the real structure, charge and chirality.
    c = (3+4*I)/5
    R = s.eye(3) - 2*s.ones(3)/3
    V = s.diag(c, I, 1)*R
    U = s.diag(V, V.conjugate(), R, R)
    eq(U.H*U, s.eye(12))
    eq(U.T*charge*U, charge)
    eq(U.det(), 1)
    D = s.diag(blocks[1], blocks[4], blocks[5]).extract(order, order)
    mixed = (U*D*U.H).expand()
    assert mixed != mixed.conjugate()
    eq(test_site(mixed, padding)[0], examples[1, 4, 5])
    # Repeated conjugate pair with multiplicity six at each point.
    q = (1+4*m**2)/5
    eq(examples[4, 4, 4], q**3)
    assert examples[4, 4, 4].subs(m, 0) not in (q.subs(m, 0), q.subs(m, 0)**6)
    eq(examples[0, 0, 0], m**6)
    eq(examples[3, 3, 3], 1)
    eq(examples[1, 3, 3], m)
    eq(examples[2, 3, 3], m)
    assert examples[1, 3, 3].subs(m, -1) == -1
    return {"ordered_site_tests": len(examples), "complex_mixed_tests": 1,
            "kernel_dimensions": sorted(nullities), "indices": sorted(indices)}


def adversaries():
    # Conjugate pairing and the circle without even multiplicity.
    A = s.Matrix([[1, 1], [-1, 1]])/2
    L = s.diag(1, -1)
    eq(L*A*L, A.H)
    eq((2*A-s.eye(2)).H*(2*A-s.eye(2)), s.eye(2))
    assert set(A.eigenvals().values()) == {1}
    det = (m*s.eye(2)+(1-m)*A).det()
    eq(det, (1+m*m)/2)
    assert s.gcd(det, s.diff(det, m)) == 1
    assert (J*A).T != -J*A
    # An even nonreal eigenspace alone does not give a real Pfaffian.
    z = (1+I)/2
    eq(pf((m+(1-m)*z)*J), m+(1-m)*z)
    assert s.im(z) != 0
    # Dropping the circle permits a positive real mass root.
    D = s.diag(-1, -1, 1, 1)
    eq(-pf(C*(m*s.eye(4)+(1-m)*D)), 2*m-1)
    # The determinant alone cannot select the ordered Pfaffian sign.
    P = s.eye(4)[:, [1, 0, 2, 3]]
    eq((P.T*C*P).det(), C.det())
    eq(pf(P.T*C*P), -pf(C))
    # Counting the zero and one eigenvalues as conjugate pairs fails.
    # Their two-dimensional Kramers subspaces supply m and 1, once each.
    eq(-pf(C*(m*s.eye(4)+(1-m)*quartet(0, 1))), m)
    assert s.sqrt((m*m).subs(m, -1)) != m.subs(m, -1)
    return {"odd_pair_multiplicity": 1, "unpaired_nonreal": 1, "off_circle": 1,
            "orientation_reversal": 1, "negative_mass_branch": 1}


if __name__ == "__main__":
    print(json.dumps({"sympy": s.__version__, "identity_link_N2": free_ap(),
                      "synthetic": synthetic(), "adversaries": adversaries()},
                     sort_keys=True))
