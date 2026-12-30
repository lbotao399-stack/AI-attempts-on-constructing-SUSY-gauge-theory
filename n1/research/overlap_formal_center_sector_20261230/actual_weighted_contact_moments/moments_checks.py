"""Independent exact checks for D11 F. Run python3 -I -B moments_checks.py.

Main 2132234d97c878a75827fbc268fe8642d228f42d, under n1/research/
  overlap_d11_nonexact_center_flux_20261226/sources.md, sections 2 and 3
  overlap_d11_nonexact_center_flux_20261226/anchors.md, conventions
  overlap_adjoint_20261205/ward20_current_and_defect.md, equation (1)
  overlap_adjoint_20261205/gauge_weight.md, section 1
  overlap_adjoint_20261205/measure_and_chiral.md, sections 1 and 2
  overlap_adjoint_20261205/spectral_mass.md, section 2.

Only the coherent field construction is used as a deterministic witness.
Its fields have B=0. They are actual periodic SU(2) links, with four AP
fermion seams. The signed mixed minors are the source-order ones, after
the negative equation contact in (16). No extra Pfaffian is introduced.

The discrete measures below are adversarial quadratures, never Haar.
Symbolic c_h means [m^h]p_m at the selected parity h, not a pointwise
division. h=1 is tested algebraically and is not assigned to a B=0 field.
There is no estimate here of Haar probabilities, a limit or a denominator
in an unexamined sector.
"""

from itertools import combinations, permutations, product

import sympy as s

if not __debug__:
    raise RuntimeError("Enable asserts")

I, rat = s.I, s.Rational
axes = range(4)
planes = tuple(combinations(axes, 2))
one = s.eye(2)
pauli = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -I], [I, 0]]), s.diag(1, -1))
gen = [-I*A/2 for A in pauli]
e1, e2, e3 = [s.eye(3)[:, i] for i in range(3)]
z = rat(1, 64)
c, u = (1-z*z)/(1+z*z), 2*z/(1+z*z)
t = 2*c*c*u*u
assert c*c + u*u == 1 and 2*u*u < rat(1, 240)
b = s.Symbol("b", positive=True)  # b = sqrt(beta), g = 2/b


def eq(x, y):
    a = x-y
    if isinstance(a, s.MatrixBase):
        assert all(s.simplify(v) == 0 for v in a), a
    else:
        assert s.simplify(a) == 0, a


def coeff(A):
    return s.Matrix([s.expand(-2*s.trace(T*A)) for T in gen])


def field(directions):
    """Constant links c I + 2u n.t, except identity in the free axis."""
    links = [one if n is None else c*one + 2*u*sum(
        (n[i]*gen[i] for i in range(3)), s.zeros(2)) for n in directions]
    for A in links:
        eq(A.det(), 1)
        eq(A*A.H, one)
    Y = s.zeros(3, 6)
    for p, (i, j) in enumerate(planes):
        A, B = links[i], links[j]
        word = [A, B, A.H, B.H]
        F = s.zeros(2)
        for h in range(4):
            G = s.prod(word[h:]+word[:h]).applyfunc(s.expand)
            # Both bumps at Q=I are strictly positive, for every face.
            chord2 = s.expand(2-G.trace())
            assert 0 <= chord2 <= (2*u*u)**2 < rat(1, 240)**2
            F += (G-G.H)/8
        Y[:, p] = coeff(F)*b/2
        ni, nj = directions[i], directions[j]
        expected = s.zeros(3, 1) if ni is None or nj is None else ni.cross(nj)
        eq(Y[:, p], t*b*expected)
    return links, Y


def polar(Y):
    """The first color is decoupled for these fields. Certify the full
    positive square root, with the entire singular branch set to zero."""
    K = (Y*Y.T).applyfunc(s.simplify)
    if not K.det():
        return s.zeros(3, 6)
    assert K[0, 1] == K[0, 2] == 0
    B = K[1:, 1:]
    d = s.sqrt(B.det())
    H = s.diag(s.sqrt(K[0, 0]), (B+d*one)/s.sqrt(B.trace()+2*d))
    assert H.T == H and all(s.simplify(H[:i, :i].det()).is_positive for i in (1, 2, 3))
    eq(H*H, K)
    P = (H.inv()*Y).applyfunc(s.simplify)
    eq(P*P.T, s.eye(3))
    return P


def ap_check(links, free):
    """Exact Wilson block check at all 16 four-AP momenta of side two.

    All even sides: the free shift has eigenvalues exp(ip) where
    p=(2l+1)pi/N and sin p is nonzero. The other shifts preserve the block.
    Set q=sin p and B=gamma_free H0 - i q. Hermiticity of B follows since
    gamma_free anticommutes with every other gamma, the differences are
    skew and all spin matrices commute with the shifts. Thus H0^* H0 =
    B^2+q^2. For D=(1+H0 |H0|^-1)/2 the Hermitian imaginary part of
    gamma_free D is (q/2)(B^2+q^2)^(-1/2), definite on this block.
    The support bound ||H0||<=13 gives sigma_min(D)>=|q|/26 there.
    In particular c_0>0 by the oriented spectral mass law. This argument
    uses the free AP axis and says nothing about an arbitrary background.
    """
    assert links[free] == one
    zero = s.zeros(2)
    blocks = [-I*A for A in pauli]+[one]
    gamma = [s.kronecker_product(s.BlockMatrix([[zero, a], [a.H, zero]]).as_explicit(),
                                 s.eye(3)) for a in blocks]
    ad = [s.Matrix.hstack(*(coeff(A*T*A.H) for T in gen)) for A in links]
    for R in ad:
        eq(R.T*R, s.eye(3))
        eq(R.det(), 1)
    E = s.eye(12)
    inc = {}
    for i, eps in product(axes, (-1, 1)):
        S = I*eps*s.kronecker_product(s.eye(4), ad[i])
        inc[i, eps] = E-(S+S.H)/2+gamma[i]*(S-S.H)/2
    for signs in product((-1, 1), repeat=4):
        H0 = sum((inc[i, signs[i]] for i in axes), -E)
        q = signs[free]
        B = gamma[free]*H0-I*q*E
        eq(B.H, B)
        assert (H0.H*H0-B*B-q*q*E).applyfunc(s.expand) == s.zeros(12)


def profile_check():
    """f(X) = prod_i (1-X_i^2)_+^2 / 32, a single fixed compact C^1 profile.
    Its supremum plus the sum of four derivative suprema is <=17/32.
    Place [-1,1]^4 inside the lift with a positive margin. For n=1/a
    even, each inner interval |j|<=n/2 has n+1 sites. Thus the physical
    sum a^4 sum_x f(ax)^2 = r_n^4/32^2 is bounded below by (3/4)^16/32^2
    and above by (2+1/n)^4/32^2, independent of the larger torus side.
    """
    n, j = s.symbols("n j", integer=True, positive=True)
    exact = (1+2*s.summation((1-(j/n)**2)**4, (j, 1, n)))/n
    eq(exact, rat(256, 315)+16/(63*n**6)-1/(15*n**8))
    for n0 in (32, 96, 288):
        r = sum((1-rat(j0, n0)**2)**4 for j0 in range(-n0, n0+1))/n0
        eq(exact.subs(n, n0), r)
        assert rat(3, 4)**4 < r < 2+rat(1, n0)
    return exact.subs(n, 32)**4/32**2


J = s.Matrix([[0, 1], [-1, 0]])
C = -s.diag(J, J)*s.diag(1, 1, -1, -1)
K = -C
assert K*C == s.eye(4) and C.T == -C
basis = [s.eye(4)[:, i] for i in axes]
ordinary = [basis[1], -basis[0], -basis[3], basis[2]]


def mixed(f, g, h, j, envelope):
    """Constant spin and color columns with common profile f0.
    envelope is a^4 sum f0(ax)^2. The reciprocal row dilations cancel.
    """
    e = s.kronecker_product(f.T, h.T)
    o = s.kronecker_product(g.T, j.T)
    return envelope*(e*s.kronecker_product(K, s.eye(3))*o.T)[0]


def source(M):
    """Extract xi_1 ... xi_k eta_1 ... eta_k from exp(xi^T M eta).
    Permuting the even pairs cancels the 1/k!, then count odd crossings.
    """
    k = M.rows
    assert k == M.cols
    total = 0
    for perm in permutations(range(k)):
        word = [j for i in range(k) for j in (i, k+perm[i])]
        inv = sum(x > y for x, y in combinations(word, 2))
        total += (-1)**inv*s.prod(M[i, perm[i]] for i in range(k))
    eq(total, (-1)**(k*(k-1)//2)*M.det())
    return total


def coherent_tests(fields, envelope):
    Y, P = fields[0]
    eq(Y, t*b*P)
    for kind, (r, q) in enumerate(((0, 0), (0, 1), (1, 1))):
        A = envelope*(t*b)**(2-kind)
        for i, tags in enumerate(fields[:2]):
            h, j = tags[r][:, 0], tags[q][:, 0]
            M = s.Matrix(2, 2, lambda k, l: mixed(basis[k], ordinary[l], h, j, envelope))
            eq(M, (1-i)*A*s.eye(2))
            eq(source(M[:1, :1]), (1-i)*A)
            eq(source(M), -(1-i)*A**2)
    for i, (Y, P) in enumerate(fields):
        eq(Y[:, 0].dot(Y[:, 1]), (0, 0, rat(3, 5), -rat(3, 5))[i]*(b*t)**2)
        eq(P[:, 0].dot(P[:, 1]), 0)


def weight_tests():
    """Raw quadrature weights q_i include the gauge density but no c_h.
    Test [m^h] at h=0,1 on an arbitrary parity jet.
    """
    m = s.Symbol('m')
    c0, c1 = s.symbols('c_A c_B', nonnegative=True)
    q0, q1 = s.symbols('q_A q_B', positive=True)
    l0, l1 = s.symbols('L_A L_B')  # common scalar spectator
    tail = s.symbols('d_A d_B')
    A, B = s.symbols('H_A H_B', real=True)
    w0, w1 = q0*c0, q1*c1
    Z = w0+w1
    for h in (0, 1):
        p = [m**h*(ci+m**2*di) for ci, di in zip((c0, c1), tail)]
        eq(s.expand(q0*p[0]+q1*p[1]).coeff(m, h), Z)
        for k in (1, 2):
            x, y = [source(s.eye(k)*v) for v in (A, B)]
            local = s.expand(q0*l0*x*p[0] + q1*l1*y*p[1])
            R = local.coeff(m, h)
            eq(R, w0*l0*x+w1*l1*y)
            if h == 1:
                eq(local.subs(m, 0), 0)
            eq(R.subs({c0: 0, c1: 0}), 0)  # no normalized reading
            # This is a rational identity on Z>0. Never normalize by ∫L.
            eq(R/Z, (w0/Z)*l0*x+(w1/Z)*l1*y)
            eq(R.subs(c0, 0), w1*l1*y)
    # For L=1 and real scalar diagonal probes, R2 = -E_raw[H^2].
    R1, R2 = w0*A+w1*B, -w0*A**2-w1*B**2
    eq(-Z*R2-R1**2, w0*w1*(A-B)**2)
    eq(-R2/Z-(R1/Z)**2, w0*w1*(A-B)**2/Z**2)
    # General two-pair minor, including the off-diagonal covariance.
    X = s.Matrix(2, 2, s.symbols('x:4'))
    Y = s.Matrix(2, 2, s.symbols('y:4'))
    R2 = w0*source(X)+w1*source(Y)
    eq(Z*R2+(w0*X+w1*Y).det(), -w0*w1*(X-Y).det())


def doubled_tests(fields, envelope):
    """Recover the exact weighted L^2 error for complex spin profiles by
    summing 16 scalar-channel two-pair readings on opposite spin blocks.
    The negative fourth spin direction compensates K[2,3] = -1. The
    bilinear contact itself never conjugates a test row.
    """
    f = s.Matrix([1+I, 2, I, 1-I])/8
    g = s.Matrix([I, 2-I, 1-2*I, -1])/8
    vals, squares = [], []
    for Y, P in fields:
        h, j = Y[:, 0].subs(b, 4), P[:, 0]
        x = mixed(f, g, h, j, envelope)
        pieces = [(f[i], (K*g)[i]) for i in axes]
        two = 0
        for (r, s1), (v, w) in product(pieces, repeat=2):
            E = [r*basis[0], s.conjugate(v)*basis[2]]
            O = [s1*basis[1], -s.conjugate(w)*basis[3]]
            M = s.Matrix(2, 2, lambda i, k: mixed(E[i], O[k], h, j, envelope))
            assert M[0, 1] == M[1, 0] == 0
            two += source(M)
        vals.append(s.expand(x))
        squares.append(s.expand(-two))
        eq(-two, x*s.conjugate(x))
    assert vals[0].as_real_imag()[1] != 0 and vals[1] == 0
    w = [2, 5, 3, 0]  # synthetic effective weights
    Z = sum(w)
    target = (3-I)*vals[0]/5
    R1 = sum(v*x for v, x in zip(w, vals))
    err = [s.expand(x-target) for x in vals]
    lhs = sum(v*abs(x)**2 for v, x in zip(w, err))
    rhs = sum(v*y for v, y in zip(w, squares))-2*s.re(s.conjugate(target)*R1)+Z*abs(target)**2
    eq(lhs, rhs)
    eq(lhs/Z, rhs/Z)
    # Complex spectators attaining the raw L^1 error. Test exact matches.
    for tau in (target, vals[0]):
        diff = [s.expand(x-tau) for x in vals]
        L = [s.conjugate(x)/abs(x) if x != 0 else 0 for x in diff]
        assert all(abs(z0) <= 1 for z0 in L)
        sharp = sum(v*abs(x) for v, x in zip(w, diff))
        eq(sum(v*l*x for v, l, x in zip(w, L, diff)), sharp)
        assert s.simplify(sharp**2-Z*sum(v*abs(x)**2 for v, x in zip(w, diff))) <= 0


def rare_fields(fields):
    """Three actual untwisted fields with synthetic masses. For beta>=1,
    b=sqrt(beta), probabilities (1-b^-5,b^-5/2,b^-5/2) are nonnegative.
    Choose base masses via cross-products, with no pointwise division.
    """
    v = s.symbols('v:3', positive=True)  # v_i = rho(U_i) c_0(U_i)
    p = (1-b**-5, b**-5/2, b**-5/2)
    q = [p[i]*s.prod(v[j] for j in range(3) if i != j) for i in range(3)]
    Z = s.prod(v)
    weights = [q[i]*v[i] for i in range(3)]
    eq(sum(weights), Z)
    envelope = s.Symbol('envelope', positive=True)
    A = envelope*rat(3, 5)*t**2
    vals = []
    for i in (0, 2, 3):
        Y = fields[i][0]
        M = s.Matrix(3, 3, lambda j, k: mixed(
            basis[j], ordinary[k], Y[:, 0], Y[:, 1], envelope))
        eq(M, M[0, 0]*s.eye(3))
        vals.append(M[0, 0])
        for k in (1, 2, 3):
            eq(source(M[:k, :k]), (1, -1, -1)[k-1]*M[0, 0]**k)
    eq(sum(w*x for w, x in zip(weights, vals)), 0)
    for r in (1, 2, rat(5, 2), 3):
        raw = sum(w*abs(x)**r for w, x in zip(weights, vals))
        eq(raw, Z*A**r*b**(2*r-5))
    # Same sign spectator for every k. It detects the cubic source.
    eq(-sum(w*s.sign(x)*x**3 for w, x in zip(weights, vals)), -Z*A**3*b)


def main():
    envelope = profile_check()
    fields = []
    for ns in ((e1, e2, e3, None), (None, e1, e2, e3),
               (e1, e2, (3*e2+4*e3)/5, None), (e1, e2, (-3*e2+4*e3)/5, None)):
        U, Y = field(ns)
        P = polar(Y)
        assert P.rank() == 3
        fields.append((Y, P))
        ap_check(U, ns.index(None))
    _, low = field((e1, e2, None, None))
    assert low.rank() == 1 and polar(low) == s.zeros(3, 6)
    print("PASS: positive collar, 4 full-rank fields, rank-loss branch, 64 AP Wilson blocks")
    coherent_tests(fields, envelope)
    weight_tests()
    print("PASS: fixed profile, YY/YP/PP signs, two parity jets and both normalizations")
    doubled_tests(fields, envelope)
    rare_fields(fields)
    print("PASS: 16-channel L2, spectator L1, synthetic 5/2 endpoint and cubic obstruction")
    print("Synthetic quadratures only. No Haar probability or moment estimate.")


if __name__ == "__main__":
    main()
