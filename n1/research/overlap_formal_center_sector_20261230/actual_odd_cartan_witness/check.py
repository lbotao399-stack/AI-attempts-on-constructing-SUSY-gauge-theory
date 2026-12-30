"""Independent exact checks for anchors.md §2, MagneticLift and CartanPhase.

Run with python3 -I -B check.py, SymPy 1.14.0. The lattice tests use
integers for half-angles in units pi/N². They neither infer nullity
nor compare weights in distinct flux classes.
"""
from itertools import combinations, permutations, product

import sympy as s

if not __debug__ or s.__version__ != "1.14.0":
    raise RuntimeError("Use Python assertions and SymPy 1.14.0")

axes = range(4)
pairs = list(combinations(axes, 2))
oriented = list(permutations(axes, 2))
charges = (-2, 2, 0)  # exponents multiplying i times the half-angle
I, eye, kron = s.I, s.eye, s.kronecker_product


def pf(A):
    """Laplace expansion in the supplied ordering, with no square roots."""
    if A.rows == 0:
        return 1
    total = 0
    for j in range(1, A.rows):
        if A[0, j] != 0:
            ids = [i for i in range(1, A.rows) if i != j]
            total += (-1)**(j+1)*A[0, j]*pf(A.extract(ids, ids))
    return total


def lifts():
    odd = []
    naive_fails = 0
    for label in product((0, 1), repeat=6):
        a, b, c, d, e, f = label
        x, y = a*f, b*e
        h = (x-y+c*d) % 2
        signed = (a, b if x else -b, -c if x != y else c, d, e, f)
        upper = s.zeros(4)
        for (i, j), v in zip(pairs, signed):
            upper[i, j] = v
        M = upper-upper.T
        assert M.T == -M and pf(M) == h and M.det() == h*h
        assert tuple(int(M[i, j]) % 2 for i, j in pairs) == label
        assert all(abs(m) <= 1 for m in M)
        if h:
            naive_fails += int(x-y+c*d != 1)
            odd.append([[int(M[i, j]) for j in axes] for i in axes])
    assert len(odd) == 28 and naive_fails > 0
    return odd, naive_fails


def symbolic_curl():
    """Formal coordinates and all real offsets. Both index orders are free."""
    n = s.Symbol("N", positive=True)
    x = s.symbols("x:4", real=True)
    alpha = s.symbols("alpha:4", real=True)
    a = {(i, j): s.Symbol(f"m{i}{j}", integer=True) for i, j in pairs}

    def phase(j, w, y):
        smooth = sum(a[i, j]*y[i] for i in range(j))
        transition = sum(a[j, k]*y[k] for k in range(j+1, 4))
        return s.pi*(smooth-n*w*transition)/n**2+alpha[j]/(2*n)

    def step(i, w):
        return tuple(x[k]+(1-n*w if k == i else 0) for k in axes)

    count = 0
    for (i, j), u, v in product(oriented, (0, 1), (0, 1)):
        curl = phase(i, u, x)+phase(j, v, step(i, u))-phase(i, u, step(j, v))-phase(j, v, x)
        expected = s.pi*(n**-2-u*v)*(a.get((i, j), 0)-a.get((j, i), 0))
        assert s.expand(curl-expected) == 0
        assert s.expand((curl-expected).subs(dict.fromkeys(alpha, 0))) == 0
        count += 1
    return count


def lattice(odd):
    """Actual modular shifts, zero offset, all wrap masks. Only N=2 is exhaustive."""
    faces = loops = 0
    for M, n in product(odd, (2, 4, 18, 20, 22)):
        sq = n*n
        def jump(x, i):
            return x[:i]+((x[i]+1) % n,)+x[i+1:]

        def angle(x, i, transition=True):
            smooth = sum(M[k][i]*x[k] for k in range(i))
            seam = sum(M[i][k]*x[k] for k in range(i+1, 4))
            return smooth-(n*seam if transition and x[i] == n-1 else 0)

        def hop(x, i, q):
            return q*angle(x, i)+sq*int(x[i] == n-1)  # AP on every axis

        samples = [tuple(n-1 if flag else i % (n-1) for i, flag in enumerate(mask))
                   for mask in product((0, 1), repeat=4)]
        for x in samples:
            for i, j in oriented:
                xi, xj = jump(x, i), jump(x, j)
                raw = angle(x, i)+angle(xi, j)-angle(xj, i)-angle(x, j)
                corner = int(x[i] == n-1 and x[j] == n-1)
                m = M[i][j]
                assert raw == m*(1-sq*corner)
                sign = (m % 2)*corner
                assert (raw+sq*sign-m) % (2*sq) == 0  # exact fundamental correction
                if sign:
                    assert (raw-m) % (2*sq) != 0
                if i < j and m and x[i] == n-1 and x[j] != n-1:
                    wrong = angle(xi, j, False)-angle(x, j, False)
                    assert (wrong-m) % (2*sq) != 0
                for q in charges:
                    loop = hop(x, i, q)+hop(xi, j, q)-hop(xj, i, q)-hop(x, j, q)
                    assert (loop-q*m) % (2*sq) == 0
                faces += 1
            # The AP sign cancels on squares but occurs once around every period.
            for i in axes:
                magnetic = n*sum(M[k][i]*x[k] for k in axes)
                y = x
                totals = [0, 0, 0]
                for _ in range(n):
                    for c, q in enumerate(charges):
                        totals[c] += hop(y, i, q)
                    y = jump(y, i)
                assert y == x
                assert totals == [q*magnetic+sq for q in charges]
                assert totals[2] % (2*sq) == sq  # omitting the spin sign gives 0
                loops += 1
    return faces, loops


def cartan_spin():
    sx, sy, sz = s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -I], [I, 0]]), s.diag(1, -1)
    pauli = (sx, sy, sz)
    gamma = [kron(sy, g) for g in pauli]+[kron(sx, eye(2))]
    grading = s.diag(1, 1, -1, -1)
    spinJ = kron(eye(2), I*sy)
    C = spinJ.inv()*grading
    assert C == -spinJ*grading and C.T == -C
    rt = s.sqrt(2)/2
    W = s.Matrix([[rt, rt, 0], [I*rt, -I*rt, 0], [0, 0, 1]])
    pair = s.Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
    B = s.Matrix([[I*rt, rt, 0], [0, 0, -I], [-I*rt, rt, 0]])
    assert B.det() == -1 and kron(eye(4), B).det() == 1
    assert B*W == s.Matrix([[I, 0, 0], [0, 0, -I], [0, -I, 0]])
    assert W.H*W == eye(3) and W.T*W == pair and pair != eye(3)
    assert W.det() == -I
    basis = kron(eye(4), W)
    charge = kron(C, pair)
    assert basis.T*kron(C, eye(3))*basis == charge and basis.det() == 1
    assert pf(charge) == pf(kron(C, eye(3))) == -1  # even site count yields +1
    z = s.Symbol("z", nonzero=True)  # exp(i*s), use inverse for conjugation
    U = s.diag(1/z, z)
    assert U.det() == 1 and U.subs(z, -1) == -eye(2)
    adj = s.Matrix(3, 3, lambda i, j: (pauli[i]*U*pauli[j]*U.inv()).trace()/2)
    line = s.diag(*(z**q for q in charges))
    assert (adj*W-W*line).expand() == s.zeros(3)
    assert adj.subs(z, -z) == adj and line.T*pair*line == pair
    assert line != line.inv() and line.T*line != eye(3)
    for i in axes:
        g = gamma[i]
        assert g.H == g and g*g == eye(4) and C*g == -g.T*C
        for ap in (-1, 1):
            # Forward/backward Wilson links in the conjugate Cartan basis.
            fwd = kron((g-eye(4))/2, ap*line)
            back = kron((-g-eye(4))/2, ap*line.inv())
            assert charge*fwd == -(charge*back).T
            assert charge*fwd != -(kron(C, eye(3))*back).T
            assert kron(C, eye(3))*fwd != -(kron(C, eye(3))*back).T
            assert charge*fwd != -(charge*(-back)).T


def sign_and_residual():
    """Exact local checks only. No lattice spectrum is sampled."""
    # In each scalar spectral slot the norm-squared slack is nonnegative.
    a = s.Symbol('a', positive=True)
    for sign in (-1, 1):
        x = sign*a
        assert s.expand((x*x-1)**2-(sign-x)**2-a*(a+2)*(a-1)**2) == 0
    # Noncommuting chirality and Hermitian kernel to catch the wrong side.
    G = s.diag(1, -1)
    V = s.Matrix([[3, 4*I], [4*I, 3]])/5
    assert V.H*V == eye(2)
    H = V*s.diag(-2, 3)*V.H
    S = V*s.diag(-1, 1)*V.H
    A, D = G*H, (eye(2)+G*S)/2
    assert 2*D.H-(eye(2)+A.H) == (S-H)*G
    assert 2*D.H-(eye(2)+A.H) != G*(S-H)
    assert D.H-(eye(2)+A.H) != (S-H)*G
    assert D.H+D == 2*D.H*D and D.H != D
    # Unit index alone allows extra pairs. A pin on one coordinate
    # succeeds on a single zero and fails on every triply singular case.
    G = s.diag(1, 1, -1, -1)
    for r in (1, 3):
        D = s.diag(0, int(r == 1), int(r == 1), 1)
        assert (G*(eye(4)-D)).trace() == 1
        assert 4-D.rank() == r
        ok = [i for i in axes if (D + eye(4)[:, i]*eye(4)[i, :]).det()]
        assert ok == ([0] if r == 1 else [])
    # Necessary truncation degree just to make the proven trace tail
    # less than one, independent of the uncomputed trace residual.
    def small(k):
        return 4*20**4*256*511**k < 512**k

    lo, hi = 0, 20000
    while hi-lo > 1:
        mid = (lo+hi)//2
        if small(mid):
            hi = mid
        else:
            lo = mid
    assert small(hi) and not small(hi-1)
    return hi


def chord():
    """Strict midpoint support versus a necessary chord cap, for this ansatz."""
    # Integrate the finite geometric series for 1/(1+x²) on [0,1].
    # The next term has constant sign and pi/4 = atan(1).
    x = s.Symbol("x", nonnegative=True)
    def bound(k):
        series = sum((-x**2)**j for j in range(k+1))
        assert s.expand(1-(1+x**2)*series-(-x**2)**(k+1)) == 0
        return 4*sum(s.Rational((-1)**j, 2*j+1) for j in range(k+1))
    lo, hi = bound(7), bound(6)
    assert 3 < lo < hi < s.Rational(10, 3)
    radius = s.Rational(1, 240)
    # |s|=pi/N² for any nonzero corrected entry. Both halves have
    # chord <= |s|/2. The bound decreases with N.
    assert hi/(2*20**2) < radius and s.Rational(4, 2*22**2) < radius
    # Chord = 2 sin(x), x = pi/(2N²). On [0,1] the alternating
    # sine remainder gives sin(x) >= x-x³/6. Every odd label has a unit entry.
    for n in range(2, 20, 2):
        a, b = lo/(2*n*n), hi/(2*n*n)
        assert 0 < a < b < 1 and 2*(a-b**3/6) > 2*radius
    return lo, hi


if __name__ == "__main__":
    odd, naive = lifts()
    curls = symbolic_curl()
    faces, loops = lattice(odd)
    cartan_spin()
    lo, hi = chord()
    cutoff = sign_and_residual()
    print(f"SymPy {s.__version__} exact: 64 integral lifts, {len(odd)} odd, {naive} unsigned failures")
    print(f"{curls} symbolic oriented wrap cases with arbitrary alpha and zero alpha")
    print(f"{faces} directed plaquettes, {loops} AP cycles, N=2,4,18,20,22")
    print("Cartan (-2,+2,0), bilinear pair, Wilson reversal and spin-colour Pfaffian passed")
    print(f"{lo} < pi < {hi}: midpoint passes N>=20, chord excludes even N<=18 for this lift")
    print(f"Adjoint residual, extra-pair control, N=20 trace tail alone first below 1 at k={cutoff}")
