"""Exact finite checks for the adjoint AP obstruction and its local resolution."""
from collections import Counter
from itertools import combinations, product
import json

import sympy as s

axes, colors = range(4), range(3)
pairs = tuple(combinations(axes, 2))
i, pi, eye, rt = s.I, s.pi, s.eye, s.sqrt
one, M, O = eye(2), eye(4), s.zeros(2)
pauli = (s.Matrix([[0, 1], [1, 0]]), s.Matrix([[0, -i], [i, 0]]), s.diag(1, -1))
quats = (one,) + tuple(-i*p for p in pauli)
gam = [O.row_join(-i*p).col_join((i*p).row_join(O)) for p in pauli]
gam.append(O.row_join(one).col_join(one.row_join(O)))
chir = s.diag(1, 1, -1, -1)
J = s.Matrix([[0, 1], [-1, 0]])
C = -s.diag(J, J)*chir


def zero(X):
    for v in set(X):
        assert s.expand(v) == 0 or s.simplify(v) == 0, v


def pf4(A):
    return A[0, 1]*A[2, 3] - A[0, 2]*A[1, 3] + A[0, 3]*A[1, 2]


def adj(U):
    return s.Matrix(3, 3, lambda a, b: s.trace(pauli[a]*U*pauli[b]*U.H)/2)


def representation():
    assert s.prod(gam) == chir and pf4(C) == -1 and C.H*C == M
    assert all(g.H == g and g*g == M and g.T*C == -C*g for g in gam)
    # Intertwine the port's normalized symmetric square with the Cartesian basis.
    a, b, c, d = s.symbols("a b c d", real=True)
    U = a*one + b*quats[1] + c*quats[2] + d*quats[3]
    x, y, z, w = U
    R = s.Matrix([[x*x, rt(2)*x*y, y*y],
                  [rt(2)*x*z, x*w + y*z, rt(2)*y*w],
                  [z*z, rt(2)*z*w, w*w]])
    T = i*s.Matrix([[-1, i, 0], [0, 0, rt(2)], [1, i, 0]])/rt(2)
    pairing = s.Matrix([[0, 0, 1], [0, -1, 0], [1, 0, 0]])
    zero(R*T - T*adj(U))
    zero(T.H*T-eye(3))
    zero(T.T*pairing*T-eye(3))
    assert T.det()**4 == 1
    zero(adj(-U) - adj(U))
    return {"intertwiner_det": str(T.det()), "pf_C_spin": int(pf4(C))}


def classes():
    qs = quats + tuple(-q for q in quats)
    rep = [adj(q) for q in qs]
    comm = {}
    for a, b in product(range(8), repeat=2):
        integral = qs[a]*qs[b]*qs[a].H*qs[b].H
        comm[a, b] = int(integral == -one)
        assert integral == (-1)**comm[a, b]*one
        assert rep[a].is_diagonal() and rep[a] == rep[a % 4]
    tally = {}
    for lifts in product(range(8), repeat=4):
        label = tuple(comm[lifts[a], lifts[b]] for a, b in pairs)
        characters = tuple(tuple(int(-rep[l][j, j]) for l in lifts) for j in colors)
        null = 4*characters.count((1, 1, 1, 1))
        tally.setdefault(label, set()).add(null)
        assert characters == tuple(tuple(int(-rep[l % 4][j, j]) for l in lifts)
                                   for j in colors)
    void = (0,)*6
    cuts = {tuple(int(x[a] != x[b]) for a, b in pairs)
            for x in product((0, 1), repeat=4)} - {void}
    counts = Counter()
    for label in product((0, 1), repeat=6):
        a, b, c, d, e, f = label
        h = (a*f - b*e + c*d) % 2
        obs = tally.get(label, set())
        assert obs == (set() if h else {0, 8} if label == void else
                       {4} if label in cuts else {0})
        counts[str(sorted(obs))] += 1
    assert len(cuts) == 7
    # A refined diagonal angle π/(4N) and all central shifts.
    for n in (2, 4, 32):
        for key in product((0, 1), repeat=4):
            for u in key:
                theta = pi/(4*n) + u*pi/(2*n)
                assert [s.exp(2*n*i*charge*theta) for charge in (2, 0, -2)] == [-1, 1, -1]
    return {"signed_lifts": 8**4, "period_labels_by_flat_Q8_nullities": dict(counts),
            "cuts_12_13_14_23_24_34": sorted("".join(map(str, c)) for c in cuts)}


def atom(z):
    co = [(v + s.conjugate(v))/2 for v in z]
    si = [(v - s.conjugate(v))/(2*i) for v in z]
    w = -1 + sum(1-a for a in co)
    r = rt(w*w + sum(a*a for a in si))
    assert r >= 1
    A = w*M + i*sum((v*g for v, g in zip(si, gam)), s.zeros(4))
    H = chir*A
    assert H.H == H and H**2 == r*r*M and s.trace(H) == 0
    # The positive branch has sign(H)=H/r because H has eigenvalues ±r.
    D = (M + chir*H/r)/2
    v = (1+w/r)/2
    zero(D.H*D - v*M)
    assert (v == 0) == all(t == 1 for t in z)
    m = s.symbols('m')
    assert s.expand((m*M+(1-m)*D).det(method="berkowitz") - (v+(1-v)*m*m)**2) == 0
    return A, D, v


def full_symbols():
    # Every spin-color character that occurs in a Q8 seam presentation, N=2.
    # Build the real-space mass-one operator from shifts, then check its
    # Fourier actions without forming a dense symbolic sign function.
    sites = list(product((0, 1), repeat=4))
    zero_slots, total = 0, 0
    for signs in product((1, -1), repeat=4):
        A = -s.SparseMatrix(eye(64))
        for mu in axes:
            T = s.zeros(16)
            for row, x in enumerate(sites):
                y = list(x)
                y[mu] ^= 1
                T[row, sites.index(tuple(y))] = signs[mu] if x[mu] else 1
            assert T.T*T == eye(16)
            A += s.SparseMatrix(s.kronecker_product(eye(16)-(T+T.T)/2, M))
            A += s.SparseMatrix(s.kronecker_product((T-T.T)/2, gam[mu]))
        phases = [(1, -1) if sgn == 1 else (i, -i) for sgn in signs]
        cols, ops = [], []
        for z in product(*phases):
            B, _, v = atom(z)
            ops.append(B)
            cols.append(s.Matrix([s.prod(t**n for t, n in zip(z, x))/s.Integer(4) for x in sites]))
            zero_slots += 4*int(v == 0)
            total += 4
        F = s.Matrix.hstack(*cols)
        assert F.H*F == eye(16)
        S = s.kronecker_product(F, M)
        zero(A*S - S*s.SparseMatrix(s.diag(*ops)))
        CC = s.SparseMatrix(s.kronecker_product(eye(16), C))
        zero(CC*A + (CC*A).T)
    assert (total, zero_slots) == (1024, 4)
    return {"side": 2, "all_one_color_Wilson_blocks": 16, "states": total,
            "zero_states": zero_slots}


def derivative_columns(n, subset, a, b):
    # Apply the actual Wilson derivative on all four uniform third-color
    # spin states. First and second Taylor coefficients, site by site.
    L = s.Matrix([[0, 0, 1], [0, 0, 0], [-1, 0, 0]])
    e3 = eye(3)[:, 2]
    e1 = eye(3)[:, 0]
    assert L*e3 == e1
    # Quaternion action on a deformation link exp(-i σ₂ t/2).
    t = s.symbols("t", real=True)
    U = s.cos(t/2)*one+s.sin(t/2)*quats[2]
    assert adj(U).diff(t).subs(t,0) == L
    assert adj(U).diff(t,2).subs(t,0) == L**2
    # Forward/backward wraps on these two axes are always 1 on e1,e3
    # after the AP sign. A coefficient cache only uses identical site data.
    pos = -adj(quats[2])
    assert pos*e3 == e3 and pos*e1 == e1 and pos*L == L*pos
    checked = set()
    seen_h = set()
    for x in product(range(n), repeat=4):
        h = sum(x[mu] for mu in subset) % (2*n)
        key = h, x[a] == n-1, x[b] == n-1, x[a] == 0, x[b] == 0
        if key in checked:
            continue
        checked.add(key)
        # Removing a transverse wrap acts identically on the entire
        # {e1,e3} plane, as tested above. Collapse identical matrix entries.
        if h in seen_h:
            continue
        seen_h.add(h)
        theta = pi*h/n
        for order in (1, 2):
            out = s.zeros(12, 4)
            for mu, f in ((a, s.cos(theta)), (b, s.sin(theta))):
                T = pos if x[mu] == n-1 else eye(3)
                B = pos if x[mu] == 0 else eye(3)
                fwd = (f*L)**order*T*e3/s.factorial(order)
                rev = B.T*(-f*L)**order*e3/s.factorial(order)
                out += s.kronecker_product((gam[mu]-M)/2, fwd)
                out -= s.kronecker_product((gam[mu]+M)/2, rev)
            if order == 1:
                target = sum(((s.cos(theta)+q*i*s.sin(theta))*(gam[a]-q*i*gam[b])/2
                              for q in (1,-1)), s.zeros(4))
                zero(out - s.kronecker_product(target, e1))
            else:
                zero(out - s.kronecker_product(M/2, e3))
    return len(checked)


def corrected_faces(n, subset, a, b):
    # Rotations about J times a Q8 element. Angles are coefficients of t
    # in Z[√2]/2 as ordered integer pairs. Multiplication uses conjugation.
    den = 2*n
    cosine = ((2,0), (0,1), (0,0), (0,-1), (-2,0), (0,-1), (0,0), (0,1))
    def data(x, mu):
        l = (sum(x[j] for j in subset) + (-n//2 if mu == b else 0)) % den
        angle = cosine[4*l//n] if mu in (a,b) else (0,0)
        return angle, ((1 if mu in subset else 2) if x[mu] == n-1 else 0)
    def shift(x, mu):
        return x[:mu]+((x[mu]+1) % n,)+x[mu+1:]
    def path(x, mu, nu):
        u, j = data(x,mu)
        v, k = data(shift(x,mu),nu)
        return tuple(c + (-1 if j == 1 else 1)*d for c,d in zip(u,v)), j, k
    assert quats[1]*quats[2]*quats[1].H == -quats[2]
    total = 0
    for x in product(range(n), repeat=4):
        for mu, nu in pairs:
            left,j,k = path(x,mu,nu)
            right,h,l = path(x,nu,mu)
            assert j == l and k == h
            assert (j*k == 2) == (x[mu]==x[nu]==n-1 and ((mu in subset) != (nu in subset)))
            # The only possible residual is one forward difference in A.
            if nu in subset:
                mu,nu,left,right = nu,mu,right,left
            if mu in subset and nu in (a,b):
                q = sum(x[j] for j in subset) + (-n//2 if nu==b else 0)
                assert left == cosine[4*((q+1)%den)//n] and right == cosine[4*(q%den)//n]
            else:
                assert left == right
            total += 1
    return total


def perturbation():
    # Independent full matrix coefficient via R²=A* A, not the skew part.
    r, w, h, mu = s.symbols("r w h mu", real=True)
    tests = rows = faces = 0
    for ell in (1, 2):
        for subset in combinations(axes, ell):
            a, b = sorted(set(axes)-set(subset))[:2]
            for n in (2, 4):
                rows += derivative_columns(n, subset, a, b)
                faces += corrected_faces(n, subset, a, b)
            G = h*sum((gam[j] for j in subset), s.zeros(4))
            # A2_PP=1/2.  R2_PP=(ΣY*Y−1−ΣR1*R1)/2.
            quad = s.zeros(4)
            for q in (1,-1):
                Y = (gam[a]-q*i*gam[b])/2
                X = -Y.H
                A0 = w*M + q*i*G
                R1 = (A0.H*Y-X.H)/(1+r)
                U1p = (X+R1.H)/r
                U1q = Y - A0*R1/r
                inv = (M-q*i*G/(w+r))/2
                quad += (Y.H*Y-R1.H*R1)/2 - U1p*(R1+inv*U1q)
            gen = G*gam[a]*gam[b]
            target = (1+2/(r+w))*gen/(1+r)**2
            for entry in set(quad-target):
                num = s.together(entry).as_numer_denom()[0]
                assert s.rem(num, r*r-w*w-ell*h*h, r) == 0
            zero(gen*gen + ell*h*h*M)
            zero(C*gen + (C*gen).T)
            assert s.expand(pf4(C*(mu*M+gen))+mu**2+ell*h**2) == 0
            tests += 1
    # Exact constants for the cubic remainder versus the quadratic term.
    eps = s.Rational(1, 2**20)
    assert 2*(16*eps)**3 < eps**2/96
    assert 4*eps < s.Rational(1, 1920)
    return {"ordered_splits": tests, "corrected_faces": faces, "site_sign_patterns": rows,
            "tested_sides": [2,4], "adjoint_rotation_per_g": str(eps),
            "gap_per_inverse_side": str(eps**2/384)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    print(json.dumps(dict(representation=representation(), classes=classes(),
                          spectrum=full_symbols(), quadratic=perturbation()),
                     sort_keys=True, indent=2))
