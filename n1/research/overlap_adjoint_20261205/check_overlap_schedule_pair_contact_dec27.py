#!/usr/bin/env python3
"""Finite checks for overlap_schedule_pair_contact_dec27.md.

Exact arithmetic in the prime field with P0 = 998244353, which contains a square root of -1.
Only the algebra of the note is tested: tensors, signs, the linear systems (7), (10), (11) and
Lemma 2, the counts of covariant tensors, and the Clifford identities of the lattice currents.
No estimate, no limit and no interacting integral is tested.
"""
import itertools
import random

P0 = 998244353
II = pow(3, (P0 - 1) // 4, P0)
assert II * II % P0 == P0 - 1
random.seed(271226)
COUNT = {}


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


def inv(x):
    return pow(x % P0, P0 - 2, P0)


HALF = inv(2)
QUARTER = inv(4)


def mm(A, B):
    return [[sum(a * b for a, b in zip(r, c)) % P0 for c in zip(*B)] for r in A]


def madd(*terms):
    n, m = len(terms[0][1]), len(terms[0][1][0])
    return [[sum(c * M[i][j] for c, M in terms) % P0 for j in range(m)] for i in range(n)]


def rank(rows):
    """Rank of sparse rows (dictionaries column -> value)."""
    piv = {}
    r = 0
    for row in rows:
        row = {k: v % P0 for k, v in row.items() if v % P0}
        while row:
            c = min(row)
            if c not in piv:
                f = inv(row[c])
                piv[c] = {k: v * f % P0 for k, v in row.items()}
                r += 1
                break
            f = row[c]
            for k, v in piv[c].items():
                w = (row.get(k, 0) - f * v) % P0
                if w:
                    row[k] = w
                else:
                    row.pop(k, None)
    return r


# ---------------------------------------------------------------- gamma matrices
ONE = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
SIG = [[[0, 1], [1, 0]], [[0, -II], [II, 0]], [[1, 0], [0, -1]]]
G = []
for s in SIG:                                    # gamma_k = offdiag(-i sigma, i sigma)
    M = [[0] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            M[i][2 + j] = -II * s[i][j] % P0
            M[2 + i][j] = II * s[i][j] % P0
    G.append(M)
G.append([[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]])
for m in range(4):
    for n in range(4):
        ok(madd((1, mm(G[m], G[n])), (1, mm(G[n], G[m]))) == madd((2 if m == n else 0, ONE)), "clifford")
G5 = mm(mm(G[0], G[1]), mm(G[2], G[3]))
ok(mm(G5, G5) == ONE, "gamma5")


def perm_sign(p):
    s = 1
    p = list(p)
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] == p[j]:
                return 0
            if p[i] > p[j]:
                s = -s
    return s


EPS = {p: perm_sign(p) for p in itertools.product(range(4), repeat=4)}

# charge matrix: antisymmetric, C gamma_mu C^{-1} = -gamma_mu^T, block diagonal
sol = None
for signs in itertools.product((1, -1), repeat=2):
    C = [[0, signs[0], 0, 0], [-signs[0], 0, 0, 0], [0, 0, 0, signs[1]], [0, 0, -signs[1], 0]]
    if all(mm(C, G[m]) == madd((-1, mm([list(c) for c in zip(*G[m])], C))) for m in range(4)):
        sol = C
ok(sol is not None, "charge matrix")
CINV = madd((-1, sol))
ok(mm(sol, CINV) == ONE, "charge matrix")
TT = [mm(G[m], CINV) for m in range(4)]          # t^mu = gamma_mu C^{-1}, plus x minus block
T = [[[TT[m][al][2 + ad] for ad in range(2)] for al in range(2)] for m in range(4)]
ok(rank([{2 * i + j: T[m][i][j] for i in range(2) for j in range(2)} for m in range(4)]) == 4, "t independent")


# ---------------------------------------------------------------- 1. rule (2)
def c1(m, r, l, tau):                            # coefficient of d_l R_tau in C^1_{m r}
    return (1 if (l == r and tau == m) else 0) - (1 if (m == r and l == tau) else 0)


def c3(m, r, l, tau):
    return EPS[(m, r, l, tau)]


def field(K):
    """K[(l,tau)] coefficients of d_l R_tau on h| -> polynomial in total momentum: -P_l."""
    return {(l, tau): -v % P0 for (l, tau), v in K.items() if v % P0}


def trial_rule(a, vs, wrong=0):
    """The two orders of the double divergence with symbols x = d^x, y = d^y, P = x + y.

    R_tau on the profile monomial; Theta drops by conservation and is tested with a random
    symmetric conserved tensor Theta_{nu rho} = theta(P) built as a second order superpotential.
    """
    x = [random.randrange(P0) for _ in range(4)]
    y = [random.randrange(P0) for _ in range(4)]
    Pm = [(u + v) % P0 for u, v in zip(x, y)]
    P2 = sum(u * u for u in Pm) % P0
    b = random.randrange(P0)
    th = [[b * (Pm[m] * Pm[r] - (P2 if m == r else 0)) % P0 for r in range(4)] for m in range(4)]
    good = True
    for al in range(2):
        for ad in range(2):
            for tau in range(4):
                def tens(m, sgn1):
                    v = 0
                    for r in range(4):
                        f1 = sum(c1(m, r, l, tau) * -Pm[l] for l in range(4))
                        f3 = sum(c3(m, r, l, tau) * -Pm[l] for l in range(4))
                        v += T[r][al][ad] * (th[m][r] + sgn1 * HALF * f1 + vs * QUARTER * f3)
                    return a * v % P0

                def cc(m, n):                      # (a/2)(t^m R_n - t^n R_m) + e
                    return a * HALF * (T[m][al][ad] * (n == tau) - T[n][al][ad] * (m == tau)) % P0
                e = [[(m * 7 + n * 3 + tau * 5 + al + 11 * ad + 1) % 13 for n in range(4)] for m in range(4)]
                first = sum(tens(n, 1) * y[n] for n in range(4))
                first += sum((cc(m, n) + e[m][n]) * x[m] * y[n] for m in range(4) for n in range(4))
                second = -sum(tens(m, -1) * x[m] for m in range(4))
                second -= sum((cc(m, n) * (1 + wrong) - e[m][n]) * x[m] * y[n] for m in range(4) for n in range(4))
                if (first - second) % P0:
                    good = False
    return good


for vs in (1, -1):
    for _ in range(4):
        ok(trial_rule(random.randrange(1, P0), vs), "rule (2) in both orders")
    ok(not trial_rule(3, vs, wrong=1), "control: wrong sum c + c'")

# (14): the improvement C^1/2 is absorbed by c = c'
for _ in range(6):
    x = [random.randrange(P0) for _ in range(4)]
    y = [random.randrange(P0) for _ in range(4)]
    Pm = [(u + v) % P0 for u, v in zip(x, y)]
    for tau, n, al, ad in itertools.product(range(4), range(4), range(2), range(2)):
        lhs = sum(T[r][al][ad] * HALF * sum(c1(n, r, l, tau) * -Pm[l] for l in range(4)) for r in range(4))
        lhs += HALF * sum((T[m][al][ad] * (n == tau) - T[n][al][ad] * (m == tau)) * x[m] for m in range(4))
        rhs = -HALF * sum(T[r][al][ad] * ((n == tau) * y[r] - (n == r) * y[tau]) for r in range(4))
        ok((lhs - rhs) % P0 == 0, "(14) first line")
        lhs = -sum(T[r][al][ad] * -HALF * sum(c1(n, r, l, tau) * -Pm[l] for l in range(4)) for r in range(4))
        lhs -= HALF * sum((T[n][al][ad] * (m == tau) - T[m][al][ad] * (n == tau)) * y[m] for m in range(4))
        rhs = -HALF * sum(T[r][al][ad] * ((n == tau) * x[r] - (n == r) * x[tau]) for r in range(4))
        ok((lhs - rhs) % P0 == 0, "(14) second line")


# (7): e_{mu nu}(d^x_mu d^y_nu Psi|) = 0 for all Psi forces e = 0. Values in the 16 independent
# derivatives d_l R_tau: the terms are S_{mu nu} R_tau and B_mu d_nu R_tau.
def system7():
    rows = {}
    for m, n, tau in itertools.product(range(4), repeat=3):
        col = 16 * m + 4 * n + tau
        rows.setdefault(("S", min(m, n), max(m, n), tau), {})[col] = 1
        rows.setdefault(("B", m, n, tau), {})[col] = 1
    return list(rows.values())


ok(rank(system7()) == 64, "(7) has only e = 0")
sym = {}
for m, n, tau in itertools.product(range(4), repeat=3):
    sym.setdefault((min(m, n), max(m, n), tau), {})[16 * m + 4 * n + tau] = 1
ok(rank(sym.values()) == 40, "control: the symmetric part alone leaves 24")

# ---------------------------------------------------------------- 2. covariant tensors
GROUP = []
for p in itertools.permutations(range(4)):
    for s in itertools.product((1, -1), repeat=4):
        if perm_sign(p) * s[0] * s[1] * s[2] * s[3] == 1:
            GROUP.append((p, s))
ok(len(GROUP) == 192, "group of order 192")
GENS = random.sample(GROUP, 8)


def invariant_rows(n, gens, offset=0):
    rows = []
    for p, s in gens:
        for idx in itertools.product(range(4), repeat=n):
            sg = 1
            for i in idx:
                sg *= s[i]
            c0 = sum(i * 4 ** k for k, i in enumerate(idx))
            c = sum(p[i] * 4 ** k for k, i in enumerate(idx))
            row = {c0: 1}
            row[c] = (row.get(c, 0) - sg) % P0
            rows.append(row)
    return rows


def lie_rows(n):
    rows = []
    for a in range(4):
        for b in range(a):
            for idx in itertools.product(range(4), repeat=n):
                row = {}
                for k in range(n):
                    for (u, v, sg) in ((a, b, 1), (b, a, -1)):
                        if idx[k] == u:
                            j = list(idx)
                            j[k] = v
                            c = sum(i * 4 ** q for q, i in enumerate(j))
                            row[c] = (row.get(c, 0) + sg) % P0
                rows.append(row)
    return rows


ok(256 - rank(invariant_rows(4, GENS)) == 5, "five covariant tensors e")
ok(256 - rank(lie_rows(4)) == 4, "four with all rotations")
anti = []                                        # k antisymmetric in slots 0 (nu) and 2 (lambda)
for idx in itertools.product(range(4), repeat=4):
    j = (idx[2], idx[1], idx[0], idx[3])
    row = {sum(i * 4 ** q for q, i in enumerate(idx)): 1}
    c = sum(i * 4 ** q for q, i in enumerate(j))
    row[c] = (row.get(c, 0) + 1) % P0
    anti.append(row)
ok(256 - rank(invariant_rows(4, GENS) + anti) == 2, "two improvements")
for f in (c1, c3):
    vec = {(m, r, l, tau): f(m, r, l, tau) for m, r, l, tau in itertools.product(range(4), repeat=4)}
    ok(all(vec[(m, r, l, tau)] == -vec[(l, r, m, tau)] for m, r, l, tau in vec), "C^1, C^3 identically conserved")


# ---------------------------------------------------------------- 3. (10), (11)
def monomials(nv, deg):
    out = []
    for d in range(deg + 1):
        out += list(itertools.combinations_with_replacement(range(nv), d))
    return out


def solutions(nlab, nkill, deg, Pvec, symmetric=True):
    """Dimension of the space of d_{nu rho}(p_1..p_nlab), degree <= deg, with (11) and
    with no monomial that contains all of p_1..p_nkill."""
    mons = []
    for mo in monomials(4 * nlab, deg):
        labs = {v // 4 for v in mo}
        if nkill and all(i in labs for i in range(nkill)):
            continue
        mons.append(mo)
    index = {}
    pairs = [(a, b) for a in range(4) for b in range(4) if (a <= b or not symmetric)]
    for q in pairs:
        for mo in mons:
            index[(q, mo)] = len(index)
    rows = {}
    for (q, mo), c in index.items():
        for nu, rho in ({(q[0], q[1]), (q[1], q[0])} if symmetric else {q}):
            r = rows.setdefault((rho, mo), {})
            r[c] = (r.get(c, 0) + Pvec[nu]) % P0
            for lab in range(nlab):
                mo2 = tuple(sorted(mo + (4 * lab + nu,)))
                r = rows.setdefault((rho, mo2), {})
                r[c] = (r.get(c, 0) - 1) % P0
    return len(index) - rank(rows.values())


ZERO = [0, 0, 0, 0]
RND = [random.randrange(P0) for _ in range(4)]
for Pv in (ZERO, RND):
    ok(solutions(1, 1, 3, Pv) == 0, "(11): one label")
    ok(solutions(2, 1, 2, Pv) == 0, "(11): one of two labels")
    ok(solutions(2, 2, 3, Pv) == 0, "(11): two labels")
    ok(solutions(2, 1, 3, Pv) == 0, "(11): one of two labels")
    ok(solutions(3, 1, 3, Pv) == 0, "(11): one of three labels")
    ok(solutions(3, 2, 3, Pv) == 0, "(11): two of three labels")
    ok(solutions(3, 3, 2, Pv) > 0, "control: three labels leave curvature-like terms")
    ok(solutions(1, 0, 2, Pv) > 0, "control: without (10)")
ok(solutions(2, 2, 2, ZERO, symmetric=False) > 0, "control: without the symmetry of Theta")
# the number of these terms for three labels: 20 = dimension of the curvature tensors
ok(solutions(3, 3, 2, ZERO) == 20, "curvature tensors")


# ---------------------------------------------------------------- 4. Lemma 2, the step theta^T (P Gamma) = 0
def exponents(total, parts):
    if parts == 0:
        if total == 0:
            yield ()
        return
    for i in range(total + 1):
        for rest in exponents(total - i, parts - 1):
            yield (i,) + rest


def psign(pi):
    return (-1) ** sum(pi[j] > pi[i] for i in range(len(pi)) for j in range(i))


# theta^{(nu rho)} for the four epsilons (two al, two ad) and the 16 sources (kind, nu, spin)
HS = [(a, b) for a in range(4) for b in range(a, 4)]
THETA = {}
for h, (a, b) in enumerate(HS):
    for n, r in {(a, b), (b, a)}:
        for al in range(2):
            for ad in range(2):
                for e, A in ((2 + ad, 2 * n + al), (al, 8 + 2 * n + ad)):
                    THETA[(h, e, A)] = (THETA.get((h, e, A), 0) + T[r][al][ad]) % P0
BYH = {h: [(e, A, x) for (h2, e, A), x in THETA.items() if h2 == h and x] for h in range(10)}


def lemma2(n, v, deg, dim):
    """n odd sources, v sources R, deg derivatives, positions with dim coordinates.

    A linear form l that kills all u[theta(j); j] gives polynomials P_K. Returns whether
    theta^T (P Gamma) vanishes at a random point for a symmetric Gamma, and whether it does not
    for a function that depends on the kind of the removed current."""
    rows, L = [], n + v
    odd = [(A, ex) for A in range(16) for ex in itertools.product(range(deg + 1), repeat=dim)]
    even = [(B, ex) for B in range(4) for ex in itertools.product(range(deg + 1), repeat=dim)]
    for lab in itertools.combinations(odd, n - 1):
        for lv in itertools.combinations_with_replacement(even, v):
            if sum(sum(x[1]) for x in lab + lv) != deg:
                continue
            for h in range(10):
                row = {}
                for pi in itertools.permutations(range(n - 1)):
                    for rho in itertools.permutations(range(v)):
                        for i in range(n):
                            for e, A, x in BYH[h]:
                                lst = [lab[k] for k in pi]
                                lst.insert(i, (A, (0,) * dim))
                                key = (e, tuple(lst), tuple(lv[k] for k in rho))
                                row[key] = (row.get(key, 0) + psign(pi) * (-1) ** i * x) % P0
                rows.append(row)
    # echelon form, then a random solution l of l(row) = 0
    piv = {}
    for row in rows:
        row = {k: x for k, x in row.items() if x}
        while row:
            c = max(row)
            if c not in piv:
                f = pow(row[c], P0 - 2, P0)
                piv[c] = {k: x * f % P0 for k, x in row.items()}
                break
            f = row[c]
            for k, x in piv[c].items():
                y = (row.get(k, 0) - f * x) % P0
                if y:
                    row[k] = y
                else:
                    row.pop(k, None)
    form = {}

    def value(k):
        if k not in form:
            form[k] = random.randrange(P0) if k not in piv else None
            if k in piv:
                form[k] = -sum(x * value(q) for q, x in piv[k].items() if q != k) % P0
        return form[k]

    def poly(e, As, Bs, pts, z):
        """P_K at (epsilon at z, sources at pts), antisymmetric in the odd and symmetric in the even labels."""
        tot = 0
        for ex in exponents(deg, L * dim):
            m = 1
            for q in range(L):
                for c in range(dim):
                    k = ex[dim * q + c]
                    m = m * pow(pts[q][c] - z[c], k, P0) * pow(FACT[k], P0 - 2, P0) % P0
            if m == 0:
                continue
            la = [(As[i], ex[dim * i:dim * (i + 1)]) for i in range(n)]
            lb = [(Bs[i], ex[dim * (n + i):dim * (n + i + 1)]) for i in range(v)]
            for pi in itertools.permutations(range(n)):
                for rho in itertools.permutations(range(v)):
                    tot += m * psign(pi) * value((e, tuple(la[k] for k in pi), tuple(lb[k] for k in rho)))
        return tot % P0

    z = [random.randrange(P0) for _ in range(dim)]
    rest = [[random.randrange(P0) for _ in range(dim)] for _ in range(L - 1)]
    good = bad = 0
    for _ in range(3):
        As, Bs = [random.randrange(16) for _ in range(n - 1)], [random.randrange(4) for _ in range(v)]
        for h in range(10):
            s1 = s2 = 0
            for i in range(n):
                pts = rest[:i] + [z] + rest[i:]
                g1 = sum(sum(c * c + 3 * c for c in y) for y in [z] + pts)         # symmetric
                for e, A, x in BYH[h]:
                    val = (-1) ** i * x * poly(e, As[:i] + [A] + As[i:], Bs, pts, z)
                    s1 += val * g1
                    s2 += val * (g1 + 5 * (A // 8))              # sees which kind of current is removed
            good += s1 % P0 != 0
            bad += s2 % P0 != 0
    return good == 0, bad > 0


FACT = [1, 1, 2, 6]
for cfg in ((1, 1, 2, 2), (2, 0, 1, 4), (2, 0, 2, 2), (2, 1, 1, 1), (3, 0, 1, 1)):
    sym, other = lemma2(*cfg)
    ok(sym, "Lemma 2: theta^T (P Gamma) = 0")
    ok(other, "control: Lemma 2 with a Gamma that sees the kind")

# ---------------------------------------------------------------- 5. admissible changes, bounds
D3, D7, D4 = 6, 7, 8                             # twice the dimensions
for labels, out, der in (((D7, D7), D3, 0), ((D4, D3), D3, 0), ((D4, D7), D7, 0), ((D4, D7, D7), D3, 0),
                         ((D4, D4), D4, 0), ((D4, D4), D3, 1)):
    ok(out + 2 * der <= 8 - sum(8 - d for d in labels), "admissible change")
ok(not D3 <= 8 - (8 - D7) - (8 - D3), "no field for a current and a bilinear")
ok(not D3 <= 8 - 2 * (8 - D3), "no field for two bilinears")
for nj in range(0, 7):                           # at most six currents among the A_i
    for njb in range(0, 7 - nj):
        if nj:
            ok(min(nj - 1, njb) <= 2, "at most six currents")
ok(min(4 - 1, 3) > 2, "control: seven currents")

# ---------------------------------------------------------------- 6. the lattice currents
for _ in range(12):
    F = [[0] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(a):
            F[a][b] = random.randrange(P0)
            F[b][a] = -F[a][b] % P0
    gF = [[0] * 4 for _ in range(4)]
    for a in range(4):
        for b in range(4):
            if a != b:
                gF = madd((1, gF), (HALF * F[a][b], mm(G[a], G[b])))
    FF = [[sum(F[n][r] * F[m][r] for r in range(4)) % P0 for m in range(4)] for n in range(4)]
    F2 = sum(FF[n][n] for n in range(4)) % P0
    Fd = [[HALF * sum(EPS[(m, n, r, s)] * F[r][s] for r in range(4) for s in range(4)) % P0
           for n in range(4)] for m in range(4)]
    FFd = sum(F[r][s] * Fd[r][s] for r in range(4) for s in range(4)) % P0
    for n in range(4):
        traceless = [[0] * 4 for _ in range(4)]
        for m in range(4):
            traceless = madd((1, traceless), (FF[n][m] - (QUARTER * F2 if n == m else 0), G[m]))
        S = madd((2, mm(mm(gF, G[n]), gF)))
        ok(S == madd((4, traceless)), "coefficient +4 for S")
        ok(S != madd((3, traceless)), "control: another coefficient")
        Tn = [[0] * 4 for _ in range(4)]
        for r in range(4):
            Tn = madd((1, Tn), (2 * F[n][r], mm(G[r], gF)))
        chir = madd((F2, ONE), (FFd, G5))
        ok(Tn == madd((-2, traceless), (-HALF, mm(chir, G[n]))), "the variation of T")
        flip = madd((F2, ONE), (-FFd, G5))
        ok(Tn != madd((-2, traceless), (-HALF, mm(flip, G[n]))), "control: other orientation")
    # one chiral half: F^2 -+ F.Fd = (F -+ Fd)^2 / 2
    for s in (1, -1):
        h2 = sum((F[a][b] + s * Fd[a][b]) ** 2 for a in range(4) for b in range(4)) % P0
        ok((h2 - 2 * (F2 + s * FFd)) % P0 == 0, "chiral square")

print("PASS", sum(COUNT.values()))
for k in COUNT:
    print("  ", k, COUNT[k])
