"""Finite checks for overlap_schedule_symmetry_dec26.md.

They test algebra only: the exponents of Lemmas 2, 3 and of (15), the bound of a chain of lowerings,
the identities for moments and Taylor sums, the conserved currents of the free vector multiplet, their
charges on the letters, and the lifted signed permutations. No estimate of the packets is tested.
Li Botao, operator. Claude Opus 5.6 (Anthropic).
Run: python3 -I -B check_overlap_schedule_symmetry_dec26.py
"""
import itertools
import random
import time
from fractions import Fraction as Fr

COUNT = 0


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise AssertionError(what)


# ---------------------------------------------------------------- exact linear algebra modulo a prime = 1 mod 4
P = 2147483629
g0 = 2
while pow(g0, (P - 1) // 2, P) != P - 1:
    g0 += 1
IU = pow(g0, (P - 1) // 4, P)
inv = lambda a: pow(a % P, P - 2, P)
HALF = inv(2)


def reduce_rows(rows):
    piv = {}
    for r in rows:
        r = {k: v % P for k, v in r.items() if v % P}
        while r:
            j = min(r)
            if j not in piv:
                c = inv(r[j])
                piv[j] = {k: x * c % P for k, x in r.items()}
                break
            c = r[j]
            for k, x in piv[j].items():
                v = (r.get(k, 0) - c * x) % P
                if v:
                    r[k] = v
                else:
                    r.pop(k, None)
    return piv


rank = lambda rows: len(reduce_rows(rows))


def nullspace(rows, n):
    piv = reduce_rows(rows)
    out = []
    for f in (j for j in range(n) if j not in piv):
        v = [0] * n
        v[f] = 1
        for j in sorted((j for j in piv if j < f), reverse=True):
            v[j] = -sum(x * v[k] for k, x in piv[j].items() if k != j) % P
        out.append(v)
    return out


mm = lambda a, b: [[sum(x * y for x, y in zip(r, c)) % P for c in zip(*b)] for r in a]
kron = lambda a, b: [[x * y % P for x in ra for y in rb] for ra in a for rb in b]
tr = lambda a: [list(c) for c in zip(*a)]
one = lambda n: [[int(i == j) for j in range(n)] for i in range(n)]
lin = lambda *t: [[sum(c * m[i][j] for c, m in t) % P for j in range(len(t[0][1]))] for i in range(len(t[0][1]))]
s1, s2, s3 = [[0, 1], [1, 0]], [[0, -IU], [IU, 0]], [[1, 0], [0, -1]]
G = [kron(s1, s1), kron(s1, s2), kron(s1, s3), kron(s2, one(2))]
G5 = mm(mm(G[0], G[1]), mm(G[2], G[3]))
Z = (0, 0, 0, 0)
up = lambda m, mu: tuple(x + (i == mu) for i, x in enumerate(m))
multi = lambda n: [m for m in itertools.product(range(n + 1), repeat=4) if sum(m) == n]
PAIRS = list(itertools.combinations(range(4), 2))


def fidx(m, n):
    return (PAIRS.index((m, n)), 1) if m < n else (PAIRS.index((n, m)), -1)


def jets(kind, n):
    """Solutions of the free equations of degree n: list of dicts (derivative, component) -> value."""
    comp = 6 if kind == 'F' else 4
    idx = {k: i for i, k in enumerate(itertools.product(multi(n), range(comp)))}
    rows = []
    for b in (multi(n - 1) if n else ()):
        if kind == 'F':
            for t in itertools.combinations(range(4), 3):
                r = {}
                for m, k, l in (t, (t[1], t[2], t[0]), (t[2], t[0], t[1])):
                    A, s = fidx(k, l)
                    r[idx[up(b, m), A]] = s
                rows.append(r)
            for nu in range(4):
                rows.append({idx[up(b, m), fidx(m, nu)[0]]: fidx(m, nu)[1] for m in range(4) if m != nu})
        else:
            for al in range(4):
                r = {}
                for m in range(4):
                    for be in range(4):
                        if G[m][al][be] % P:
                            k = idx[up(b, m), be]
                            r[k] = (r.get(k, 0) + G[m][al][be]) % P
                rows.append(r)
    return [{k: v[i] for k, i in idx.items() if v[i]} for v in nullspace(rows, len(idx))]


F1, X1, X2 = jets('F', 1), jets('X', 1), jets('X', 2)
E4 = [up(Z, m) for m in range(4)]


# ---------------------------------------------------------------- exponents
def tops(first):
    """the total weights in one parity: dimensions and derivatives change it by integers"""
    return [first + k for k in range(-4, 40)]


def test_exponents():
    eps = Fr(1, 100)
    for tw in range(6, 61):                       # twice the dimension of the field
        wb = Fr(tw, 2)
        low = 3 if tw % 2 == 0 else Fr(7, 2)
        for kind, w1, s, dimc, shell in (('J', Fr(7, 2), Fr(1, 2), Fr(7, 2), 1), ('M', Fr(3), Fr(0), Fr(4), 0)):
            vp = wb + s
            ok(0 <= s <= w1 - 1 and (2 * vp) % 2 == (2 * w1 + tw) % 2, "parity and room")
            th1, th2 = w1 - eps, wb - eps
            th = vp + 1 - 3 * eps
            for v, t in ((wb - 1, th2), (vp, th), (w1 - 1, th1)):
                ok(v + Fr(1, 2) < t <= v + 1 - eps, "range of theta in Lemma 1 of Generation")
            ok(th1 + th2 >= th + eps, "(15) of Generation")
            ok(w1 <= vp + 1 and wb <= vp + 1 and w1 + wb >= vp + 1, "third case of Generation")
            pair = -th + eps + eps
            ok(pair == -(vp + 1) + 5 * eps and -th1 - th2 + 3 * eps <= pair, "(9) and the centering")
            l1, l2 = dimc - 4 + shell + eps, wb - 4 + eps
            ok(l1 == s + eps, "lift of the shell")
            ok(4 + l1 + l2 + pair == -1 + 7 * eps and -1 + 7 * eps <= Fr(-9, 10), "(15)")
            ok(dimc <= vp + 1, "the top of the shell")
            # without the removal of the lower dimensions the remainder of the pair is not small, from dimension 6 or 13/2 on
            raw = 4 + l1 + l2 - (w1 - eps) - (low - eps) + 2 * eps
            ok((raw < 0) == (wb < 6), "without the subtraction")
            # the first total weight w' + |beta| above the top that has the parity of the terms
            ta, tb = min(x for x in tops(w1 + low) if x > vp), min(x for x in tops(low) if x > wb)
            ok(4 + l1 + l2 - ta + 2 * eps <= Fr(-9, 10), "the terms of A above the top")
            ok(4 + l2 - tb + 2 * eps <= Fr(-9, 10), "the terms of B above the top")
        ok(1 + eps + eps - (4 * tw + 1) < 2 - 4 * tw, "remainder of the Taylor sum")


def test_chain():
    """Lemma 3: each chain of lowerings costs at most the total weight."""
    rng = random.Random(1)
    for _ in range(4000):
        n = rng.randint(2, 40)                    # levels between r and q, a_s = L^-s
        dims = [rng.randint(4, 24)]
        while dims[-1] > 3 and len(dims) < 6 and rng.random() < .8:
            dims.append(rng.randint(3, dims[-1] - 1))
        at = sorted((rng.randint(0, n - 1) for _ in dims[1:]), reverse=True)
        beta = [rng.randint(0, a - b) for a, b in zip(dims, dims[1:])]
        lv, e, k = n, 0, 0
        for s in range(n - 1, -1, -1):            # one step from s+1 to s
            e -= dims[k]
            while k < len(at) and at[k] == s:
                e -= s * beta[k]                  # several lowerings at one level cost the column factor once
                k += 1
        direct = -n * dims[0] + sum(a * (d1 - d2) - a * b for a, d1, d2, b in zip(at, dims, dims[1:], beta))
        ok(e == direct, "powers of one chain")
        ok(e <= -n * (dims[-1] + sum(beta)), "bound by the total weight")


# ---------------------------------------------------------------- polynomials in four variables, exact
def padd(*ts):
    out = {}
    for c, p in ts:
        for k, v in p.items():
            out[k] = out.get(k, 0) + c * v
    return {k: v for k, v in out.items() if v}


def pmul(p, q):
    out = {}
    for a, x in p.items():
        for b, y in q.items():
            k = tuple(i + j for i, j in zip(a, b))
            out[k] = out.get(k, 0) + x * y
    return {k: v for k, v in out.items() if v}


pvar = lambda m: {up(Z, m): Fr(1)}
pconst = lambda c: {Z: Fr(c)} if c else {}


def pder(p, m):
    return {tuple(x - (i == m) for i, x in enumerate(k)): v * k[m] for k, v in p.items() if k[m]}


def ders(p, al):
    for m, n in enumerate(al):
        for _ in range(n):
            p = pder(p, m)
    return p


L = lambda r, s, p, z=(0, 0, 0, 0): padd((1, pmul(padd((1, pvar(r)), (-1, pconst(z[r]))), pder(p, s))),
                                        (-1, pmul(padd((1, pvar(s)), (-1, pconst(z[s]))), pder(p, r))))


def rpoly(rng, d):
    return {m: Fr(rng.randint(-5, 5)) for n in range(d + 1) for m in multi(n) if rng.random() < .5}


def test_moments():
    rng = random.Random(2)
    for _ in range(12):
        p, h = rpoly(rng, 4), rpoly(rng, 3)
        z = tuple(Fr(rng.randint(-4, 4), 3) for _ in range(4))
        for r, s in itertools.permutations(range(4), 2):
            split = padd((1, L(r, s, p, z)), (z[r], pder(p, s)), (-z[s], pder(p, r)))
            ok(padd((1, L(r, s, p)), (-1, split)) == {}, "splitting of the moment")
            for mu in range(4):                   # (8): coefficients of Theta_{mu sigma}, Theta_{mu rho}
                a = padd((1, pmul(pvar(r), pder(h, mu))), (-1, pder(pmul(pvar(r), h), mu)), (int(mu == r), h))
                ok(a == {}, "(8)")
            for al in [m for n in range(1, 4) for m in multi(n)][:20]:
                com = padd((1, ders(L(r, s, p), al)), (-1, L(r, s, ders(p, al))))
                guess = {}
                if al[r]:
                    guess = padd((1, guess), (al[r], ders(p, up(tuple(x - (i == r) for i, x in enumerate(al)), s))))
                if al[s]:
                    guess = padd((1, guess), (-al[s], ders(p, up(tuple(x - (i == s) for i, x in enumerate(al)), r))))
                ok(padd((1, com), (-1, guess)) == {}, "commutator keeps the order of the derivative")
    # sums over thin pieces with the weight chi = prod (1 - y_i^2)^2 (1 + y_i / 2) on the cube, moments exact
    chi1 = {0: Fr(1), 1: Fr(1, 2), 2: Fr(-2), 3: Fr(-1), 4: Fr(1), 5: Fr(1, 2)}
    mom1 = lambda n: sum(c * (0 if (n + k) % 2 else Fr(2, n + k + 1)) for k, c in chi1.items())
    ok(mom1(0) > 0 and mom1(1) > 0, "a weight that is not even")
    dchi = lambda n: sum(c * k * (0 if (n + k - 1) % 2 else Fr(2, n + k)) for k, c in chi1.items() if k)
    ok(all(dchi(n) == -n * (mom1(n - 1) if n else 0) for n in range(9)), "partial integration in one variable")
    mom = lambda al: mom1(al[0]) * mom1(al[1]) * mom1(al[2]) * mom1(al[3])
    for _ in range(6):
        g = rpoly(rng, 4)
        x, a = [Fr(rng.randint(-3, 3)) for _ in range(4)], Fr(1, rng.randint(2, 9))
        ev = lambda p, y: sum(v * y[0] ** k[0] * y[1] ** k[1] * y[2] ** k[2] * y[3] ** k[3] for k, v in p.items())
        # int chi(y) g(x - a y) dy, expanded directly and by the Taylor formula of Lemma 3
        shift = pconst(0)
        for k, v in g.items():
            t = pconst(v)
            for i in range(4):
                for _ in range(k[i]):
                    t = pmul(t, padd((1, pconst(x[i])), (-a, pvar(i))))
            shift = padd((1, shift), (1, t))
        left = sum(v * mom(k) for k, v in shift.items())
        fac = lambda k: Fr(1, [1, 1, 2, 6, 24][k[0]] * [1, 1, 2, 6, 24][k[1]] * [1, 1, 2, 6, 24][k[2]] * [1, 1, 2, 6, 24][k[3]])
        right = sum((-a) ** n * fac(k) * mom(k) * ev(ders(g, k), x) for n in range(5) for k in multi(n))
        ok(left == right, "Taylor formula of Lemma 3")
        for r, s in itertools.permutations(range(4), 2):
            # int (y_r d_s chi - y_s d_r chi) = 0
            def term(r, s):                       # int y_r d_s chi, one factor for each axis
                f = [mom1(0)] * 4
                f[r] = mom1(1)
                f[s] = dchi(0)
                return f[0] * f[1] * f[2] * f[3]
            diag = dchi(1) * mom1(0) ** 3         # the same integral for r = s
            ok(term(r, s) == 0 and diag != 0, "the orbital term has no leading part")


# ---------------------------------------------------------------- free currents
FF = [(A, B) for A in range(6) for B in range(A, 6)]
IFF = {p: i for i, p in enumerate(FF)}
XX = lambda a, nu, b: 21 + (a * 4 + nu) * 4 + b     # X_a d_nu X_b
NV = 85


def divergence(U):
    """Rows for d_mu j_mu = 0 on shell, with j_mu = sum_k c[U(mu, k)] (element k) of dimension 4."""
    rows = []
    for v in F1:
        for B in range(6):
            r = {}
            for mu in range(4):
                for A in range(6):
                    x = v.get((E4[mu], A), 0)
                    if x:
                        k = U(mu, IFF[min(A, B), max(A, B)])
                        r[k] = (r.get(k, 0) + x * (2 if A == B else 1)) % P
            rows.append(r)
    for i, v in enumerate(X1):
        for w in X1[i + 1:]:
            r = {}
            for mu, a, nu, b in itertools.product(range(4), repeat=4):
                x = (v.get((E4[mu], a), 0) * w.get((E4[nu], b), 0) - w.get((E4[mu], a), 0) * v.get((E4[nu], b), 0)) % P
                if x:
                    r[U(mu, XX(a, nu, b))] = x
            rows.append(r)
    for v in X2:
        for a in range(4):
            r = {}
            for mu, nu, b in itertools.product(range(4), repeat=3):
                x = v.get((up(E4[mu], nu), b), 0)
                if x:
                    r[U(mu, XX(a, nu, b))] = x
            rows.append(r)
    return rows


ONSHELL = [{i: 1} for i in range(21)] + [{XX(a, nu, b): v[E4[nu], b] for nu in range(4) for b in range(4) if (E4[nu], b) in v}
                                         for v in X1 for a in range(4)]


def rotation(a, b):
    """The proper rotation e_a -> e_b, e_b -> -e_a: matrix R and sqrt(2) times a lift."""
    R = one(4)
    R[a][a] = R[b][b] = 0
    R[b][a], R[a][b] = 1, P - 1
    for sg in (1, P - 1):
        S, Si = lin((1, one(4)), (sg, mm(G[a], G[b]))), lin((1, one(4)), (-sg, mm(G[a], G[b])))
        if all(mm(mm(S, G[m]), Si) == lin(*[(2 * R[n][m], G[n]) for n in range(4)]) for m in range(4)):
            return R, S
    raise AssertionError("lift")


def act(R, S):
    """Substitution of the rotated letters in the elements of dimension 4: element -> {element: coefficient}."""
    RF = [[0] * 6 for _ in range(6)]
    for A, (m, n) in enumerate(PAIRS):
        for k, l in itertools.permutations(range(4), 2):
            B, s = fidx(k, l)
            RF[A][B] = (RF[A][B] + s * R[m][k] * R[n][l]) % P
    M = {i: {} for i in range(NV)}
    for (A, B), i in IFF.items():
        for C, D in itertools.product(range(6), repeat=2):
            c = RF[A][C] * RF[B][D] % P
            if c:
                k = IFF[min(C, D), max(C, D)]
                M[i][k] = (M[i].get(k, 0) + c) % P
    for al, nu, be in itertools.product(range(4), repeat=3):
        for a2, n2, b2 in itertools.product(range(4), repeat=3):
            c = S[al][a2] * R[nu][n2] % P * S[be][b2] * HALF % P
            if c:
                M[XX(al, nu, be)][XX(a2, n2, b2)] = c
    return RF, M


def null_rows(expr):
    """expr: element -> {unknown: coefficient}; rows saying that it vanishes on shell."""
    out = []
    for r in ONSHELL:
        q = {}
        for k, x in r.items():
            for u, c in expr.get(k, {}).items():
                q[u] = (q.get(u, 0) + x * c) % P
        out.append(q)
    return out


def test_currents():
    ok([len(jets('F', n)) for n in range(3)] == [6, 16, 30], "jets of F")
    ok([len(jets('X', n)) for n in range(4)] == [4, 12, 24, 40], "jets of X")
    # dimension 7/2: F_A X_a
    U = lambda mu, A, a: (mu * 6 + A) * 4 + a
    rows = [{U(mu, A, a): v[E4[mu], A] for mu in range(4) for A in range(6) if (E4[mu], A) in v} for v in F1 for a in range(4)]
    rows += [{U(mu, A, a): v[E4[mu], a] for mu in range(4) for a in range(4) if (E4[mu], a) in v} for v in X1 for A in range(6)]
    sol = nullspace(rows, 96)
    ok(len(sol) == 4, "four conserved currents of dimension 7/2")
    cand, chir = [], []
    for c in range(4):                             # (F_{mn} gamma_m gamma_n gamma_mu X)_c
        r = {}
        for mu in range(4):
            for A, (m, n) in enumerate(PAIRS):
                M = mm(mm(G[m], G[n]), G[mu])
                for a in range(4):
                    if M[c][a]:
                        r[U(mu, A, a)] = M[c][a]
        cand.append(r)
    ok(rank(cand) == 4 and rank(cand + [dict(enumerate(v)) for v in sol]) == 4, "they are the supercurrent")
    # chirality: component c carries one chirality of X and one duality of F
    dual = [[0] * 6 for _ in range(6)]
    for A, (m, n) in enumerate(PAIRS):
        B, s = fidx(*[k for k in range(4) if k not in (m, n)])
        perm = [m, n] + [k for k in range(4) if k not in (m, n)]
        sgn = (-1) ** sum(perm[i] > perm[j] for i in range(4) for j in range(i + 1, 4))
        dual[A][B] = s * sgn
    diag = [G5[i][i] for i in range(4)]
    ok(all(G5[i][j] == 0 for i in range(4) for j in range(4) if i != j) and all(x in (1, P - 1) for x in diag), "gamma_5 diagonal")
    for c in range(4):
        seen = {(diag[a]) for (u, x) in cand[c].items() for a in (u % 4,)}
        ok(seen == {(-diag[c]) % P}, "chirality of the letter X")
        for mu, a in itertools.product(range(4), repeat=2):
            v = [cand[c].get(U(mu, A, a), 0) for A in range(6)]
            w = [sum(v[A] * dual[A][B] for A in range(6)) % P for B in range(6)]
            chir.append((diag[c], v, w))
    sign = {}
    for ch, v, w in chir:
        if any(v):
            e = 1 if v == w else (-1 if v == [(-x) % P for x in w] else 0)
            ok(e != 0 and sign.setdefault(ch, e) == e, "duality of the letter F")
    ok(sorted(sign.values()) == [-1, 1], "opposite dualities")
    # dimension 3, tensors X_a X_b (a < b): no symmetric conserved one
    AB = list(itertools.combinations(range(4), 2))
    V = lambda nu, mu, k: (nu * 4 + mu) * 6 + k
    rows = []
    for nu in range(4):
        for v in X1:
            for a in range(4):
                r = {}
                for mu in range(4):
                    for b in range(4):
                        if b != a and (E4[mu], b) in v:
                            k = V(nu, mu, AB.index((min(a, b), max(a, b))))
                            r[k] = (r.get(k, 0) + v[E4[mu], b] * (1 if b < a else -1)) % P
                rows.append(r)
    axial = nullspace(rows, 96)
    ok(len(axial) == 4, "dimension 3: only the axial current for each value of the second index")
    C = charge_matrix()
    for nu in range(4):
        cur = {}
        for mu in range(4):
            M = mm(mm(C, G[mu]), G5)
            for a, b in AB:
                ok((M[a][b] + M[b][a]) % P == 0, "antisymmetric")
                if M[a][b]:
                    cur[V(nu, mu, AB.index((a, b)))] = M[a][b]
        ok(cur and all(sum(x * cur.get(k, 0) for k, x in r.items()) % P == 0 for r in rows), "axial current")
    rows += [{V(nu, mu, k): 1, V(mu, nu, k): P - 1} for nu in range(4) for mu in range(nu) for k in range(6)]
    ok(len(nullspace(rows, 96)) == 0, "no symmetric conserved tensor of dimension 3")
    # dimension 4
    ok(NV - rank(ONSHELL) == 16, "null elements of dimension 4")
    ok(len(nullspace(divergence(lambda mu, k: mu * NV + k), 4 * NV)) - 4 * 16 == 50, "conserved vectors of dimension 4")
    W = lambda nu, mu, k: (nu * 4 + mu) * NV + k
    rows = []
    for nu in range(4):
        rows += divergence(lambda mu, k: W(nu, mu, k))
    for mu in range(4):
        for nu in range(mu):
            rows += null_rows({k: {W(nu, mu, k): 1, W(mu, nu, k): P - 1} for k in range(NV)})
    ok(len(nullspace(rows, 16 * NV)) - 256 == 8, "symmetric conserved tensors")
    sym = list(rows)
    for a, b in ((0, 1), (1, 2), (2, 3)):
        R, S = rotation(a, b)
        RF, M = act(R, S)
        for v in F1:                               # the substitution maps solutions to solutions
            w = {}
            for (m, A), x in v.items():
                for n, B in itertools.product(range(4), range(6)):
                    c = R[n][m.index(1)] * RF[B][A] % P
                    if c:
                        w[E4[n], B] = (w.get((E4[n], B), 0) + c * x) % P
            keys = sorted(set(k for u in F1 for k in u) | set(w))
            enc = lambda u: {keys.index(k): x for k, x in u.items()}
            ok(rank([enc(u) for u in F1] + [enc(w)]) == 16, "rotated solution")
        for nu, mu in itertools.product(range(4), repeat=2):
            ex = {k: {} for k in range(NV)}
            for i in range(NV):
                for k, c in M[i].items():
                    ex[k][W(nu, mu, i)] = c
            for n, m in itertools.product(range(4), repeat=2):
                y = R[nu][n] * R[mu][m] % P
                if y:
                    for k in range(NV):
                        u = W(n, m, k)
                        ex[k][u] = (ex[k].get(u, 0) - y) % P
            rows += null_rows(ex)
    ok(len(nullspace(rows, 16 * NV)) - 256 == 2, "two covariant ones")
    # T^F and T^X are among them, and are independent modulo null elements
    tF, tX = {}, {}
    for nu, mu in itertools.product(range(4), repeat=2):
        for r in range(4):
            if r not in (mu, nu):
                (A, s), (B, t) = fidx(mu, r), fidx(nu, r)
                k = W(nu, mu, IFF[min(A, B), max(A, B)])
                tF[k] = (tF.get(k, 0) + s * t) % P
        if mu == nu:
            for A in range(6):
                k = W(nu, mu, IFF[A, A])
                tF[k] = (tF.get(k, 0) - HALF) % P
        for x, y in ((mu, nu), (nu, mu)):
            M = mm(C, G[x])
            for a, b in itertools.product(range(4), repeat=2):
                if M[a][b]:
                    k = W(nu, mu, XX(a, y, b))
                    tX[k] = (tX.get(k, 0) + M[a][b]) % P
    for t in (tF, tX):
        for r in rows:
            if sum(x * t.get(k, 0) for k, x in r.items()) % P:
                ok(False, "stress tensors solve all conditions")
        COUNT_ROWS(len(rows))
    null = nullspace([{W(nu, mu, k): x for k, x in r.items()} for r in ONSHELL for nu in range(4) for mu in range(4)], 16 * NV)
    null = [{i: x for i, x in enumerate(v) if x} for v in null]
    ok(rank(null) == 256 and rank(null + [tF, tX]) == 258, "independent modulo null elements")


def COUNT_ROWS(n):
    global COUNT
    COUNT += n


def charge_matrix():
    """C with C gamma_mu C^-1 = -gamma_mu^T, so that C gamma_mu is symmetric and C antisymmetric."""
    rows = []
    for m in range(4):
        for i, j in itertools.product(range(4), repeat=2):
            r = {}
            for k in range(4):
                r[i * 4 + k] = (r.get(i * 4 + k, 0) + G[m][k][j]) % P
                r[k * 4 + j] = (r.get(k * 4 + j, 0) + G[m][k][i]) % P
            rows.append(r)
    sol = nullspace(rows, 16)
    ok(len(sol) == 1, "charge matrix is unique")
    return [sol[0][4 * i:4 * i + 4] for i in range(4)]


def test_charges():
    """(6): Q_a A_mu = (C gamma_mu X)_a, Q_a X_b = k sum F_mn (gamma_m gamma_n)_{ba}, on shell."""
    C = charge_matrix()
    CG = [mm(C, g) for g in G]
    ok(all(m == tr(m) for m in CG) and C == [[-x % P for x in r] for r in tr(C)], "symmetry of C gamma")
    GG = [mm(G[m], G[n]) for m, n in PAIRS]
    chi = [G5[i][i] for i in range(4)]
    k = 1
    # {Q_a, Q_b} on X_c: Q_b X_c = k F_mn GG[c][b]; Q_a F_mn = d_m (C g_n X)_a - d_n (C g_m X)_a
    kap = set()
    for a, b, c in itertools.product(range(4), repeat=3):
        lhs = {}
        for x, y in ((a, b), (b, a)):
            for A, (m, n) in enumerate(PAIRS):
                for d in range(4):
                    for mu, v in ((m, CG[n][x][d]), (n, -CG[m][x][d])):
                        t = k * GG[A][c][y] * v % P
                        if t:
                            lhs[E4[mu], d] = (lhs.get((E4[mu], d), 0) + t) % P
        for v in X1:
            l = sum(t * v.get(q, 0) for q, t in lhs.items()) % P
            r = sum(CG[nu][a][b] * v.get((E4[nu], c), 0) for nu in range(4)) % P
            if chi[a] == chi[b]:
                ok(l == 0 and r == 0, "equal chiralities on X")
            elif r:
                kap.add(l * inv(r) % P)
            else:
                ok(l == 0, "bracket on X")
    # on F_rs: Q_b F_rs = d_r (C g_s X)_b - d_s (C g_r X)_b, Q_a X_d = k F GG[d][a]
    for a, b in itertools.product(range(4), repeat=2):
        for B, (r_, s_) in enumerate(PAIRS):
            lhs = {}
            for x, y in ((a, b), (b, a)):
                for A in range(6):
                    for mu, M in ((r_, mm(CG[s_], GG[A])), (s_, [[-t for t in row] for row in mm(CG[r_], GG[A])])):
                        t = k * M[y][x] % P
                        if t:
                            lhs[E4[mu], A] = (lhs.get((E4[mu], A), 0) + t) % P
            for v in F1:
                l = sum(t * v.get(q, 0) for q, t in lhs.items()) % P
                r = sum(CG[nu][a][b] * v.get((E4[nu], B), 0) for nu in range(4)) % P
                if chi[a] == chi[b]:
                    ok(l == 0 and r == 0, "equal chiralities on F")
                elif r:
                    kap.add(l * inv(r) % P)
                else:
                    ok(l == 0, "bracket on F")
    ok(len(kap) == 1 and 0 not in kap, "one nonzero constant for both letters")
    # which letters are moved: Q_a X_b only for equal chirality, d(C g X)_a only for the other one
    for a, b in itertools.product(range(4), repeat=2):
        same = chi[a] == chi[b]
        ok(any(m[b][a] for m in GG) <= same, "Q X")
        ok(any(m[a][b] for m in CG) <= (not same), "Q F")
    # duality: for one chirality of the charge only one duality of F is moved, and it is the other one than in Q X
    for ch in (1, P - 1):
        idx = [i for i in range(4) if chi[i] == ch]
        # Q_a X_b picks sum F_mn GG[b][a]: rows span one duality
        inX = [[m[b][a] for m in GG] for a in idx for b in idx]
        ok(rank([dict(enumerate(r)) for r in inX]) == 3, "Q X has three components of F")
        moved = []
        for a in idx:
            for v in X1:
                w = []
                for (m, n) in PAIRS:
                    w.append(sum(v.get((E4[m], d), 0) * CG[n][a][d] - v.get((E4[n], d), 0) * CG[m][a][d] for d in range(4)) % P)
                moved.append(w)
        ok(rank([dict(enumerate(r)) for r in moved]) == 3, "Q F has three components")
        dual = {(0, 1): ((2, 3), 1), (0, 2): ((1, 3), -1), (0, 3): ((1, 2), 1)}
        eig = []
        for vecs in (inX, moved):
            es = set()
            for w in vecs:
                sd = [0] * 6
                for p, (q, s) in dual.items():
                    sd[PAIRS.index(p)], sd[PAIRS.index(q)] = s * w[PAIRS.index(q)] % P, s * w[PAIRS.index(p)] % P
                if any(w):
                    es.add(1 if sd == [x % P for x in w] else (-1 if sd == [-x % P for x in w] else 0))
            eig.append(es)
        ok(len(eig[0]) == len(eig[1]) == 1 and eig[0] != eig[1] and 0 not in eig[0] | eig[1], "opposite dualities in (6)")
    # Noether: the divergence of F_mn gamma_m gamma_n gamma_mu X uses the field equations only
    rng = random.Random(3)
    for _ in range(6):
        d = {(m, A): rng.randrange(P) for m in range(4) for A in range(6)}
        # impose the Bianchi identity by F = dA with random second derivatives of A
        a2 = {(m, n, r): 0 for m in range(4) for n in range(4) for r in range(4)}
        for m in range(4):
            for n in range(m, 4):
                for r in range(4):
                    a2[m, n, r] = a2[n, m, r] = rng.randrange(P)
        for m in range(4):
            for A, (r, s) in enumerate(PAIRS):
                d[m, A] = (a2[m, r, s] - a2[m, s, r]) % P
        x = [rng.randrange(P) for _ in range(4)]
        div = [0] * 4
        for mu in range(4):
            for A, (m, n) in enumerate(PAIRS):
                M = mm(GG[A], G[mu])
                for i in range(4):
                    div[i] = (div[i] + d[mu, A] * sum(M[i][j] * x[j] for j in range(4))) % P
        eom = [sum(fidx(m, n)[1] * d[m, fidx(m, n)[0]] for m in range(4) if m != n) % P for n in range(4)]
        want = [sum(eom[n] * G[n][i][j] * x[j] for n in range(4) for j in range(4)) % P for i in range(4)]
        ok(any(want) and div == [-w % P for w in want], "divergence of the supercurrent is a field equation")


def test_lifts():
    """The two spinor representations of the lifted proper signed permutations: irreducible and inequivalent."""
    chi = [G5[i][i] for i in range(4)]
    A, B = [i for i in range(4) if chi[i] == 1], [i for i in range(4) if chi[i] == P - 1]
    lifts = [rotation(a, b)[1] for a, b in ((0, 1), (1, 2), (2, 3))]
    ok(all(S[i][j] == 0 for S in lifts for i in A for j in B) and all(S[j][i] == 0 for S in lifts for i in A for j in B), "blocks")
    for I, J, dim in ((A, A, 1), (B, B, 1), (A, B, 0), (B, A, 0)):
        rows = []
        for S in lifts:                            # M S_J = S_I M, M from J to I
            for i, j in itertools.product(range(2), repeat=2):
                r = {}
                for k in range(2):
                    r[i * 2 + k] = (r.get(i * 2 + k, 0) + S[J[k]][J[j]]) % P
                    r[k * 2 + j] = (r.get(k * 2 + j, 0) - S[I[i]][I[k]]) % P
                rows.append(r)
        ok(len(nullspace(rows, 4)) == dim, "Schur")


def test_spin_bracket():
    """The commutator of the moment with a shell: vector part and orbital part combine to a divergence."""
    rng = random.Random(4)
    for _ in range(10):
        f = rpoly(rng, 4)
        for r, s in itertools.permutations(range(4), 2):
            for lam in range(4):                   # coefficient of J_lam
                vec = padd((int(lam == s), pder(f, r)), (-int(lam == r), pder(f, s)))
                orb = padd((-1, L(r, s, pder(f, lam))))
                ok(padd((1, vec), (1, orb), (1, pder(L(r, s, f), lam))) == {}, "spin of the charge")


if __name__ == "__main__":
    t0 = time.time()
    for t in (test_exponents, test_chain, test_moments, test_lifts, test_charges, test_spin_bracket, test_currents):
        c = COUNT
        t()
        print("%-14s %6d comparisons  %5.1f s" % (t.__name__[5:], COUNT - c, time.time() - t0), flush=True)
    print("PASS", COUNT)
