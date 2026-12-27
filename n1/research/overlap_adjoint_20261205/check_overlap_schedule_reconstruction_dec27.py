#!/usr/bin/env python3
"""Finite checks for overlap_schedule_reconstruction_dec27.md.

All numbers are rational or Gaussian rational. The rotations are products of plane rotations
whose half angles have rational sine and cosine. The group SU(2) is replaced by its subgroup of eight unit quaternions, so that
integrals over the links are finite sums. The physical functional is a small reflection positive chain.
No limit, no estimate and no integral of the theory is tested.
"""
import itertools
import random
from fractions import Fraction as Q

random.seed(271227)
COUNT = {}


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


class Z:                                                    # Gaussian rational
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(s, o):
        return Z(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return Z(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        return Z(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)

    def __eq__(s, o):
        return s.a == o.a and s.b == o.b

    def bar(s):
        return Z(s.a, -s.b)

    def inv(s):
        n = s.a * s.a + s.b * s.b
        return Z(s.a / n, -s.b / n)


O, I, IM = Z(0), Z(1), Z(0, 1)


def mm(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), O) for j in range(len(B[0]))] for i in range(len(A))]


def tr(A):
    return [list(r) for r in zip(*A)]


def sc(c, A):
    return [[c * x for x in r] for r in A]


def add(A, B):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(A, B)]


def one(n):
    return [[I if i == j else O for j in range(n)] for i in range(n)]


def rz(k=9):
    return Z(Q(random.randint(-k, k), random.randint(1, 5)), Q(random.randint(-k, k), random.randint(1, 5)))


def rq(k=9):
    return Q(random.randint(-k, k), random.randint(1, 5))


# ---------------------------------------------------------------- 1. spin and vector rotations
SIG = [[[O, I], [I, O]], [[O, O - IM], [IM, O]], [[I, O], [O, O - I]]]


def block(a, b, c, d):
    return [a[0] + b[0], a[1] + b[1], c[0] + d[0], c[1] + d[1]]


Z2 = [[O, O], [O, O]]
GAM = [block(Z2, sc(O - IM, s), sc(IM, s), Z2) for s in SIG] + [block(Z2, one(2), one(2), Z2)]
M1 = Z(-1)
for a, b in itertools.product(range(4), repeat=2):
    ok(add(mm(GAM[a], GAM[b]), mm(GAM[b], GAM[a])) == sc(Z(2 if a == b else 0), one(4)), "Clifford relations")
CH = None
for a, b in itertools.combinations(range(4), 2):
    for c in (I, IM):
        X = sc(c, mm(GAM[a], GAM[b]))
        if (all(x.b == 0 for r in X for x in r) and tr(X) == sc(M1, X) and mm(X, X) == sc(M1, one(4))
                and all(mm(tr(g), X) == sc(M1, mm(X, g)) for g in GAM)):
            CH = X
ok(CH is not None, "charge matrix")
CINV = sc(M1, CH)
ok(mm(CH, CINV) == one(4), "charge matrix")
HALF_ANGLES = [(Q(3, 5), Q(4, 5)), (Q(5, 13), Q(-12, 13)), (Q(15, 17), Q(8, 17)), (Q(-7, 25), Q(24, 25))]


def rotation(k):
    """S(u), its inverse, and R with S^{-1} gamma_a S = sum_b R_ab gamma_b."""
    s, si = one(4), one(4)
    for _ in range(k):
        a, b = random.sample(range(4), 2)
        c, d = random.choice(HALF_ANGLES)
        g = mm(GAM[a], GAM[b])
        s = mm(s, add(sc(Z(c), one(4)), sc(Z(d), g)))
        si = mm(add(sc(Z(c), one(4)), sc(Z(-d), g)), si)
    R = []
    for a in range(4):
        X = mm(mm(si, GAM[a]), s)
        row = []
        for b in range(4):
            Y = mm(X, GAM[b])
            t = sum((Y[i][i] for i in range(4)), O)
            ok(t.b == 0, "rotation is real")
            row.append(t.a / 4)
        ok(X == [[sum((Z(row[b]) * GAM[b][i][j] for b in range(4)), O) for j in range(4)] for i in range(4)],
           "spin action on vectors")
        R.append(row)
    return s, si, R


def det(M):
    n = len(M)
    M = [r[:] for r in M]
    d = Q(1)
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None:
            return Q(0)
        if p != i:
            M[i], M[p], d = M[p], M[i], -d
        d *= M[i][i]
        for r in range(i + 1, n):
            f = M[r][i] / M[i][i]
            M[r] = [x - f * y for x, y in zip(M[r], M[i])]
    return d


def qmm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def qone(n):
    return [[Q(int(i == j)) for j in range(n)] for i in range(n)]


PLANES = list(itertools.combinations(range(4), 2))


def two_form(R):
    return [[R[m][r] * R[n][s] - R[m][s] * R[n][r] for r, s in PLANES] for m, n in PLANES]


ROT = [rotation(k) for k in (1, 2, 3, 4, 5, 6)]
for s, si, R in ROT:
    ok(mm(s, si) == one(4), "spin inverse")
    ok(mm(mm(tr(s), CH), s) == CH, "S^T C S = C")
    ok(mm(mm(tr(s), CINV), s) == CINV, "S^T C^-1 S = C^-1")
    ok(qmm(R, tr(R)) == qone(4) and det(R) == 1, "R in SO(4)")
    L = two_form(R)
    ok(qmm(L, tr(L)) == qone(6), "two-form matrix is orthogonal")
    # the pairing of two rows at one point, each with a two-form index and a clover or polar type
    kap, tau = Q(random.randint(1, 9), 7), Q(random.randint(1, 9), 11)
    G2 = [[3 * kap, tau], [tau, Q(1, 2)]]
    for _ in range(3):
        f = [[[rz() for _ in range(4)] for _ in PLANES] for _ in range(2)]      # type, plane, spin
        g = [[[rz() for _ in range(4)] for _ in PLANES] for _ in range(2)]

        def move(h):
            return [[[sum((Z(L[p][q]) * s[i][j] * h[t][q][j] for q in range(6) for j in range(4)), O)
                      for i in range(4)] for p in range(6)] for t in range(2)]

        def pair(h, k):
            return sum((Z(G2[t][u]) * h[t][p][i] * CINV[i][j] * k[u][p][j] for t in range(2) for u in range(2)
                        for p in range(6) for i in range(4) for j in range(4) if CINV[i][j] != O), O)
        ok(pair(move(f), move(g)) == pair(f, g), "clover and polar contacts are invariant")
# a reflection instead of a rotation changes the sign of the charge pairing
for g in GAM:
    ok(mm(mm(tr(g), CINV), g) == sc(M1, CINV), "a reflection changes the sign")

# ---------------------------------------------------------------- 2. the numbers kappa and the clover metric
U4, SIN4 = [0, 2, 4, 2], [0, 1, 0, -1]                       # 4 sin^2(k/2), sin k for k = 0, pi/2, pi, 3pi/2


def clover_metric():
    """Same-site covariance of the six clover averages for the curl projection on the lattice of side 4."""
    out = [[Q(0)] * 6 for _ in range(6)]
    for k in itertools.product(range(4), repeat=4):
        u = [U4[j] for j in k]
        if sum(u) == 0:
            continue
        c2 = [1 - Q(x, 4) for x in u]                        # cos^2(k/2)
        sn = [SIN4[j] for j in k]
        for p, (m, n) in enumerate(PLANES):
            for q, (r, s) in enumerate(PLANES):
                v = Q(0)
                # sum over the shared axis; 4 cos sin cos sin (half angles) = sin k sin k
                for (a, x, e), (b, y, f) in itertools.product(((m, n, 1), (n, m, -1)), ((r, s, 1), (s, r, -1))):
                    if x == y:
                        v += e * f * c2[x] * (c2[a] * u[a] if a == b else sn[a] * sn[b])
                out[p][q] += v / sum(u) / 4 ** 4
    return out


MET = clover_metric()
for p in range(6):
    for q in range(6):
        ok(MET[p][q] == (MET[0][0] if p == q else 0), "clover metric is a multiple of one")
ok(MET[0][0] > 0, "kappa is positive")


def kappa(u1):                                               # u1 = the values of 4 sin^2(k/2) on one axis
    n, K = len(u1), {p: Q(0) for p in PLANES}
    for u in itertools.product(u1, repeat=4):
        if sum(u):
            for a, b in PLANES:
                K[a, b] += (1 - Q(u[a], 4)) * (1 - Q(u[b], 4)) * Q(u[a] + u[b], sum(u)) / n ** 4
    return set(K.values())


ok(kappa(U4) == {MET[0][0]}, "the formula for kappa on the side 4")
# the polar part of Y R is the polar part of Y times R: use Y = T W with T positive, W W^T = 1
for s, si, R in ROT:
    L = two_form(R)
    L2 = two_form(random.choice(ROT)[2])
    W = L2[:3]
    B = [[Q(random.randint(-3, 3)) for _ in range(3)] for _ in range(3)]
    T = [[sum(B[i][k] * B[j][k] for k in range(3)) + (1 if i == j else 0) for j in range(3)] for i in range(3)]
    Y = qmm(T, W)
    ok(qmm(Y, tr(Y)) == qmm(T, T), "polar decomposition")
    YL = qmm(Y, tr(L))
    ok(qmm(YL, tr(YL)) == qmm(T, T) and YL == qmm(T, qmm(W, tr(L))), "polar part rotates as a two-form")

# ---------------------------------------------------------------- 3. the law of the links on polygons
QUAT = [(s, a) for s in (1, -1) for a in range(4)]           # +-1, +-i, +-j, +-k
MUL = {}
for a, b in itertools.product(range(4), repeat=2):
    if a == 0 or b == 0:
        MUL[a, b] = (1, a + b)
    elif a == b:
        MUL[a, b] = (-1, 0)
    else:
        c = 6 - a - b
        MUL[a, b] = (1 if (a, b, c) in ((1, 2, 3), (2, 3, 1), (3, 1, 2)) else -1, c)


def gm(x, y):
    s, c = MUL[x[1], y[1]]
    return (x[0] * y[0] * s, c)


def gi(x):
    return x if x[1] == 0 else (-x[0], x[1])


def gt(x):
    return 2 * x[0] if x[1] == 0 else 0


for x, y, z in itertools.product(QUAT, repeat=3):
    ok(gm(gm(x, y), z) == gm(x, gm(y, z)), "quaternion group")


def line_key(p, q):
    """Canonical line through p, q and the parameters of both points on it."""
    d = [b - a for a, b in zip(p, q)]
    n = max(range(4), key=lambda i: (abs(d[i]), -i))
    d = [x / d[n] for x in d]
    base = tuple(a - p[n] * x for a, x in zip(p, d))
    return (n, tuple(d), base), p[n], q[n]


def intervals(polys):
    pts = {}
    for P in polys:
        for p, q in zip(P, P[1:] + P[:1]):
            k, s, t = line_key(p, q)
            pts.setdefault(k, set()).update((s, t))
    words, index = [], {}
    for P in polys:
        w = []
        for p, q in zip(P, P[1:] + P[:1]):
            k, s, t = line_key(p, q)
            cut = sorted(x for x in pts[k] if min(s, t) <= x <= max(s, t))
            seg = [(index.setdefault((k, a, b), len(index)), 1) for a, b in zip(cut, cut[1:])]
            w += seg if s < t else [(i, -1) for i, _ in reversed(seg)]
        words.append(w)
    return words, len(index)


def expect(polys, powers):
    """Mean of prod tr(W_P)^power with one uniform group element on each distinct interval."""
    words, n = intervals(polys)
    # intervals that occur in the same words with the same neighbours are integrated as one
    uses = {}
    for a, w in enumerate(words):
        for i, e in w:
            uses.setdefault(i, []).append((a, e))
    order = {}
    for a, w in enumerate(words):
        order[a] = [i for i, _ in w]
    merged = True
    while merged:                                            # an interval next to another with the same uses
        merged = False
        for a, w in enumerate(words):
            for x in range(len(w)):
                (i, e), (j, f) = w[x], w[(x + 1) % len(w)]
                if i == j or len(w) < 2:
                    continue
                good = True
                for v in words:
                    for y in range(len(v)):
                        if v[y][0] == i or v[y][0] == j:
                            nx, pv = v[(y + 1) % len(v)], v[y - 1]
                            if v[y][0] == i and not (nx == (j, f * v[y][1] * e) and v[y][1] == e
                                                     or pv == (j, f * v[y][1] * e) and v[y][1] == -e):
                                good = False
                            if v[y][0] == j and not (pv == (i, e * v[y][1] * f) and v[y][1] == f
                                                     or nx == (i, e * v[y][1] * f) and v[y][1] == -f):
                                good = False
                if good:
                    words = [[z for z in v if z[0] != j] for v in words]
                    merged = True
                    break
            if merged:
                break
    names = sorted({i for w in words for i, _ in w})
    if len(names) > 6:
        raise ValueError("too many variables")
    total = 0
    for g in itertools.product(QUAT, repeat=len(names)):
        val = dict(zip(names, g))
        p = 1
        for w, m in zip(words, powers):
            h = (1, 0)
            for i, e in w:
                h = gm(h, val[i] if e > 0 else gi(val[i]))
            p *= gt(h) ** m
            if p == 0:
                break
        total += p
    return Q(total, 8 ** len(names))


def V(*x):
    return tuple(Q(a) for a in x)


SQ = [V(0, 0, 0, 0), V(2, 0, 0, 0), V(2, 2, 0, 0), V(0, 2, 0, 0)]
SH = [V(1, 0, 0, 0), V(3, 0, 0, 0), V(3, 0, 2, 0), V(1, 0, 2, 0)]                    # overlaps SQ on (1,2)
IN = [V(0, 0, 0, 0), V(1, 0, 0, 0), V(2, 0, 0, 0), V(2, 1, 0, 0), V(2, 2, 0, 0), V(0, 2, 0, 0)]   # SQ subdivided
RV = list(reversed(SQ))
TRI = [V(0, 0, 0, 0), V(1, 2, 3, 1), V(2, 2, 0, 0)]                                 # diagonal of SQ, nonaxial
TRJ = [V(2, 2, 0, 0), V(0, 0, 0, 0), V(0, 0, 1, 5)]                                 # shares that diagonal
HAL = [V(1, 1, 0, 0), V(0, 0, 0, 0), V(5, 0, 1, 2)]                                 # half of that diagonal
CASES = [([SQ], [1]), ([SQ], [2]), ([SQ], [4]), ([SQ, SH], [1, 1]), ([SQ, SH], [2, 2]), ([SQ, IN], [1, 1]),
         ([SQ, IN], [2, 2]), ([SQ, RV], [1, 1]), ([SQ, RV], [3, 1]), ([TRI, TRJ], [1, 1]), ([TRI, TRJ], [2, 2]),
         ([TRI, HAL], [2, 2]), ([SQ, TRI], [2, 2]), ([SQ, SH, TRI], [2, 2, 2])]
MOVES = [(R, [rq() for _ in range(4)]) for _, _, R in ROT]


def act(R, v, P):
    return [tuple(sum(R[i][j] * p[j] for j in range(4)) + v[i] for i in range(4)) for p in P]


VAL = [expect(c, m) for c, m in CASES]
ok(VAL[:3] == [0, 1, 4] and VAL[5] == 1 and VAL[7] == 1, "known group integrals")
for (c, m), val in zip(CASES, VAL):
    for R, v in MOVES:
        ok(expect([act(R, v, P) for P in c], m) == val, "links: common motion")
for R, v in MOVES:                                           # one of two equal polygons moved alone
    ok(expect([SQ, act(R, v, SQ)], [1, 1]) == 0, "links: a single moved polygon is independent")

# ---------------------------------------------------------------- 4. contacts, order and reflection


def pf(K):
    n = len(K)
    if n == 0:
        return I
    if n % 2:
        return O
    s = O
    for j in range(1, n):
        if K[0][j] == O:
            continue
        idx = [x for x in range(1, n) if x != j]
        t = K[0][j] * pf([[K[a][b] for b in idx] for a in idx])
        s = s + t if j % 2 else s - t
    return s


def skew(n):
    K = [[O] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            K[i][j] = rz()
            K[j][i] = O - K[i][j]
    return K


K = skew(4)
ok(pf(K) == K[0][1] * K[2][3] - K[0][2] * K[1][3] + K[0][3] * K[1][2], "pairing sum on four rows")
for n, m in itertools.product(range(5), repeat=2):
    for _ in range(3):
        K, L = skew(n), skew(m)                              # field contractions in the two halves
        # the reflected word: reversed order, k(Theta a, Theta b) = - conj k(a, b)
        KR = [[O - K[n - 1 - i][n - 1 - j].bar() for j in range(n)] for i in range(n)]
        ok(pf(KR) == pf(K).bar(), "reading of a reflected word")
        J = [r + [O] * m for r in KR] + [[O] * n + r for r in L]
        ok(pf(J) == pf(K).bar() * pf(L), "the measured parts of two halves factor")

# ---------------------------------------------------------------- 5. the form of the joint hierarchy


def rank(M):
    M = [r[:] for r in M]
    r = 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(r, len(M)) if M[i][c] != O), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        q = M[r][c].inv()
        for i in range(r + 1, len(M)):
            if M[i][c] != O:
                f = M[i][c] * q
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


# physical chain: ground state (1,1,1), transfer matrix T with T Omega = Omega, diagonal fields
A3 = [[Q(1, 3)] * 3 for _ in range(3)]
B3 = [[Q(1, 2), Q(-1, 2), 0], [Q(-1, 2), Q(1, 2), 0], [0, 0, 0]]
T3 = [[Z(A3[i][j] + Q(1, 3) * B3[i][j]) for j in range(3)] for i in range(3)]        # eigenvalues 1, 1/3, 0
FIELD = [[I, I, I], [I, M1, O], [I, IM, Z(2)], [Z(0, 3), I, I]]


def vec(word):                                               # fields at the times 1, 2, ... applied to the vacuum
    v = [I, I, I]
    for f in reversed(word):
        v = [FIELD[f][i] * v[i] for i in range(3)]
        v = [sum((T3[i][j] * v[j] for j in range(3)), O) for i in range(3)]
    return v


PHYS = [w for n in range(3) for w in itertools.product(range(4), repeat=n)]
VEC = [vec(w) for w in PHYS]


def form(x, y):
    return sum((a.bar() * b for a, b in zip(x, y)), O) * Z(Q(1, 3))


def corr(x, y):
    """The expectation of (Theta x) y as one word on the whole time axis, without the vectors."""
    u = [Z(Q(1, 3))] * 3
    for f in reversed(x):                                    # the reflected fields, from the earliest time on
        u = [u[i] * FIELD[f][i].bar() for i in range(3)]
        u = [sum((u[i] * T3[i][j] for i in range(3)), O) for j in range(3)]
    for f in y:
        u = [sum((u[i] * T3[i][j] for i in range(3)), O) for j in range(3)]
        u = [u[j] * FIELD[f][j] for j in range(3)]
    return sum(u, O)


CORR = [[corr(x, y) for y in PHYS] for x in PHYS]
for i, j in itertools.product(range(len(PHYS)), repeat=2):
    ok(CORR[i][j] == form(VEC[i], VEC[j]), "the chain is reflection positive")

# measured words: a polygon trace to a power, then rows with a skew matrix of contractions
MEAS = [(None, 0, skew(0)), (SQ, 1, skew(0)), (SQ, 2, skew(0)), (None, 0, skew(2)), (TRI, 2, skew(4)), (None, 0, skew(3))]


def number(M):
    return Z(expect([M[0]], [M[1]]) if M[0] else 1) * pf(M[2])


def shift(P):
    return [tuple(list(p[:3]) + [p[3] + 20]) for p in P]


def mirror(P):
    return [tuple(list(p[:3]) + [-p[3] - 20]) for p in P]


def joint(M, L):                                             # the measured factor of (Theta M) L, computed as one word
    pol = [(mirror(M[0]), M[1])] if M[0] else []
    pol += [(shift(L[0]), L[1])] if L[0] else []
    links = expect([p for p, _ in pol], [m for _, m in pol]) if pol else 1
    n, m = len(M[2]), len(L[2])
    KR = [[O - M[2][n - 1 - i][n - 1 - j].bar() for j in range(n)] for i in range(n)]
    return Z(links) * pf([r + [O] * m for r in KR] + [[O] * n + r for r in L[2]])


NUM = [number(M) for M in MEAS]
ok(NUM[0] == I and NUM[1] == O and NUM[2] == I and NUM[5] == O, "measured numbers")
FAC = [[joint(M, L) for L in MEAS] for M in MEAS]
for i, j in itertools.product(range(len(MEAS)), repeat=2):
    ok(FAC[i][j] == NUM[i].bar() * NUM[j], "measured factor of the form")
KEYS = [(a, b) for a in range(len(MEAS)) for b in range(len(PHYS))]
GRAM = [[FAC[a][c] * CORR[b][d] for c, d in KEYS] for a, b in KEYS]          # Theorem 1 is put in here
E = [[NUM[a] * x for x in VEC[b]] for a, b in KEYS]
SAMPLE = random.sample(range(len(KEYS)), 40)
ok(all(GRAM[i][j] == form(E[i], E[j]) for i in SAMPLE for j in SAMPLE), "the joint form is the form of E")
ok(rank(CORR) == 2 and rank(GRAM) == rank(CORR), "the joint form has the physical rank")
# a read that is correlated with the physical chain is not a number: the rank grows
READ = [[I, O, O], [O, I, O], [O, O, I]]
BIG = VEC + [[READ[r][i] * v[i] for i in range(3)] for r in range(3) for v in VEC]
ok(rank([[form(x, y) for y in BIG] for x in BIG]) == 3, "a correlated read enlarges the space")

# ---------------------------------------------------------------- 6. cell sources


def hat(x, c):
    return max(Q(0), 1 - abs(x - c))


def cell_contact(u, v, c, d):                                # equal corners of cells u <= v, one dimension
    n = int(6 / v)
    return sum(u * hat(j * v, c) * hat(j * v, d) for j in range(-n, n + 1))


C0, D0 = Q(1, 7), Q(3, 5)
EX = Q(0)                                                    # integral of the product of two hats, exactly
BR = sorted({C0 - 1, C0, C0 + 1, D0 - 1, D0, D0 + 1})
for a, b in zip(BR, BR[1:]):
    f = [hat(x, C0) * hat(x, D0) for x in (a, (a + b) / 2, b)]
    EX += (b - a) * (f[0] + 4 * f[1] + f[2]) / 6
for e in range(1, 5):
    v = Q(1, 3 ** e)
    u = v / 9
    c0 = cell_contact(u, v, C0, D0)
    ok(cell_contact(u, v, C0 + v, D0 + v) == c0 and cell_contact(u, v, C0 - 2 * v, D0 - 2 * v) == c0,
       "cells: translation by the large grid")
    ok(cell_contact(u, v, C0 + v / 2, D0 + v / 2) != c0, "cells: another translation changes the contact")
    ok(abs(c0 - u / v * EX) <= 4 * u / v * v, "cells: covariant value in the limit")

# ---------------------------------------------------------------- 7. the continued rotation
CHB, SHB = Q(5, 4), Q(3, 4)                                  # cosh, sinh; t = - i beta
COS, SIN = Z(CHB), Z(0, -SHB)
for _ in range(20):
    s, y, h, p = (Z(rq()) for _ in range(4))
    # exponent of S(s cos t + y sin t, y cos t - s sin t) on the point (h, p) of the spectrum
    left = M1 * (s * COS + y * SIN) * h - IM * (y * COS - s * SIN) * p
    ch, sh = Z(CHB), Z(SHB)
    right = M1 * s * (ch * h - sh * p) - IM * y * (ch * p - sh * h)
    ok(left == right, "continued rotation of a translation")
    m = random.randint(0, 9)
    q = rq()
    e = abs(q) + m
    e2, q2 = CHB * e - SHB * q, CHB * q - SHB * e
    ok(e2 >= abs(q2) and e2 * e2 - q2 * q2 == e * e - q * q, "the forward cone is invariant")

for k, n in COUNT.items():
    print(f"{n:6d}  {k}")
print("PASS", sum(COUNT.values()))
