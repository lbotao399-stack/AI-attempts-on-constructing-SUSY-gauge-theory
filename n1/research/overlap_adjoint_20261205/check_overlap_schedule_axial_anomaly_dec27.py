#!/usr/bin/env python3
"""Finite checks for overlap_schedule_axial_anomaly_dec27.md.

Numbers a + ib with a, b modulo the prime p = 2^61 - 1. Since p = 3 modulo 4 this is a field, and
i -> -i is an automorphism, so every rational identity between the states, letters and links can be
tested without rounding. Positivity cannot be tested. Projections Pi that commute with the antiunitary
J stand for the links. The filled state, the centered letters X and the bra are those of Words section 1,
on twelve slots. No limit and no interacting integral is tested.
"""
import itertools
import random
from fractions import Fraction as Q

random.seed(271226)
COUNT = {}
P = 2 ** 61 - 1


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


class G:                                          # a + ib modulo p
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = a % P, b % P

    def __add__(s, o):
        return G(s.a + o.a, s.b + o.b)

    def __sub__(s, o):
        return G(s.a - o.a, s.b - o.b)

    def __mul__(s, o):
        return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)

    def __eq__(s, o):
        return s.a == o.a and s.b == o.b

    def bar(s):
        return G(s.a, -s.b)

    def inv(s):
        n = pow(s.a * s.a + s.b * s.b, P - 2, P)
        return G(s.a * n, -s.b * n)


O, I, HALF = G(0), G(1), G((P + 1) // 2)
PLUS = 6                                          # slots 0..5 plus, 6..11 minus, pairs (0,1),(2,3),...
N = 12
CH = [1] * PLUS + [-1] * PLUS


def sgn(k):
    return G(-1) if k % 2 else I


def total(xs):
    out = O
    for x in xs:
        out = out + x
    return out


def mm(A, B):
    cols = list(zip(*B))
    return [[total(x * y for x, y in zip(r, c)) for c in cols] for r in A]


def add(A, B, s=1):
    return [[x + G(s) * y for x, y in zip(r, t)] for r, t in zip(A, B)]


def conj(A):
    return [[x.bar() for x in r] for r in A]


def dag(A):
    return [list(c) for c in zip(*conj(A))]


def inverse(A):
    n = len(A)
    M = [list(r) + [I if i == j else O for j in range(n)] for i, r in enumerate(A)]
    for c in range(n):
        p = next(i for i in range(c, n) if not M[i][c] == O)
        M[c], M[p] = M[p], M[c]
        f = M[c][c].inv()
        M[c] = [f * x for x in M[c]]
        for i in range(n):
            if i != c and not M[i][c] == O:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return [r[n:] for r in M]


ONE = [[I if i == j else O for j in range(N)] for i in range(N)]
JS = [[O] * N for _ in range(N)]
for k in range(0, N, 2):
    JS[k][k + 1], JS[k + 1][k] = I, G(-1)
GAMMA = [[G(CH[i]) if i == j else O for j in range(N)] for i in range(N)]
PP = [[I if i == j and CH[i] == 1 else O for j in range(N)] for i in range(N)]
PM = add(ONE, PP, -1)
CC = [[G(-1) * x for x in r] for r in mm(JS, GAMMA)]
CINV = inverse(CC)


def num():
    return G(random.randrange(P), random.randrange(P))


def generator():
    """Random antihermitian matrix that commutes with u -> J conj(u)."""
    B = [[num() for _ in range(N)] for _ in range(N)]
    B = add(B, dag(B), -1)
    return add(B, mm(mm(JS, conj(B)), JS), -1)


# ---- exterior algebra: dict {bit mask: coefficient}
def below(i, m):
    return bin(m & ((1 << i) - 1)).count("1")


def create(i, v):
    return {m | 1 << i: sgn(below(i, m)) * c for m, c in v.items() if not m >> i & 1}


def remove(i, v):
    return {m & ~(1 << i): sgn(below(i, m)) * c for m, c in v.items() if m >> i & 1}


def acc(out, v, f=I):
    for m, c in v.items():
        t = out.get(m, O) + f * c
        if t == O:
            out.pop(m, None)
        else:
            out[m] = t
    return out


def letter(i, v):                                 # X = P_+ J a^dagger + P_- a
    if CH[i] == -1:
        return remove(i, v)
    out = {}
    for j in range(N):
        if not JS[i][j] == O:
            acc(out, create(j, v), JS[i][j])
    return out


def raw(i, v):                                    # uncentered a + J a^dagger
    out = dict(remove(i, v))
    for j in range(N):
        if not JS[i][j] == O:
            acc(out, create(j, v), JS[i][j])
    return out


FULL = (1 << PLUS) - 1                            # the bra: plus slots filled


def charge(word):
    return sum(CH[i] for i in word)


class Links:
    def __init__(self, pairs, weight):
        A = generator()
        g = mm(add(ONE, A, -1), inverse(add(ONE, A)))                    # unitary, commutes with J
        cols = [2 * p + e for p in range(pairs) for e in (0, 1)]
        half = [[g[i][c] for c in cols] for i in range(N)]
        self.Pi = mm(half, dag(half))
        psi = {0: I}
        for c in reversed(cols):
            new = {}
            for i in range(N):
                acc(new, create(i, psi), g[i][c])
            psi = new
        self.psi, self.w, self.nu = psi, Q(weight), PLUS - len(cols)
        self.D = add(mm(PP, self.Pi), mm(PM, add(ONE, self.Pi, -1)))
        ok(mm(g, dag(g)) == ONE and mm(mm(JS, conj(self.Pi)), JS) == [[O - x for x in r] for r in self.Pi],
           "unitary, and Pi commutes with J")

    def value(self, word, psi=None):              # <Omega, X_word Psi>: the bra on the letters is one basis vector
        m, s = FULL, I
        for i in word:
            if CH[i] == -1:                       # <m| a_i
                if m >> i & 1:
                    return O
                s, m = s * sgn(below(i, m)), m | 1 << i
            else:                                 # <m| a_j^dagger, j the partner of i
                j = i ^ 1
                if not m >> j & 1:
                    return O
                m &= ~(1 << j)
                s = s * sgn(below(j, m)) * JS[i][j]
        return s * (self.psi if psi is None else psi).get(m, O)


CLASS = [Links(PLUS // 2 - nu // 2, random.randint(1, 9)) for nu in (0, 0, 4, 4, -4, -4)]
MIX = CLASS + [Links(PLUS // 2 - nu // 2, 1) for nu in (2, -2)]          # +-2 for the fixed links identities only
ok(sorted({U.nu for U in MIX}) == [-4, -2, 0, 2, 4], "indices")
for U in MIX:
    ok(all((U.Pi[i][j] == O) == (j == i ^ 1) for i in range(N) for j in range(N)), "nontrivial links in each class")

# ---------------------------------------------------------------- Theorem 1
WORD = [tuple(i for i in range(N) if m >> i & 1) for m in range(1 << N)]
for U in MIX:
    for _ in range(20):                           # the short cut in value() against the operators
        w = tuple(random.choice(range(N)) for _ in range(random.randint(0, 5)))
        v = U.psi
        for i in reversed(w):
            v = letter(i, v)
        ok(v.get(FULL, O) == U.value(w), "matrix elements")
    seen = 0
    for w in WORD:
        a = U.value(w)
        if charge(w) != U.nu:
            ok(a == O, "a word has the charge of the index")
        else:
            seen += not a == O
    ok(seen > 40, "words of this charge have values")
    ok((U.value(()) == O) == (U.nu != 0), "vacuum of the classes")
    ok(total(a * a.bar() for a in (U.value(w) for w in WORD if charge(w) == U.nu)) == I,
       "polynomial of Theorem 1 (c): value one")
bad = 0                                           # control: uncentered letters do not obey the selection
for U in MIX:
    for i, j in itertools.combinations(range(N), 2):
        a = raw(i, raw(j, U.psi)).get(FULL, O)
        bad += not a == O and CH[i] + CH[j] != U.nu
ok(bad > 0, "control: uncentered letters")

# ---------------------------------------------------------------- Theorem 2, equation of the gluino
for U in MIX:
    K = mm(add(ONE, U.D, -1), CINV)
    for _ in range(60):
        w = tuple(random.sample(range(N), random.choice((1, 3, 5))))
        i = random.randrange(N)
        left, right = {1: O, -1: O}, {1: O, -1: O}
        for j in range(N):
            left[CH[j]] = left[CH[j]] + U.D[i][j] * U.value((j,) + w)
        for r, j in enumerate(w):
            right[-CH[j]] = right[-CH[j]] + sgn(r) * K[i][j] * U.value(w[:r] + w[r + 1:])
        ok(left == right, "(4) equation of the gluino, each charge at fixed links")
hit = 0
for U in MIX:                                     # control: the letters without D obey no such equation
    K = mm(add(ONE, U.D, -1), CINV)
    hit += sum(not U.value((i, j)) == K[i][j] for i in range(N) for j in range(N))
ok(hit > 0, "control: X alone does not obey the equation")


# ---------------------------------------------------------------- Theorem 2, equation of a link: (3) of Both deletions
def link_parts(U, dD, i, w):
    """The right side of (3), split by the change of the charge, and its cubic terms alone."""
    A, B, out, cubic = mm(CC, dD), mm(dD, CINV), {-2: O, 0: O, 2: O}, {-2: O, 0: O, 2: O}

    def put(c, x):
        out[c] = out[c] + x
    for a in range(N):
        for b in range(N):
            x = O - HALF * A[a][b] * U.value((i, a, b) + w)
            put(CH[a] + CH[b], x)
            cubic[CH[a] + CH[b]] = cubic[CH[a] + CH[b]] + x
        put(CH[a] - CH[i], O - dD[i][a] * U.value((a,) + w))
    put(0, HALF * total(dD[a][a] for a in range(N)) * U.value((i,) + w))
    for r, l in enumerate(w):
        u = w[:r] + w[r + 1:]
        for b in range(N):
            put(CH[b] - CH[l], O - dD[l][b] * sgn(r) * U.value((i, b) + u))
        put(-CH[i] - CH[l], O - B[i][l] * sgn(r) * U.value(u))
        for t in range(r + 1, len(w)):
            put(-CH[l] - CH[w[t]], sgn(r + t) * B[l][w[t]] * U.value((i,) + u[:t - 1] + u[t:]))
    return out, cubic


used = {-2: 0, 0: 0, 2: 0}
for U in MIX:
    A = generator()                               # derivative along links -> (1 + eps A) links
    dPi = add(mm(A, U.Pi), mm(U.Pi, A), -1)
    dD = add(mm(PP, dPi), mm(PM, dPi), -1)
    dpsi = {}
    for i in range(N):
        for j in range(N):
            acc(dpsi, create(i, remove(j, U.psi)), A[i][j])
    for shift in (-2, 0, 2):
        done = 0
        while done < 12:
            w = tuple(random.sample(range(N), random.randint(0, 7)))
            i = random.randrange(N)
            q = CH[i] + charge(w)
            if q + shift != U.nu:
                continue
            (part, cubic), left = link_parts(U, dD, i, w), U.value((i,) + w, dpsi)
            ok(all(part[c] == O for c in part if c != shift), "(4) link: a part lives in its own class")
            ok(left == part[shift], "(4) equation of a link, each charge at fixed links")
            ok(shift == 0 or left == O, "the derivative of the state stays in its class")
            used[shift] += not cubic[shift] == O
            done += 1
ok(min(used.values()) > 20, "the cubic terms of the three charges occur")

# ---------------------------------------------------------------- (2), (3), (7), (8) at the cutoff
ZS = [G(3, 4) * G(5).inv(), G(5, -12) * G(13).inv(), G(0, 1)]            # z = e^{i vartheta/4}
WORDS = {c: [w for w in WORD if charge(w) == c and any(not U.value(w) == O for U in CLASS)] for c in (-4, 0, 4)}


def power(z, k):
    out = I
    for _ in range(abs(k)):
        out = out * z
    return out if k >= 0 else out.bar()


def frac(x):
    return G(x.numerator) * G(x.denominator).inv()


VAC = total(frac(U.w) * U.value(()) for U in CLASS)                      # the one vacuum integral


def omega(E, weight=lambda U: I):
    return total(frac(U.w) * weight(U) * c * U.value(w) for w, c in E.items() for U in CLASS) * VAC.inv()


for z in ZS:
    wt = lambda U, z=z: power(z, U.nu)                                   # noqa: E731
    ok(omega({(): I}, wt) == I, "the vacuum integral does not depend on the angle")
    for q in (-4, 0, 4):                          # q: sum of the integer charges of the labels
        T = {w: num() for c in WORDS for w in random.sample(WORDS[c], 4)}
        for k in (-4, 0, 4):
            ok(omega(T, lambda U, k=k: I if U.nu == k else O) ==
               omega({w: c for w, c in T.items() if charge(w) == k}), "(2)")
        ok(omega(T, wt) == omega({w: power(z, charge(w)) * c for w, c in T.items()}), "(3)")
        Tz = {w: power(z, -charge(w)) * power(z, q) * c for w, c in T.items()}
        ok(omega(Tz, wt) == power(z, q) * omega(T), "(8) at the cutoff")
        for w in T:
            ok(Tz[w] == power(z, -4 * ((charge(w) - q) // 4)) * T[w], "phase of a counterterm")
        if z == G(0, 1):
            ok(Tz == T, "(5) and (7): period of the products")
        else:
            ok(not omega(T) == O and not omega(T, wt) == power(z, q) * omega(T), "control: unrotated counterterms")

# ---------------------------------------------------------------- (6): the grading of the multiplet
NAMES = ["ph", "phb", "La", "Lab", "J", "Jb", "R", "F", "Fb", "Th", "q", "qb"]
REL = [  # sums that have to vanish: definitions and (14), (17), (18), (22), (33) of Algebra
    ("La", "-q", "-ph"), ("Lab", "-qb", "-phb"), ("F", "-q", "-La"), ("Fb", "-qb", "-Lab"),
    ("ph", "-qb", "-La"), ("phb", "-q", "-Lab"), ("J", "-q", "-R"), ("Lab", "-q", "-R"), ("Jb", "-qb", "-R"),
    ("La", "-qb", "-R"), ("Th", "-qb", "-J"), ("R", "-qb", "-J"), ("Th", "-q", "-Jb"), ("Th", "-F"), ("Th", "-Fb"),
    ("R", "-F"), ("R", "-Fb"), ("phb", "-q", "-J"), ("ph", "-qb", "-Jb"), ("J", "-q", "-Th"), ("Jb", "-qb", "-Th"),
    ("Lab", "-q", "-Fb"), ("La", "-qb", "-F"), ("Th",)]                  # the contacts of Theta are derivatives
ROWS = [[Q(sum((1 if t == n else -1 if t == "-" + n else 0) for t in rel)) for n in NAMES] for rel in REL]
TABLE = dict(ph=2, phb=-2, La=1, Lab=-1, J=-1, Jb=1, R=0, F=0, Fb=0, Th=0, q=-1, qb=1)
for row in ROWS:
    ok(sum(a * TABLE[n] for a, n in zip(row, NAMES)) == 0, "(6) is a grading")
CONTACTS = [  # labels at one point -> the fields in the contact: (3), (12), (13) and Theorem 1 (c) of Current contacts
    (("J", "Jb"), ("Th", "R")), (("J", "Th"), ("J",)), (("Jb", "Th"), ("Jb",)), (("J", "ph"), ("La",)),
    (("Jb", "phb"), ("Lab",)), (("J", "R"), ("J",)), (("Jb", "R"), ("Jb",)), (("J", "J"), ("phb",)),
    (("Jb", "Jb"), ("ph",)), (("Jb", "J", "J"), ("J",)), (("J", "Jb", "Jb"), ("Jb",)), (("J", "J", "ph"), ("R",)),
    (("Jb", "Jb", "phb"), ("R",)), (("J", "Jb", "R"), ("R",)), (("J", "J", "Jb", "Jb"), ("R",))]
for labels, out in CONTACTS:
    ok(all(sum(TABLE[x] for x in labels) == TABLE[y] for y in out), "contacts keep the integer charge")
for labels, y in ((("J", "J", "phb"), "R"), (("J", "J"), "ph"), (("Jb", "Jb"), "phb")):
    change = TABLE[y] - sum(TABLE[x] for x in labels)
    ok(abs(change) == 4, "control: allowed modulo four, with the phase of one instanton")
rank, M = 0, [r[:] for r in ROWS]
for c in range(len(NAMES)):
    p = next((i for i in range(rank, len(M)) if M[i][c]), None)
    if p is None:
        continue
    M[rank], M[p] = M[p], M[rank]
    M[rank] = [x / M[rank][c] for x in M[rank]]
    for i in range(len(M)):
        if i != rank and M[i][c]:
            M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[rank])]
    rank += 1
ok(rank == len(NAMES) - 1, "the grading is unique up to a factor")

# ---------------------------------------------------------------- the center class and the anomaly equations
for b in itertools.product((0, 1), repeat=6):
    b12, b13, b14, b23, b24, b34 = b
    m = 2 * (b12 * b34 - b13 * b24 + b14 * b23) % 4
    lifts = {2 * ((b12 + 2 * x) * (b34 + 2 * y) - (b13 + 2 * z) * b24 + b14 * b23) % 4
             for x in (0, 1) for y in (0, 1) for z in (0, 1)}
    ok(lifts == {m} and (m == 0 or power(G(0, 1), m) == G(-1)), "center class and the sign of the quarter turn")
for _ in range(20):
    a, r, rb, F, Fb = (Q(random.randint(1, 9), random.randint(1, 9)) for _ in range(5))
    X, Xb = -rb / a * F, -r / a * Fb              # (18) of Algebra: X, Xb = Theta +- (3/2) dR
    ok((X - Xb) / 3 == (r * Fb - rb * F) / (3 * a) and (X + Xb) / 2 == -(rb * F + r * Fb) / (2 * a), "(9)")

print("PASS", sum(COUNT.values()))
for k in COUNT:
    print("  ", k, COUNT[k])
