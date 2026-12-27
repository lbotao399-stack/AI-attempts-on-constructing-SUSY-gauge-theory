#!/usr/bin/env python3
"""Finite checks for overlap_schedule_regulator_parts_dec27.md.

Exact numbers only: Gaussian rationals for the spin algebra, integers for the characters,
fractions for the linear algebra of (2), (3), (7), (8) and for the exponents.
No estimate of the packets, no limit and no interacting integral is tested.
"""
import itertools
import random
from fractions import Fraction as Q

random.seed(27122026)
COUNT = {}


def ok(cond, name):
    if not cond:
        raise SystemExit("FAIL " + name)
    COUNT[name] = COUNT.get(name, 0) + 1


class G:                                          # Gaussian rational
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(s, o):
        return G(s.a + o.a, s.b + o.b)

    def __mul__(s, o):
        return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)

    def __eq__(s, o):
        return s.a == o.a and s.b == o.b


O, I, J = G(0), G(1), G(0, 1)


def mm(A, B):
    out = []
    for r in A:
        row = []
        for c in zip(*B):
            t = O
            for x, y in zip(r, c):
                t = t + x * y
            row.append(t)
        out.append(row)
    return out


def lin(*terms):
    n = len(terms[0][1])
    out = [[O] * n for _ in range(n)]
    for c, M in terms:
        c = c if isinstance(c, G) else G(c)
        out = [[out[i][j] + c * M[i][j] for j in range(n)] for i in range(n)]
    return out


ONE = [[I if i == j else O for j in range(4)] for i in range(4)]
ZERO = [[O] * 4 for _ in range(4)]
SIG = [[[O, I], [I, O]], [[O, G(0, -1)], [J, O]], [[I, O], [O, G(-1)]]]
GAM = []
for s in SIG:
    M = [[O] * 4 for _ in range(4)]
    for i in range(2):
        for j in range(2):
            M[i][2 + j] = G(0, -1) * s[i][j]
            M[2 + i][j] = J * s[i][j]
    GAM.append(M)
GAM.append([[O, O, I, O], [O, O, O, I], [I, O, O, O], [O, I, O, O]])
for m in range(4):
    for n in range(4):
        ok(lin((1, mm(GAM[m], GAM[n])), (1, mm(GAM[n], GAM[m]))) == lin((2 * (m == n), ONE)), "Clifford relations")
G5 = mm(mm(GAM[0], GAM[1]), mm(GAM[2], GAM[3]))
PROJ = {s: lin((Q(1, 2), ONE), (Q(s, 2), G5)) for s in (1, -1)}
PLANES = list(itertools.combinations(range(4), 2))


def gam_f(F):
    return lin(*[(F[p], mm(GAM[p[0]], GAM[p[1]])) for p in PLANES])


def comp(F, m, n):
    return 0 if m == n else (F[(m, n)] if m < n else -F[(n, m)])


def sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] == p[j]:
                return 0
            if p[i] > p[j]:
                s = -s
    return s


def dual(F):
    return {p: sum(Q(1, 2) * sign(p + (r, s)) * comp(F, r, s) for r in range(4) for s in range(4)) for p in PLANES}


# ---------------------------------------------------------------- (9)
TCOEF = None
ACTS = {}                                         # geometric half (1 + s *)/2 -> chirality of the spinors on which it acts
for _ in range(20):
    F = {p: random.randint(-9, 9) for p in PLANES}
    gF = gam_f(F)
    tot = ZERO
    for m in range(4):
        S = mm(gF, GAM[m])
        T = lin(*[(comp(F, m, n), GAM[n]) for n in range(4)])
        ok(S == lin((1, mm(GAM[m], gF)), (-2, T)), "commutator of gamma(F)")
        ok(T == lin((Q(-1, 2), S), (Q(1, 2), mm(GAM[m], gF))), "(9) T = -S/2 + T'")
        ok(T != lin((Q(1, 2), S), (Q(1, 2), mm(GAM[m], gF))) or not any(F.values()), "control: other sign in (9)")
        tot = lin((1, tot), (1, mm(GAM[m], S)))
    ok(tot == ZERO, "gamma-trace of S is zero")
    # the coefficient t of T = t S + (part gamma_mu(...)), from the projection P#: T#_mu = T_mu - gamma_mu gamma_n T_n/4
    TT = [lin(*[(comp(F, m, n), GAM[n]) for n in range(4)]) for m in range(4)]
    trT = lin(*[(1, mm(GAM[n], TT[n])) for n in range(4)])
    for m in range(4):
        sharpT = lin((1, TT[m]), (Q(-1, 4), mm(GAM[m], trT)))
        S = mm(gF, GAM[m])
        for i in range(4):
            for j in range(4):
                x, y = sharpT[i][j], S[i][j]
                if y == O:
                    ok(x == O, "spin 3/2 part of T is a multiple of S")
                else:
                    n2 = y.a * y.a + y.b * y.b
                    c = G((x.a * y.a + x.b * y.b) / n2, (x.b * y.a - x.a * y.b) / n2)
                    ok(c.b == 0 and (TCOEF is None or c.a == TCOEF), "one coefficient")
                    TCOEF = c.a
    # each dual half of F acts on one chirality only
    D = dual(F)
    for s in (1, -1):
        half = {p: Q(1, 2) * (F[p] + s * D[p]) for p in PLANES}
        acts = [c for c in (1, -1) if mm(gam_f(half), PROJ[c]) != ZERO]
        ok(len(acts) <= 1, "a dual half acts on one chirality")
        # S_mu on minus letters contains the half that acts on plus spinors only
        if acts:
            ok(ACTS.setdefault(s, acts[0]) == acts[0] == -s, "the selfdual half acts on minus spinors")
            hit = any(mm(mm(gam_f(half), GAM[m]), PROJ[-1]) != ZERO for m in range(4))
            ok(hit == (acts[0] == 1), "S contains the half that acts on plus spinors")
            ok((mm(gam_f(half), PROJ[-1]) != ZERO) == (acts[0] == -1), "gamma(F)X contains the other half")

# ---------------------------------------------------------------- (10): characters of the 192 rotations
GROUP = [(p, s) for p in itertools.permutations(range(4)) for s in itertools.product((1, -1), repeat=4)
         if sign(p) * s[0] * s[1] * s[2] * s[3] == 1]
ok(len(GROUP) == 192, "192 proper signed permutations")


def chi2(g, h):
    """Trace of the rotation on the half (1 + h *)/2 of the two-forms."""
    p, s = g
    t = Q(0)
    for pl in PLANES:
        a, b = pl
        x, y = p[a], p[b]
        sg = s[a] * s[b]
        img = {q: 0 for q in PLANES}
        img[(min(x, y), max(x, y))] = sg if x < y else -sg
        d = dual(img)
        t += Q(1, 2) * (img[pl] + h * d[pl])
    return t


CH = {h: [chi2(g, h) for g in GROUP] for h in (1, -1)}


def ip(u, v):
    return sum(a * b for a, b in zip(u, v)) / len(GROUP)


ok(ip(CH[1], CH[1]) == 1 and ip(CH[-1], CH[-1]) == 1, "dual halves irreducible")
ok(ip(CH[1], CH[-1]) == 0, "dual halves inequivalent")
ok(ip(CH[1], [1] * 192) == 0 and ip(CH[-1], [1] * 192) == 0, "no invariant two-form")
# End S_- = 1 + (the half that acts on S_-): multiplicity of S_- in (half) x S_-
minus = next(s for s in ACTS if ACTS[s] == -1)
for h in (1, -1):
    end = [1 + c for c in CH[minus]]
    ok(ip(CH[h], end) == (1 if ACTS[h] == -1 else 0), "(10) multiplicity of S_- in the two halves")
tr = set()
for sg in itertools.product((1, -1), repeat=4):
    g = ((1, 0, 3, 2), sg)
    if sg[0] * sg[1] == -1 and sg[2] * sg[3] == -1:
        tr.add((chi2(g, 1), chi2(g, -1)))
ok(tr == {(-1, 3), (3, -1)}, "quarter turns in 12 and 34")


# ---------------------------------------------------------------- (2), (3): the vectors
def rnd(k=6):
    return Q(random.randint(-50, 50), random.randint(1, 50)) / 10 ** (k // 3)


for _ in range(60):
    small = lambda: rnd()                          # noqa: E731
    wE2 = [small(), small(), small(), small(), 1 + small()]
    parts = [[small() for _ in range(5)] for _ in range(6)]
    # the sum of the six vectors is w(E1) - w(E2) - (0;1,0,0)
    wE1 = [sum(p[j] for p in parts) + wE2[j] + (1 if j == 2 else 0) for j in range(5)]
    if wE2[4] == 0 or wE1[4] == 0:
        continue
    q = wE1[4] / wE2[4]
    k1 = Q(random.randint(1, 9), 10)
    k2 = -q * k1
    w = [k1 * a + k2 * b for a, b in zip(wE1, wE2)]
    hat = (w[2] - w[0], w[3] - w[1])
    e = [p[4] / wE2[4] for p in parts]
    kap = []
    for p, ei in zip(parts, e):
        r = [a - ei * b for a, b in zip(p, wE2)]
        kap.append((r[2] - r[0], r[3] - r[1]))
    ok(sum(e) == q - 1, "(3) sum of e")
    ok(sum(k[0] for k in kap) == hat[0] / k1 - 1 and sum(k[1] for k in kap) == hat[1] / k1, "(3) sum of kappa")
    # third equation of (3), as rows: lattice currents S, T on the sites -3..3 of a line, spacing a, profile a polynomial
    a = Q(1, random.randint(2, 5))
    cur = [{x: random.randint(-5, 5) for x in range(-3, 4)} for _ in range(2)]
    e2 = {x: random.randint(-5, 5) for x in range(-3, 4)}         # a third row O_3 on f, the raw row x_3
    for deg in (2, 3):
        cf = [random.randint(1, 5) for _ in range(deg + 1)]
        f = lambda y: sum(c * y ** n for n, c in enumerate(cf))                              # noqa: E731
        df = lambda y: sum(n * c * y ** (n - 1) for n, c in enumerate(cf) if n)              # noqa: E731
        dc = lambda y: (f(y + a) - f(y - a)) / (2 * a)                                       # noqa: E731
        ops = [sum(f(a * x) * (cur[i].get(x + 1, 0) - cur[i].get(x - 1, 0)) / 2 for x in range(-4, 5)) for i in (0, 1)]
        ops.append(sum(f(a * x) * e2[x] for x in e2))
        raw = [sum(a * df(a * x) * c for x, c in cur[i].items()) for i in (0, 1)]

        def dd(vec):                               # D_N[(v; x)] of the supercurrent note
            return sum(vec[i] * raw[i] for i in (0, 1)) + sum(vec[2 + i] * ops[i] for i in range(3))

        def dv(kappa):                             # (1)
            return -sum(kappa[i] * sum(a * dc(a * x) * c for x, c in cur[i].items()) for i in (0, 1))
        ok(dv((1, 0)) == ops[0], "O_1 is div_N((1,0))")
        dsum = sum(dd(p) - ei * dd(wE2) - dv(k) for p, ei, k in zip(parts, e, kap))
        bren = (k1 * dd(wE1) + k2 * dd(wE2) - dd(w)) / k1              # zero for rows without remainder
        ok(dsum == bren + (dd(w) - dv(hat)) / k1, "(3) sum of Delta")
        if deg == 2:
            ok(dd(w) == dv(hat), "D_N[w] is the divergence for quadratic profiles")
            wrong = (w[2] + w[0], w[3] + w[1])
            ok(dv(wrong) != dd(w) or w[0] * raw[0] + w[1] * raw[1] == 0, "control: sign of v in u")
        else:
            err = sum(w[i] * sum(a * (df(a * x) - dc(a * x)) * c for x, c in cur[i].items()) for i in (0, 1))
            ok(dd(w) - dv(hat) == err, "cubic profiles: v on a(d - d^c)f")
            ok(all(df(a * x) - dc(a * x) == -a * a * cf[3] for x in range(-3, 4)), "profile error of second order")
    # (7), (8): values beside one word. sharp and flat are J#(df) and Jb(df), with sum zero
    if hat[1] == 0 or hat[0] + TCOEF * hat[1] == 0:
        continue
    flat = Q(random.randint(1, 20), 7)
    sharp = -flat
    lam = Q(random.randint(1, 20), 11)             # a_N Lambda_N
    pS = lam * sharp / (hat[0] + TCOEF * hat[1])    # value of S(df), from (9): u1 S + u2 T = (u1 + t u2) S + u2 T'
    pT = lam * flat / hat[1]                        # value of T'(df)

    def div(kappa):
        return -(kappa[0] * pS + kappa[1] * (TCOEF * pS + pT))
    Z = k1 / lam
    bad = lambda k: -((k[0] - TCOEF * k[1]) * pS + k[1] * pT)                                # noqa: E731
    ok(bad(hat) != 0, "control: other coefficient in (9) destroys the conservation")
    ell = [k1 * k[1] / hat[1] for k in kap]
    ok(sum(ell) == 1, "(8) weights add up to one")
    total = 0
    for k, l in zip(kap, ell):
        val = Z * div(k)
        ok(val == -l * flat - (k[0] - k[1] / 2) * k1 / (hat[0] - hat[1] / 2) * sharp, "(8) one part")
        total += val
    # b = E1 - E2 - O1 with null rows: Z b = - Z O1 = - Z div((1,0)) = Z S(df)
    ok(total == -Z * div((1, 0)) == Z * pS, "(8) the sum is the naive current")
    corr = k1 / (hat[0] - hat[1] / 2)               # here the coefficient -1/2 of the text
    ok(Z * pS == -corr * flat, "(8) limit of the original breaking")

# ---------------------------------------------------------------- exponents of M_{s,N}
half = Q(1, 2) + Q(1, 1000)
ok(-3 + half < -Q(3, 2), "profile remainder below (10)")
eps = Q(1, 1000)
ok(half + eps - Q(3, 2) + eps <= -1 + 2 * Q(1, 100), "(16) for the remainders")
ok(-1 + 2 * Q(1, 100) < -Q(1, 20), "rate a_N^{1/20}")
ok(not (-1 + half < -Q(3, 2)), "control: a profile of the first order is not enough")

print("PASS", sum(COUNT.values()))
for k in COUNT:
    print("  ", k, COUNT[k])
