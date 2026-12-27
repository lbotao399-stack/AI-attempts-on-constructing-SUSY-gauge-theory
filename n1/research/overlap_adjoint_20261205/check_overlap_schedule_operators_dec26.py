"""Finite checks for overlap_schedule_operators_dec26.md. Exact arithmetic, except the model of the levels (float logs)."""
import itertools
import math
import random
import time
from fractions import Fraction as Fr

COUNT = 0


def ok(c, what):
    global COUNT
    COUNT += 1
    if not c:
        raise AssertionError(what)


# ---------------------------------------------------------------- Proposition 1
def test_exponents():
    d = Fr(1, 40)
    for tD in range(6, 61):
        D = Fr(tD, 2)
        ks = max(D - 4, 0) + 4 * d
        for tw in range(6, tD + 1):
            ok(Fr(tw, 2) - 4 + d <= ks - 2 * d, "one label")
        K = 3 * (max(D - 4, 0) + 11)
        ok(0 <= K - 3 * (ks + 10) <= 3, "the power K")
    # powers of M_{0,l} and M_{0,l0} in (16): V_l M_{l,l0}^2 lambda
    for a, b in itertools.product(range(6), repeat=2):      # M_{0,l} = 3^a, M_{l,l0} = 3^b
        ok(Fr(3) ** (4 * a) * Fr(3) ** (2 * b) * Fr(3) ** (-10 * (a + b)) == Fr(3) ** (2 * a - 8 * (a + b)), "(16)")
    # epsilon >= (C1/M)^(1/2), b <= M^(1/20): epsilon M / b >= M^(9/20)
    ok(1 - Fr(1, 2) - Fr(1, 20) == Fr(9, 20), "cover of several labels")


def levels(n, lengths, seed):
    """ratios 3^k with k growing slowly, and constants below the ratios"""
    rng = random.Random(seed)
    out, k = [], 3
    while len(out) < n:
        for _ in range(rng.choice(lengths)):
            out.append(k)
        k += rng.choice((1, 1, 2))
    return out[:n]


def test_levels():
    """(12)-(16) in a model: logs to the base 3, C_j L^(-17/20) = 1/4, and scale polynomials p_l."""
    lg = lambda x: math.log(x, 3)
    worst_sum, worst_w = -99.0, -99.0
    for seed in range(40):
        ks = levels(60, (1, 2, 5), seed)
        m = [0]
        for k in ks:
            m.append(m[-1] + k)                              # log M_{0,l}
        ks_star = 0.1 + seed % 7
        for e10 in range(1, 25):                             # epsilon = 3^(-e10)
            c1 = 8.0
            l0 = next(l for l in range(len(m)) if m[l] >= c1 + 2 * e10)
            # (12), and the cover: M^(19/20) eps >= 3^4 M^(9/20) at all levels from l0 on
            ok(m[l0] <= 3 * e10 + 14, "(12)")
            ok(all(Fr(19, 20) * x - e10 >= Fr(9, 20) * x + 4 for x in m[l0:]), "the cover of several labels")
            lam = -10 * m[l0]
            h = lam                                          # log h_{l0}, r_* = 1
            total = -99.0
            for l in range(l0 - 1, -1, -1):
                k = ks[l]
                p = 3 * lg(2 + m[l + 1])                     # a power of the logarithm of the length
                lin = 0.85 * k - lg(4) + k                   # C_j L
                ok(p + h <= lg(0.25), "smallness for the geometric sum")
                q = 3 ** (p + h)
                new = lg(3 ** (lin + h) + 3 ** h * q / (1 - q))
                ok(new <= 2 * k + h + 1e-9, "one level costs at most the square of the ratio")
                sc = 4 * m[l] + 2 * k + h                    # V_l times the scalar at one root
                total = lg(3 ** total + 3 ** sc)
                h = new
                ok(h <= lam + 2 * (m[l0] - m[l]) + 1e-9 and h <= -8 * m[l0] + 1e-9, "(15)")
            worst_sum = max(worst_sum, total)
            weight = (ks_star + 10) * m[l0]                  # log of 1/r
            worst_w = max(worst_w, weight - 3 * (ks_star + 10) * (e10 + 12))
    ok(worst_sum < 0, "the scalars below l0 cost a constant per volume")
    ok(worst_w < 0, "the weight of a label is a power of the distance")
    term = lambda u: math.exp(4 * u * math.log(3) - 0.5 * 3 ** (0.45 * u))
    head = sum(map(term, range(14)))                         # sum of M^4 exp(-c M^(9/20)), one term for each power of three
    for a, b in ((14, 20), (20, 60), (60, 300)):
        ok(sum(map(term, range(a, b))) < 1e-6 * head, "the scalars above l0 converge")


# ---------------------------------------------------------------- Lemma 1 and Proposition 2
def mm(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def tr(a):
    return [list(c) for c in zip(*a)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def test_chessboard():
    """|tr(B_1 ... B_M)|^M <= prod_c tr((B_c B_c^T)^(M/2)), B_c = S^T A_c S with a transfer matrix S S^T."""
    rng = random.Random(3)
    for M in (2, 4, 6):
        for _ in range(60):
            n = rng.choice((2, 3))
            S = [[rng.randint(-2, 2) for _ in range(n)] for _ in range(n)]
            idm = [[int(i == j) for j in range(n)] for i in range(n)]
            As = [idm if rng.random() < .4 else [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)] for _ in range(M)]
            Bs = [mm(mm(tr(S), A), S) for A in As]
            p = Bs[0]
            for B in Bs[1:]:
                p = mm(p, B)
            right = 1
            for B in Bs:
                q, w = mm(B, tr(B)), idm
                for _ in range(M // 2):
                    w = mm(w, q)
                right *= trace(w)
            ok(abs(trace(p)) ** M <= right, "chessboard inequality on a circle")


def test_iteration():
    rng = random.Random(4)
    for _ in range(200):
        n = rng.choice((2, 3, 4))
        A = [[rng.randint(-3, 3) for _ in range(n)] for _ in range(n)]
        B = mm(tr(A), A)
        psi = [[rng.randint(-3, 3)] for _ in range(n)]
        nrm = lambda v: sum(x[0] ** 2 for x in v)
        for i in range(1, 4):
            k, v = 2 ** i, psi
            for _ in range(k):
                v = mm(B, v)
            ok(nrm(mm(A, psi)) ** k <= nrm(psi) ** (k - 1) * sum(x[0] * y[0] for x, y in zip(psi, v)), "(19)")


def allowed(bad, period):
    """the complement in [0, period) of open intervals (a, b) taken modulo the period, exact"""
    iv = []
    for a, b in bad:
        s = a - (a // period) * period
        iv.append((s, s + b - a))
        iv.append((s - period, s + b - a - period))
    out, x = [], Fr(0)
    for a, b in sorted(iv):
        if a > x:
            out.append((x, min(a, period)))
        x = max(x, b)
        if x >= period:
            break
    if x < period:
        out.append((x, period))
    return [(a, b) for a, b in out if b > a]


def dist(x, y, period):
    """distance of the planes y + period Z from the point x"""
    r = (x - y) % period
    return min(r, period - r)


def test_planes():
    """the choice of the planes in the proof of Proposition 2"""
    rng = random.Random(5)
    half = Fr(1, 2)
    for m in (1, 2, 3, 7):
        eps = Fr(1, 2 * m)
        for k in (1, 2, 5):
            rho = min(eps / 17, Fr(1, 16 * 18 * k) * Fr(9, 10))
            ok(6 * k * rho < Fr(1, 8), "room in the direction 4")
            # y may have the distance eps/8 from eps Z at most
            good = allowed([(i * eps + eps / 8, (i + 1) * eps - eps / 8) for i in range(m)], half)
            ok(sum(b - a for a, b in good) == Fr(1, 8), "measure in the direction 4")
            c = Fr(rng.randint(0, 100), 100)
            g3 = allowed([(c - Fr(1, 16), c + Fr(1, 8) + Fr(1, 16))], half)
            ok(sum(b - a for a, b in g3) == Fr(1, 4), "measure in the other directions")
            for _ in range(20):
                cubes = [Fr(rng.randint(-4000, 4000), 997) for _ in range(2 * k)]
                bad = [(x - rho, x + 2 * rho) for x in cubes]
                time4 = allowed([(i * eps + eps / 8, (i + 1) * eps - eps / 8) for i in range(m)] + bad, half)
                ok(time4, "a position in the direction 4")
                y = (time4[0][0] + time4[0][1]) / 2
                for i in range(2 * m):                        # the slabs of the operators
                    for t in (Fr(1, 4), Fr(1, 2), Fr(3, 4)):
                        ok(dist((i + t) * eps, y, half) >= eps / 8, "distance from the slabs")
                ok(all(dist(x + s * rho, y, half) >= rho for x in cubes for s in (0, Fr(1, 2), 1)), "distance from the pieces")
                sp = allowed([(c - Fr(1, 16), c + Fr(3, 16))] + bad, half)
                ok(sp, "a position in the other directions")
            for n in (1, 2, 5, 40):                           # cells met by an interval of length 2 n eps, fields in a cell
                for y0 in (Fr(0), Fr(1, 7), Fr(3, 11)):
                    met = {(t * eps - y0) // half for t in [i + Fr(1, 4) for i in range(2 * n)] + [i + Fr(3, 4) for i in range(2 * n)]}
                    ok(len(met) <= 4 * n * eps + 2, "number of the cells")
                    per = max(sum(((i + half) * eps - y0) // half == q for i in range(2 * n)) for q in met)
                    ok(per <= 1 / (2 * eps) + 1, "fields in one cell")


# ---------------------------------------------------------------- sharp times
def pm(p, q):
    r = [Fr(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i + j] += x * y
    return r


def pd(p, n=1):
    for _ in range(n):
        p = [i * x for i, x in enumerate(p)][1:] or [Fr(0)]
    return p


def pint(p, a, b):
    return sum(x * (Fr(b) ** (i + 1) - Fr(a) ** (i + 1)) / (i + 1) for i, x in enumerate(p))


def step(J):
    """polynomial with 0 -> 1 on [0, 1] and J vanishing derivatives at both ends"""
    p = [Fr(1)]
    for _ in range(J):
        p = pm(p, [Fr(0), Fr(1), Fr(-1)])
    q = [Fr(0)] + [x / (i + 1) for i, x in enumerate(p)]
    n = sum(q)
    return [x / n for x in q]


def test_sharp():
    """(22): the integral of chi_1 (-d)^J p + chi_0 p is p(t_0), for eta equal to one near t_0 = 0"""
    rng = random.Random(6)
    for J in range(3, 9):
        # t >= 0 only: eta = 1 on [0, 1], and s(2 - t) on [1, 2]
        s, comp = step(J), [Fr(0)]
        for c in reversed(s):
            comp = pm(comp, [Fr(2), Fr(-1)])
            comp[0] += c
        mono = [Fr(0)] * (J - 1) + [Fr(1, math.factorial(J - 1))]
        ok(all(sum(pd(comp, i)) == (1 if i == 0 else 0) for i in range(J + 1)), "eta is smooth enough at 1")
        ok(all(sum(c * 2 ** n for n, c in enumerate(pd(comp, i))) == 0 for i in range(J + 1)), "eta is smooth enough at 2")
        chi0 = [Fr(0)]
        for i in range(1, J + 1):
            t = pm(pd(comp, i), pd(mono, J - i))
            chi0 = [(chi0[n] if n < len(chi0) else 0) - math.comb(J, i) * (t[n] if n < len(t) else 0) for n in range(max(len(chi0), len(t)))]
        for _ in range(6):
            p = [Fr(rng.randint(-5, 5)) for _ in range(rng.randint(1, J + 5))]
            dp = [(-1) ** J * x for x in pd(p, J)]
            left = pint(pm(mono, dp), 0, 1) + pint(pm(pm(mono, comp), dp), 1, 2) + pint(pm(chi0, p), 1, 2)
            ok(left == p[0], "(22)")
        # (22) at a center t in (0, 1): the density is p(t) for every t, so the integral against c(t) is the integral of c p
        for t in (Fr(1, 7), Fr(1, 2), Fr(5, 6)):
            sh = [Fr(1)]
            for _ in range(J - 1):
                sh = pm(sh, [-t, Fr(1)])
            sh = [x / math.factorial(J - 1) for x in sh]
            chi0 = [Fr(0)]
            for i in range(1, J + 1):
                z = pm(pd(comp, i), pd(sh, J - i))
                chi0 = [(chi0[n] if n < len(chi0) else 0) - math.comb(J, i) * (z[n] if n < len(z) else 0) for n in range(max(len(chi0), len(z)))]
            p = [Fr(rng.randint(-5, 5)) for _ in range(rng.randint(2, J + 5))]
            dp = [(-1) ** J * x for x in pd(p, J)]
            left = pint(pm(sh, dp), t, 1) + pint(pm(pm(sh, comp), dp), 1, 2) + pint(pm(chi0, p), 1, 2)
            ok(left == sum(c * t ** n for n, c in enumerate(p)), "(22) at a general center")
        # chi_1 is of class C^(J-2) = C^(j0+1) at t_0 and not more, for J = j0 + 3
        ok([pd(mono, i)[0] for i in range(J)] == [0] * (J - 1) + [1], "class of chi_1")
    for a, b, n in itertools.product((Fr(0), Fr(1, 2), Fr(3)), (Fr(1), Fr(5, 3)), range(7)):
        # matrix elements between energies a and b: i^i phi(d_t^i h) = (a - b)^i phi(h), since d_t is -i(a - b)
        im = lambda k: [(1, 0), (0, 1), (-1, 0), (0, -1)][k % 4]
        tot = [Fr(0), Fr(0)]
        for i in range(n + 1):
            x, y = im(i), im(-i)
            z = (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
            c = math.comb(n, i) * (a - b) ** i * (1 + b) ** (n - i)
            tot = [tot[0] + c * z[0], tot[1] + c * z[1]]
        ok(tot == [(1 + a) ** n, 0], "(23)")


# ---------------------------------------------------------------- covariance and locality, Gaussian rationals
class G:
    __slots__ = ("r", "i")

    def __init__(s, r, i=0):
        s.r, s.i = Fr(r), Fr(i)

    def __add__(s, o):
        return G(s.r + o.r, s.i + o.i)

    def __sub__(s, o):
        return G(s.r - o.r, s.i - o.i)

    def __mul__(s, o):
        return G(s.r * o.r - s.i * o.i, s.r * o.i + s.i * o.r)

    def __eq__(s, o):
        return s.r == o.r and s.i == o.i

    def conj(s):
        return G(s.r, -s.i)


Z, ONE, IM = G(0), G(1), G(0, 1)


def gm(a, b):
    out = []
    for r in a:
        row = []
        for c in range(len(b[0])):
            t = Z
            for k, x in enumerate(r):
                t = t + x * b[k][c]
            row.append(t)
        out.append(row)
    return out


def gl(x, a, y, b):
    return [[x * p + y * q for p, q in zip(r, s)] for r, s in zip(a, b)]


def com(a, b):
    return gl(ONE, gm(a, b), G(-1), gm(b, a))


def gammas():
    """Hermitian matrices, gamma_4 off-diagonal, gamma_k = (0, -i s_k; i s_k, 0)"""
    s = [[[Z, ONE], [ONE, Z]], [[Z, G(0, -1)], [IM, Z]], [[ONE, Z], [Z, G(-1)]]]
    out = []
    for k in range(3):
        out.append([[Z, Z] + [G(0, -1) * x for x in s[k][r]] for r in range(2)] + [[IM * x for x in s[k][r]] + [Z, Z] for r in range(2)])
    out.append([[Z, Z, ONE, Z], [Z, Z, Z, ONE], [ONE, Z, Z, Z], [Z, ONE, Z, Z]])
    return out


def test_lorentz():
    g = gammas()
    e = [[ONE if i == j else Z for j in range(4)] for i in range(4)]
    for a, b in itertools.product(range(4), repeat=2):
        ok(gl(ONE, gm(g[a], g[b]), ONE, gm(g[b], g[a])) == gl(G(2 if a == b else 0), e, Z, e), "Clifford relations")
    vec = {(a, b): [[G(int(i == a and j == b) - int(i == b and j == a)) for j in range(4)] for i in range(4)] for a in range(4) for b in range(4)}
    spi = {(a, b): gl(G(Fr(1, 4)), com(g[a], g[b]), Z, e) for a in range(4) for b in range(4)}
    dl = lambda a, b: int(a == b)
    for M in (vec, spi):
        for a, b, c, d in itertools.product(range(4), repeat=4):
            if a < b and c < d:
                right = gl(G(dl(b, c)), M[a, d], G(-dl(a, c)), M[b, d])
                right = gl(ONE, right, G(-dl(b, d)), M[a, c])
                right = gl(ONE, right, G(dl(a, d)), M[b, c])
                ok(com(M[a, b], M[c, d]) == right, "the relations of so(4)")
        K = [gl(G(0, -1), M[3, k], Z, M[3, k]) for k in range(3)]
        for a, b in itertools.product(range(3), repeat=2):
            ok(com(K[a], K[b]) == gl(ONE, M[a, b], Z, e), "two boosts give a rotation with the sign of the Lorentz group")
    # the real boost: x4 = -i t, rotation in the plane (4, k) by the angle -i beta
    for n in range(2, 12):
        ch, sh = Fr(n * n + 1, n * n - 1), Fr(2 * n, n * n - 1)
        c, s = G(ch), G(0, -sh)
        ok(c * c + s * s == ONE, "complex rotation")
        t, x = G(Fr(3, 7)), G(Fr(-5, 4))
        x4 = G(0, -1) * t
        ny, n4 = c * x - s * x4, s * x + c * x4
        ok(ny == G(ch * x.r + sh * t.r) and n4 == G(0, -1) * G(ch * t.r + sh * x.r), "real boost")
    # reflection: antilinear, X -> C g4 conj(X); it commutes with M_jk and with -i M_4k
    # charge matrix with g^T = -C g C^-1, found among products of the matrices
    prods = [e] + [g[a] for a in range(4)] + [gm(g[a], g[b]) for a in range(4) for b in range(a)]
    prods += [gm(gm(g[a], g[b]), g[c]) for a, b, c in itertools.combinations(range(4), 3)] + [gm(gm(g[0], g[1]), gm(g[2], g[3]))]
    T = lambda a: [list(r) for r in zip(*a)]
    cj = lambda a: [[x.conj() for x in r] for r in a]
    good = [C for C in prods if all(gm(T(g[m]), C) == gl(G(-1), gm(C, g[m]), Z, e) for m in range(4))]
    ok(len(good) == 1, "one charge matrix")
    # the map psi -> R conj(psi), with R intertwining the reflected representation
    # an antilinear map psi -> R conj(psi) that commutes with M_jk and with -i M_4k exists, and its square is a number
    gen = [spi[0, 1], spi[1, 2], spi[0, 2]] + [gl(G(0, -1), spi[3, k], Z, e) for k in range(3)]
    good = [R for R in prods if all(gm(R, cj(X)) == gm(X, R) for X in gen)]
    ok(len(good) >= 1, "the reflection on spinors")
    ok(all(gm(R, cj(R)) in (e, gl(G(-1), e, Z, e)) for R in good), "its square")
    ok(not any(all(gm(R, cj(X)) == gm(X, R) for X in gen[:3] + [spi[3, k] for k in range(3)]) for R in good), "without the factor i it does not commute")


def test_tube():
    """points of (27): the boosts with a small imaginary parameter bring them into the two tubes"""
    rng = random.Random(8)
    inV = lambda v: v[0] > 0 and v[0] ** 2 > v[1] ** 2 + v[2] ** 2 + v[3] ** 2

    def rv():
        s = [Fr(rng.randint(-9, 9), 7) for _ in range(3)]
        return [sum(abs(x) for x in s) + Fr(rng.randint(1, 9), 11)] + s

    def boost(z, c, s):
        """z = (re, im); (t, x) -> (t c + i x s, x c + i t s)"""
        re, im = z
        nr = [re[0] * c - im[1] * s, re[1] * c - im[0] * s, re[2] * 1, re[3] * 1]
        ni = [im[0] * c + re[1] * s, im[1] * c + re[0] * s, im[2] * 1, im[3] * 1]
        return nr, ni
    for _ in range(150):
        left = ([Fr(rng.randint(-9, 9), 5) for _ in range(4)], rv())
        right = ([Fr(rng.randint(-9, 9), 5) for _ in range(4)], rv())
        mid = ([Fr(0), Fr(rng.randint(1, 20), 9), Fr(0), Fr(0)], [Fr(0)] * 4)
        add = lambda a, b: ([x + y for x, y in zip(a[0], b[0])], [x + y for x, y in zip(a[1], b[1])])
        neg = lambda a: ([-x for x in a[0]], [-x for x in a[1]])
        n = 2
        while True:
            c, s = Fr(n * n - 1, n * n + 1), Fr(2 * n, n * n + 1)
            up = [boost(z, c, s)[1] for z in (left, mid, right)]
            dn = [boost(z, c, -s)[1] for z in (add(left, mid), neg(mid), add(mid, right))]
            if all(map(inV, up)) and all(map(inV, dn)):
                break
            n *= 2
            if n > 2 ** 40:
                break
        ok(n <= 2 ** 40, "both tubes are reached")
        q = lambda z: (z[0][0] ** 2 - z[1][0] ** 2 - sum(z[0][k] ** 2 - z[1][k] ** 2 for k in (1, 2, 3)),
                       z[0][0] * z[1][0] - sum(z[0][k] * z[1][k] for k in (1, 2, 3)))
        ok(all(q(boost(z, c, s)) == q(z) for z in (left, mid, right)), "the boost is a complex Lorentz transformation")
    for _ in range(150):                                       # Euclidean points with two equal times
        d = rng.randint(1, 9)
        t = sorted(rng.sample(range(-30, 30), 4))
        pts = [[Fr(rng.randint(-9, 9)), Fr(t[0])], [Fr(0), Fr(t[1])], [Fr(d), Fr(t[1])], [Fr(rng.randint(-9, 9)), Fr(t[2])]]
        for sg, order in ((1, (0, 1, 2, 3)), (-1, (0, 2, 1, 3))):
            n = 2 ** 12
            c, s = Fr(n * n - 1, n * n + 1), sg * Fr(2 * n, n * n + 1)
            tm = [s * p[0] + c * p[1] for p in pts]
            ok(all(tm[a] < tm[b] for a, b in zip(order, order[1:])), "rotation into the two orders")


def test_signs():
    """phases of (24) and (26): U = exp(iHs - i y P) shifts the test function by (s, y); one-dimensional momenta"""
    rng = random.Random(9)
    for _ in range(100):
        p, q, x, y = (Fr(rng.randint(-9, 9), 4) for _ in range(4))
        # <p| exp(-i x P) O exp(i x P) |q> has the phase -(p - q) x; the shift of g by y adds -(p - q) y
        ph = lambda a: -(p - q) * a
        ok(ph(x + y) == -p * y + ph(x) + q * y, "shift in space")
        k = Fr(rng.randint(-9, 9), 4)                           # intermediate momentum in phi(x) phi(y)
        ok(-(p - k) * x - (k - q) * y == -p * x - k * (y - x) + q * y, "the factor between two fields")
        a, b, s, t = (Fr(rng.randint(0, 9), 4) for _ in range(4))
        ok((a - b) * (t + s) == a * s + (a - b) * t - b * s, "shift in time")


if __name__ == "__main__":
    for t in (test_exponents, test_levels, test_chessboard, test_iteration, test_planes, test_sharp, test_lorentz, test_tube, test_signs):
        n0, t0 = COUNT, time.time()
        t()
        print(f"{t.__name__[5:]:<12} {COUNT - n0:>7} comparisons {time.time() - t0:6.1f} s")
    print("PASS", COUNT)
