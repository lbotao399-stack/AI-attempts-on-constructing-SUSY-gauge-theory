#!/usr/bin/env python3
"""Finite checks for overlap_schedule_field_equations_dec26.md.

Exact algebra in small models and in the free theory, and the bookkeeping of exponents.
No estimate of the packets and no interacting limit is tested.
"""
import itertools
import math
import random
from collections import defaultdict
from fractions import Fraction as Q
from math import comb

random.seed(26122026)
COUNT = 0


def need(ok, text):
    global COUNT
    COUNT += 1
    if not ok:
        raise SystemExit("FAIL " + text)


# ------------------------------------------------------------------ exterior algebra on bit masks
def sign(a, b):
    n = 0
    a >>= 1
    while a:
        n += bin(a & b).count("1")
        a >>= 1
    return -1 if n & 1 else 1


def mul(x, y):
    out = defaultdict(Q)
    for a, c in x.items():
        for b, d in y.items():
            if not a & b:
                out[a | b] += sign(a, b) * c * d
    return {k: v for k, v in out.items() if v}


def add(*terms):
    out = defaultdict(Q)
    for c, x in terms:
        for k, v in x.items():
            out[k] += c * v
    return {k: v for k, v in out.items() if v}


def left(i, x):
    """left derivative with respect to generator i"""
    out = {}
    for k, v in x.items():
        if k >> i & 1:
            out[k & ~(1 << i)] = v * (-1) ** bin(k & ((1 << i) - 1)).count("1")
    return out


def expo(x):
    out, term, n = {0: Q(1)}, {0: Q(1)}, 0
    while term:
        n += 1
        term = {k: v / n for k, v in mul(term, x).items()}
        out = add((1, out), (1, term))
    return out


def skew(n, k=3):
    m = [[Q(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i):
            m[i][j] = Q(random.randint(-k, k), random.choice((1, 2)))
            m[j][i] = -m[i][j]
    return m


def matmul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def inverse(m):
    n = len(m)
    a = [list(r) + [Q(int(i == j)) for j in range(n)] for i, r in enumerate(m)]
    for c in range(n):
        p = next((i for i in range(c, n) if a[i][c]), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        a[c] = [v / a[c][c] for v in a[c]]
        for i in range(n):
            if i != c and a[i][c]:
                a[i] = [u - a[i][c] * v for u, v in zip(a[i], a[c])]
    return [r[n:] for r in a]


def quad(m, base, half=Q(1, 2)):
    n, out = len(m), {}
    for i in range(n):
        for j in range(i):
            if m[j][i]:
                out[(1 << (base + j)) | (1 << (base + i))] = 2 * half * m[j][i]
    return out


# ---- (1) of Both deletions with a stencil P, and (3), with the centered letters X
# Berezin integral over lambda, chi with the weight exp(1/2 l CD l - 1/2 c C c), field psi = l + c.
# A word of k centered letters in operator order is i^(-k) times the word in field order.
n = 4
FIELD = 0
for trial in range(12):
    C = skew(n)
    while inverse(C) is None:
        C = skew(n)
    Ci = inverse(C)
    A0, Adot = skew(n), skew(n)
    if trial % 3 == 0:                                  # a kernel of rank two: a zero of the Pfaffian
        A0 = [[Q(0)] * n for _ in range(n)]
        A0[0][1], A0[1][0] = Q(2), Q(-2)
    D, Dd = matmul(Ci, A0), matmul(Ci, Adot)            # CD = A0 and C Ddot = Adot are skew
    B = matmul(Dd, Ci)
    full = (1 << 2 * n) - 1
    weight = mul(expo(quad(A0, 0)), expo(quad(C, n, Q(-1, 2))))
    dweight = mul(quad(Adot, 0), weight)

    def lift(x):
        """X_i -> (lambda + chi)_i"""
        out = {}
        for k, v in x.items():
            t = {0: v}
            for i in range(n):
                if k >> i & 1:
                    t = mul(t, {1 << i: Q(1), 1 << (n + i): Q(1)})
            out = add((1, out), (1, t))
        return out

    def graded(x, p):
        """the factor i^(-k) for degree k = p modulo two: a real sign after a common factor"""
        return {k: v * (-1) ** ((bin(k).count("1") - p) // 2) for k, v in x.items()}

    def mean(x, w, p):
        return mul(w, lift(graded(x, p))).get(full, Q(0))

    def word(p, m=3):
        out = {}
        for _ in range(m):
            k = random.choice([q for q in range(n + 1) if q % 2 == p % 2])
            s = sum(1 << i for i in random.sample(range(n), k))
            out = add((1, out), (Q(random.randint(1, 5)), {s: Q(1)}))
        return out

    one_minus = [[int(i == j) - D[i][j] for j in range(n)] for i in range(n)]
    K = matmul(one_minus, Ci)
    for i in range(n):
        P, W = word(1), word(0)
        PW = mul(P, W)
        lhs = mean(mul({1 << j: D[i][j] for j in range(n) if D[i][j]}, PW), weight, 0)
        rhs = sum(K[i][j] * mean(left(j, PW), weight, 0) for j in range(n))
        need(lhs == rhs, "gluino equation with a stencil")
        inP = sum(K[i][j] * mean(mul(left(j, P), W), weight, 0) for j in range(n))
        inW = -sum(K[i][j] * mean(mul(P, left(j, W)), weight, 0) for j in range(n))
        need(lhs - inP == inW, "deletions split between the stencil and the source")
        # the same equation for words of one degree without the phases: field order has the opposite sign
        deg = random.choice((1, 3))
        V = {sum(1 << j for j in random.sample(range(n), deg)): Q(random.randint(1, 5))}
        row = mul({1 << j: D[i][j] for j in range(n) if D[i][j]}, V)
        field = lambda x: mul(weight, lift(x)).get(full, Q(0))
        cut = sum(K[i][j] * field(left(j, V)) for j in range(n))
        need(field(row) == -cut, "sign of a deletion in field order")
        FIELD += cut != 0
    for p in (0, 1):
        for _ in range(3):
            P, W = word(p), word(p)
            Y = mul(P, W)
            exact = mean(Y, dweight, 0)
            XAX = quad(Adot, 0)                         # 1/2 X^T A X
            trD = sum(Dd[i][i] for i in range(n))
            DX = [{1 << m: Dd[l][m] for m in range(n) if Dd[l][m]} for l in range(n)]
            val = mean(add((-1, mul(XAX, Y)), (trD / 2, Y)), weight, 0)
            val -= sum(mean(mul(DX[l], left(l, Y)), weight, 0) for l in range(n))
            val += sum(B[l][m] / 2 * mean(left(l, left(m, Y)), weight, 0) for l in range(n) for m in range(n))
            need(exact == val, "gauge equation (3)")

need(FIELD > 10, "the test of the sign is not empty")

# ---- the collar w = f*f for class functions f on SU(2), as polynomials in t = Tr U
def pmul(a, b):
    out = [Q(0)] * (len(a) + len(b) - 1)
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            out[i + j] += u * v
    return out


def pval(a, x):
    return sum(c * x ** k for k, c in enumerate(a))


chars = [[Q(1)], [Q(0), Q(1)]]                          # characters: chi_{n+1} = t chi_n - chi_{n-1}
while len(chars) < 12:
    up = [Q(0)] + chars[-1]
    chars.append([u - (chars[-2][k] if k < len(chars[-2]) else 0) for k, u in enumerate(up)])
for power in range(1, 9):
    coef = [1]                                          # multiplicities of the characters in (2 + t)^power
    for _ in range(power):
        new = [0] * (len(coef) + 1)
        for k, c in enumerate(coef):
            new[k] += 2 * c
            new[k + 1] += c
            if k:
                new[k - 1] += c
        coef = new
    test = [Q(0)] * (power + 1)
    for k, c in enumerate(coef):
        for m, u in enumerate(chars[k]):
            test[m] += c * u
    need(all(test[m] == comb(power, m) * 2 ** (power - m) for m in range(power + 1)), "expansion in characters")
    w = [Q(0)] * (power + 1)                            # the convolution divides by the dimension
    for k, c in enumerate(coef):
        for m, u in enumerate(chars[k]):
            w[m] += Q(c * c, k + 1) * u
    slope = sum(m * w[m] * Q(2) ** (m - 1) for m in range(1, power + 1))
    # along exp(sX) one has t = 2 cos(s/2), so the second derivative at identity is - slope / 2
    energy = sum(Q(c * c * k * (k + 2), 12) for k, c in enumerate(coef))      # integral of (Xf)^2
    need(-slope / 2 == -energy and energy > 0, "second derivative of the collar at identity")
    kappa = slope / pval(w, Q(2))
    rest = []
    for a in (1e-1, 1e-2, 1e-3):
        x = Q(2) - Q(a).limit_denominator(10 ** 6)
        rest.append((math.log(float(pval(w, x) / pval(w, Q(2)))) + float(kappa) * a) / a ** 2)
    need(max(map(abs, rest)) < 40 and abs(rest[1] - rest[2]) < 0.1 * (1 + abs(rest[2])), "the remainder is quadratic")

# ---- (18a) and the regrouping for the corrected scalars, with sources in an exterior algebra
# letters: generators 0..5; the source of an odd label is one more generator, of an even label a product of two
def subsets(items):
    return itertools.chain.from_iterable(itertools.combinations(items, r) for r in range(len(items) + 1))


REGROUP = {"sums": 0, "signs": 0}
for trial in range(10):
    par = [random.randint(0, 1) for _ in range(4)]      # parities of V and three fields
    src, pos = [], 6
    for q in par:
        src.append({(1 << pos): Q(1)} if q else {(3 << pos): Q(1)})
        pos += 1 if q else 2

    def source(K):
        out = {0: Q(1)}
        for i in K:
            out = mul(out, src[i])
        return out

    def element(odd):
        out = {}
        for _ in range(3):
            k = random.choice((1, 3) if odd else (0, 2, 4))
            out = add((1, out), (Q(random.randint(1, 4)), {sum(1 << i for i in random.sample(range(6), k)): Q(1)}))
        return out

    sets = [K for K in subsets(range(4)) if K]
    S = {K: mul(source(K), element(sum(par[i] for i in K) % 2)) for K in sets}
    dd = {}
    for K in sets:
        if sum(par[i] for i in K) % 2 == 0:
            c = random.randint(1, 5)
            dd[K] = {m: c * v for m, v in source(K).items()}
    total = add(*[(1, x) for x in S.values()], *[(1, x) for x in dd.values()])
    withV = add(*[(1, S[K]) for K in sets if 0 in K], *[(1, dd[K]) for K in dd if 0 in K])
    noV = add(*[(1, S[K]) for K in sets if 0 not in K], *[(1, dd[K]) for K in dd if 0 not in K])
    maskV = next(iter(src[0]))
    lhs = {k: v for k, v in expo(total).items() if k & maskV == maskV}
    need(lhs == mul(withV, expo(noV)), "(18a)")
    less = add(*[(1, S[K]) for K in sets if 0 in K], *[(1, dd[K]) for K in dd if K == (0,)])
    if any(0 in K and len(K) > 1 for K in dd):
        need(lhs != mul(less, expo(noV)), "(18a) needs the numbers of the larger sets")
    # the regrouping in the proof of Theorem 2, from the single coefficients.  A set is an increasing tuple.
    # x[K] is the coefficient of source(K), so source(K) x[K] is even.
    def sgn(*blocks):
        """sign for source(K1) x1 source(K2) x2 ... = sgn source(K1 u K2 ...) x1 x2 ..."""
        flat = [i for K in blocks for i in K if par[i]]
        out = (-1) ** sum(a > b for a, b in itertools.combinations(flat, 2))
        for a, b in itertools.combinations(blocks, 2):
            out *= (-1) ** (sum(par[i] for i in a) * sum(par[i] for i in b))
        return out

    def minus(A, K):
        return tuple(i for i in A if i not in K)

    def scale(k, x):
        return {m: k * v for m, v in x.items()}

    def product(x):
        """coefficients of exp(sum source(K) x[K]) as sums over partitions"""
        out = {(): {0: Q(1)}}
        for A in sorted(set(subsets((1, 2, 3))) - {()}, key=len):
            tot = {}
            for K in subsets(A[1:]):
                K = (A[0],) + K
                if K in x:
                    tot = add((1, tot), (sgn(K, minus(A, K)), mul(x[K], out[minus(A, K)])))
            out[A] = tot
        return out

    few = [K for K in subsets((1, 2, 3)) if K]
    odd = {K: sum(par[i] for i in K) % 2 for K in few}
    s_ = {K: element(odd[K]) for K in few}
    d_ = {K: {0: Q(random.randint(1, 5))} for K in few if not odd[K]}
    con = {K: element(odd[K]) for K in few}
    both = {K: add((1, s_[K]), (1, d_[K])) if K in d_ else s_[K] for K in few}
    T0, T, D = product(s_), product(both), product(d_)
    whole = expo(add(*[(1, mul(source(K), both[K])) for K in few]))
    need(whole == add(*[(1, mul(source(A), T[A])) for A in T]), "coefficients from partitions")
    A = (1, 2, 3)

    def double(D, signs=True):
        tot = {}
        for K in subsets(A):
            for J in subsets(minus(A, K)):
                if J and D.get(K):
                    R = minus(minus(A, K), J)
                    tot = add((1, tot), (sgn(K, J, R) if signs else 1, mul(D[K], mul(con[J], T0[R]))))
        return tot

    clean = lambda x: {k: v for k, v in x.items() if v}
    single = clean(add(*[(sgn(J, minus(A, J)), mul(con[J], T[minus(A, J)])) for J in few]))
    need(clean(double(D)) == single, "regrouping")
    REGROUP["sums"] += clean(double({**d_, (): {0: Q(1)}})) != single
    REGROUP["signs"] += clean(double(D, signs=False)) != single

need(REGROUP["sums"] > 0 and REGROUP["signs"] > 0, "the regrouping needs the exponential and the signs")

# ---- (3) and the split (16) with one link z in U(1): all functions of the link are Laurent polynomials in z
class Laurent:
    def __init__(s, c):
        s.c = {k: Q(v) for k, v in c.items() if v}

    def __bool__(s):
        return bool(s.c)

    def __add__(s, o):
        o = o if isinstance(o, Laurent) else Laurent({0: o})
        out = defaultdict(Q, s.c)
        for k, v in o.c.items():
            out[k] += v
        return Laurent(out)

    __radd__ = __add__

    def __mul__(s, o):
        if not isinstance(o, Laurent):
            return Laurent({k: v * o for k, v in s.c.items()})
        out = defaultdict(Q)
        for k, v in s.c.items():
            for m, u in o.c.items():
                out[k + m] += v * u
        return Laurent(out)

    __rmul__ = __mul__

    def __truediv__(s, n):
        return s * Q(1, n)

    def dot(s):                                         # the invariant derivative z d/dz
        return Laurent({k: k * v for k, v in s.c.items()})


def laurent(width=1, k=3):
    return Laurent({m: random.randint(-k, k) for m in range(-width, width + 1)})


def dots(x):
    out = {k: (v.dot() if isinstance(v, Laurent) else Laurent({})) for k, v in x.items()}
    return {k: v for k, v in out.items() if v}


def scaled(c, x):
    return {k: v for k, v in ((k, c * v) for k, v in x.items()) if v}


n = 4
for trial in range(8):
    C = skew(n)
    while inverse(C) is None:
        C = skew(n)
    Ci = inverse(C)
    A0 = [[Laurent({}) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for j in range(i):
            A0[i][j] = laurent()
            A0[j][i] = -1 * A0[i][j]
    Adot = [[v.dot() for v in r] for r in A0]
    Dd = [[sum((Ci[i][l] * Adot[l][j] for l in range(n)), Laurent({})) for j in range(n)] for i in range(n)]
    B = [[sum((Dd[i][l] * Ci[l][j] for l in range(n)), Laurent({})) for j in range(n)] for i in range(n)]
    boson = laurent(2)                                  # the bosonic weight; the force times it is its derivative
    fermion = mul(expo(quad(A0, 0)), expo(quad(C, n, Q(-1, 2))))
    full = (1 << 2 * n) - 1

    def lift(x):
        out = {}
        for k, v in x.items():
            t = {0: v}
            for i in range(n):
                if k >> i & 1:
                    t = mul(t, {1 << i: Q(1), 1 << (n + i): Q(1)})
            out = add((1, out), (1, t))
        return out

    def mean(x, w):                                     # Haar integral, Berezin integral, phases of the letters
        x = {k: v * (-1) ** (bin(k).count("1") // 2) for k, v in x.items()}
        top = mul(fermion, lift(x)).get(full, Laurent({}))
        return (w * top if isinstance(top, Laurent) else w * Laurent({0: top})).c.get(0, Q(0))

    def word(p, m=2):
        out = {}
        for _ in range(m):
            k = random.choice([q for q in range(n + 1) if q % 2 == p % 2])
            out = add((1, out), (1, {sum(1 << i for i in random.sample(range(n), k)): laurent()}))
        return {k: v for k, v in out.items() if v}

    trD = sum((Dd[i][i] for i in range(n)), Laurent({}))
    DX = [{1 << m: Dd[l][m] for m in range(n) if Dd[l][m]} for l in range(n)]
    def bracket(Y):                                     # the terms with two deletions or one, on a word
        parts = [(-1, mul(DX[l], left(l, Y))) for l in range(n)]
        parts += [(1, scaled(B[l][m] * Q(1, 2), left(l, left(m, Y)))) for l in range(n) for m in range(n) if B[l][m]]
        return add((1, dots(Y)), *parts)
    for p in (0, 1):
        P, E = word(p), word(p)
        Y = mul(P, E)
        # the force times 2/g^2 is the derivative of the logarithm of the bosonic weight
        rowsum = lambda y: mean(y, boson.dot()) + mean(add((-1, mul(quad(Adot, 0), y)), (1, scaled(trD * Q(1, 2), y))), boson)
        need(rowsum(Y) == -mean(bracket(Y), boson), "gauge equation with the force and the link")
        vary = [(-1, mul(P, dots(E)))]
        vary += [(1, mul(P, mul(DX[l], left(l, E)))) for l in range(n)]
        for l in range(n):
            for m in range(n):
                if B[l][m]:
                    vary.append((-(-1) ** p, scaled(B[l][m], mul(left(l, P), left(m, E)))))
                    vary.append((-1, scaled(B[l][m] * Q(1, 2), mul(P, left(l, left(m, E))))))
        need(rowsum(Y) + mean(mul(bracket(P), E), boson) == mean(add(*vary), boson), "the split (16)")

# ---- the number in (14b): four Gaussian sites, one block step, the renormalized equation beside a separated field
for trial in range(20):
    K = [[Q(6 + i) if i == j else Q(random.randint(-1, 1), 1) for j in range(4)] for i in range(4)]
    K = [[K[min(i, j)][max(i, j)] for j in range(4)] for i in range(4)]
    K[0][1] = K[1][0] = Q(-1)
    G = inverse(K)
    block = [[Q(1), Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(1), Q(1)]]
    GB = matmul(G, [list(c) for c in zip(*block)])
    inner = inverse(matmul(block, GB))
    drop = matmul(matmul(GB, inner), [list(c) for c in zip(*GB)])
    cond = [[G[i][j] - drop[i][j] for j in range(4)] for i in range(4)]       # covariance at block fields zero
    scalar = sum(K[0][j] * cond[0][j] for j in range(4)) - 1                  # scalar of the row phi (K phi) - 1 at site 0
    wick = lambda i, j, k, l: G[i][j] * G[k][l] + G[i][k] * G[j][l] + G[i][l] * G[j][k]
    raw = sum(K[0][j] * G[0][j] for j in range(4)) - 1
    beside = sum(K[0][j] * wick(0, j, 3, 3) for j in range(4)) - G[3][3]
    need(raw == 0 and beside == 0, "the exact equation, alone and beside a separated field")
    # what is left after the block step is a quadratic form in the block fields; its mean value is minus the scalar
    left_over = sum(K[0][j] * drop[0][j] for j in range(4))
    need(scalar != 0 and left_over == -scalar, "the mean value of the renormalized equation is not zero")
    var = matmul(block, GB)[1][1]                       # the separated field is the square of the second block field
    need(sum(K[0][j] * (drop[0][j] * var + 2 * GB[0][1] * GB[j][1]) for j in range(4)) == left_over * var, "a multiple of the identity")

# ---- Lemma 1: numbers of fields, and the ideal of the equations
def table(on, top=14):
    F = {(0, 0): 1}
    letters = []
    for r in range(top):
        letters.append((4 + 2 * r, 2 * (r + 3) * (r + 1) if on else 4 * comb(r + 4, 3) - comb(r + 5, 3), True))
        letters.append((3 + 2 * r, 2 * (r + 2) * (r + 1) if on else 4 * comb(r + 3, 3), False))
    for wt, count, bose in letters:
        if wt > top:
            continue
        for _ in range(count):
            for ch in (1, 0, -1):
                new = defaultdict(int)
                for (w, m), c in F.items():
                    k = 0
                    while w + k * wt <= top and (bose or k < 2):
                        new[w + k * wt, m + k * ch] += c
                        k += 1
                F = new
    return [F.get((w, 0), 0) - F.get((w, 1), 0) for w in range(top + 1)]


off, on = table(False), table(True)
need([off[w] for w in range(6, 13)] == [6, 24, 85, 196, 460, 960, 2065], "invariant polynomials")
need([on[w] for w in range(6, 13)] == [6, 24, 69, 156, 318, 636, 1253], "independent free fields")
need([off[w] - on[w] for w in range(6, 13)] == [0, 0, 16, 40, 142, 324, 812], "equations")
# weights 4 and 9/2 by hand: a gluino equation times a letter, a gauge equation times a letter, a gluino equation times F
need((off[8] - on[8], off[9] - on[9]) == (4 * 4, 4 * 4 + 4 * 6), "equations of weight 4 and 9/2")


def rank(rows):
    mod, rows, r = 2147483647, [dict(x) for x in rows], 0
    piv = {}
    for x in rows:
        x = {k: v % mod for k, v in x.items() if v % mod}
        while x:
            k = min(x)
            if k in piv:
                c = x[k]
                for a, v in piv[k].items():
                    t = (x.get(a, 0) - c * v) % mod
                    if t:
                        x[a] = t
                    else:
                        x.pop(a, None)
            else:
                inv = pow(x[k], mod - 2, mod)
                piv[k] = {a: v * inv % mod for a, v in x.items()}
                r += 1
                break
    return r


# homogeneous polynomial solutions: curvatures and spinors, degrees up to four
def monos(d):
    return [m for m in itertools.product(range(d + 1), repeat=4) if sum(m) == d]


def dif(m, i):
    return (m[i], tuple(v - (j == i) for j, v in enumerate(m))) if m[i] else (0, None)


planes = list(itertools.combinations(range(4), 2))
for d in range(5):
    idx = {(p, m): i for i, (p, m) in enumerate(itertools.product(planes, monos(d)))}
    closed, coclosed = [], []
    if d:
        for tri in itertools.combinations(range(4), 3):
            for m in monos(d - 1):
                row = {}
                for s, (i, pl) in zip((1, -1, 1), ((tri[0], (tri[1], tri[2])), (tri[1], (tri[0], tri[2])), (tri[2], (tri[0], tri[1])))):
                    up = tuple(v + (j == i) for j, v in enumerate(m))
                    row[idx[pl, up]] = row.get(idx[pl, up], 0) + s * up[i]
                closed.append(row)
        for nu in range(4):
            for m in monos(d - 1):
                row = {}
                for mu in range(4):
                    if mu != nu:
                        up = tuple(v + (j == mu) for j, v in enumerate(m))
                        pl = (min(mu, nu), max(mu, nu))
                        row[idx[pl, up]] = (1 if mu < nu else -1) * up[mu]
                coclosed.append(row)
    need(len(idx) - rank(closed) == 4 * comb(d + 4, 3) - comb(d + 5, 3), "closed two-forms")
    need(len(idx) - rank(closed + coclosed) == 2 * (d + 1) * (d + 3), "solutions of the Maxwell equation")
    # two-component spinors: sigma.d with integer matrices over the field with a root of -1 replaced by reals:
    # use the quaternion units as real 4x4 matrices on C^2 = R^4 (real count = 2 * complex count)
    unit = [[[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]],
            [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]],
            [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]],
            [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]]
    ids = {(a, m): i for i, (a, m) in enumerate(itertools.product(range(4), monos(d)))}
    eqs = []
    if d:
        for a in range(4):
            for m in monos(d - 1):
                row = {}
                for mu in range(4):
                    up = tuple(v + (j == mu) for j, v in enumerate(m))
                    for b in range(4):
                        if unit[mu][a][b]:
                            row[ids[b, up]] = row.get(ids[b, up], 0) + unit[mu][a][b] * up[mu]
                eqs.append(row)
    need(len(ids) - rank(eqs) == 2 * (d + 1) * (d + 2), "solutions of the Weyl equation")

# ---- Lemma 3: a triangular family in the order (degree down, total weight up) with small errors
def absprod(a, b):
    return [[sum(abs(x) * abs(y) for x, y in zip(r, c)) for c in zip(*b)] for r in a]


broken = 0
for trial in range(200):
    pairs = sorted({(random.randint(2, 5), random.randint(6, 12)) for _ in range(5)}, key=lambda p: (-p[0], p[1]))
    dims = [random.randint(1, 2) for _ in pairs]
    where = [b for b, d in enumerate(dims) for _ in range(d)]
    tot, small = len(where), Q(1, 10 ** 9)
    def family(earlier):
        rows = []
        for i in range(tot):
            row = [small * random.randint(-3, 3) for _ in range(tot)]
            for j in range(tot):
                if where[j] > where[i] or (earlier and where[j] < where[i]):
                    row[j] += random.randint(-3, 3)
            row[i] += 1
            rows.append(row)
        return rows
    def bounded(rows):                                  # |inverse| <= sum of the powers of the strictly later part
        later = [[rows[i][j] if where[j] > where[i] else Q(0) for j in range(tot)] for i in range(tot)]
        power = bound = [[Q(int(i == j)) for j in range(tot)] for i in range(tot)]
        for _ in dims:
            power = absprod(power, later)
            bound = [[a + b for a, b in zip(r, q)] for r, q in zip(bound, power)]
        inv = inverse(rows)
        return inv is not None and all(abs(a) <= b + Q(1, 1000) for r, q in zip(inv, bound) for a, b in zip(r, q))
    need(bounded(family(False)), "independent rows, with the bound of the triangular argument")
    broken += not bounded(family(True))
need(broken > 100, "with entries in earlier pairs the bound fails")

# ---- Lemma 2 (c): the powers in each term, from the number of clovers and letters in it
# g^2 <= C t^2 S^-2 and 1 <= h^2 <= S.  A term g^(2a) with n1 clovers and k1 letters in a row with n and k is read with
# t^n1 h^k1, so it has the factor g^(2a) t^(n1-n) h^(k1-k).
def factor(a, n, k, n1, k1):
    t, S, h = 2 * a + n1 - n, -2 * a, k1 - k
    return t, S + max(0, Q(h, 2))                       # the largest power of S when the power of t is zero or one


for n_c, k_l in itertools.product(range(0, 5), range(0, 6)):
    if n_c + k_l < 2 or k_l % 2 and n_c + k_l < 2:
        continue
    terms = []
    if k_l >= 1:                                        # the gluino row: equation times P with n clovers, k - 1 letters
        if k_l >= 2:
            terms.append(("deletion in P", 0, n_c, k_l - 2))
        terms.append(("one more curvature", 0, n_c + 1, k_l))
    if n_c >= 1:                                        # the gauge row: force times P with n - 1 clovers, k letters
        terms += [("force of the letters", 1, n_c - 1, k_l + 2), ("trace", 1, n_c - 1, k_l), ("transport", 1, n_c - 1, k_l)]
        if n_c >= 2:
            terms.append(("clover replaced by a number", 1, n_c - 2, k_l))
        if k_l >= 1:
            terms.append(("letter replaced", 1, n_c - 1, k_l))
        if k_l >= 2:
            terms.append(("two deletions", 1, n_c - 1, k_l - 2))
    for name, a, n1, k1 in terms:
        t, big = factor(a, n_c, k_l, n1, k1)
        need(t >= 1 and big <= 0 or t == 0 and big <= 0 and n1 + k1 == n_c + k_l - 2, "order of the term: " + name)
        need((name == "force of the letters") <= (big == -1 and t == 1), "the cubic term has the factor t / S")

# ---- (15a): the orthogonal complement of the full derivatives is a complement of the free ones
def rk(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(r + 1, len(rows)):
            f = rows[i][c] / rows[r][c]
            rows[i] = [u - f * v for u, v in zip(rows[i], rows[r])]
        r += 1
    return r


def kernel(rows, dim):
    rows, piv, r = [list(x) for x in rows], [], 0
    for c in range(dim):
        p = next((i for i in range(r, len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [v / rows[r][c] for v in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c]:
                rows[i] = [u - rows[i][c] * v for u, v in zip(rows[i], rows[r])]
        piv.append(c)
        r += 1
    out = []
    for c in range(dim):
        if c not in piv:
            v = [Q(0)] * dim
            v[c] = Q(1)
            for i, q in enumerate(piv):
                v[q] = -rows[i][c]
            out.append(v)
    return out


bad = 0
for trial in range(60):
    part = [random.randint(1, 3) for _ in range(3)]     # the numbers of factors q = 2, 3, 4
    level = [q for q, d in enumerate(part) for _ in range(d)]
    dim, full_, free_ = len(level), [], []
    for q, d in enumerate(part):                        # independent leading parts in each degree, any higher terms
        for _ in range(random.randint(0, d)):
            lead = [Q(random.randint(-3, 3)) if l == q else Q(0) for l in level]
            if rk(free_ + [lead]) > rk(free_):
                free_.append(lead)
                full_.append([a + (random.randint(-3, 3) if l > q else 0) for a, l in zip(lead, level)])
    if not free_:
        continue
    U = kernel(full_, dim)
    need(len(U) + len(full_) == dim and rk(U + free_) == dim, "(15a)")
    if len(U) < dim:                                    # another complement of the full derivatives
        other = [[a + b for a, b in zip(u, full_[0])] for u in U] if U else U
        if U and rk(other + full_) == dim:
            bad += rk(other + free_) < dim
two = [[Q(1), Q(1)]], [[Q(1), Q(0)]]                    # derivatives a + b and a: the complement a fails
need(rk(two[1] + two[0]) == 2 and rk(two[1] + two[1]) == 1, "a complement that is not orthogonal fails")

# ---- exponents in section 3
eps = Q(1, 100)
for wbar in [Q(k, 2) for k in range(8, 25)]:
    up, down = wbar - 4, wbar - 3
    need(up - down == -1, "each earlier step in (9) gains 1/L")
    need(up + 2 * eps - down <= -1 + 2 * eps and -1 + 2 * eps <= -Q(1, 20), "smallness in (14)")
    for J in range(1, 4):
        shift = sum(Q(random.randint(6, 14), 2) - 4 for _ in range(J))
        need((wbar + shift) - 4 == (wbar - 4) + shift, "weight of a set with the equation")

# ---- (8)-(11) and (14) as sums over the levels, with random ratios and constants that obey (1) of Schedule breaking
for wbar in [Q(k, 2) for k in range(8, 25)]:
    for trial in range(6):
        n, up, down, eps_ = random.randint(20, 60), float(wbar) - 4, float(wbar) - 3, 0.01
        logL = sorted(random.uniform(20, 200) for _ in range(n))              # log L_i, i = 1..n, growing with i
        logC = [l / random.uniform(1000, 3000) for l in logL]
        inside = lambda a, b, f: sum(f(i) for i in range(a, b))               # steps i+1 -> i with a <= i < b
        log_z = [2 * logC[-1] + inside(s, n, lambda i: logC[i] - down * logL[i]) for s in range(n)]
        lift_ = lambda i, s: inside(s, i, lambda m: up * logL[m] + logC[m])   # log of the norm of L_{i,s}
        total = max(lift_(n, s) + log_z[s] for s in range(n)) + math.log(n)
        need(total <= -0.9 * logL[-1], "(10)")
        for s in range(0, n, 7):
            r_s = max([lift_(s, i) + log_z[i] for i in range(0, s + 1)]) + math.log(n)
            M_s, M_0 = inside(s, n, lambda i: logL[i]), inside(0, n, lambda i: logL[i])
            need(max(r_s, log_z[s]) <= eps_ * M_0 - down * M_s + math.log(n), "(11)")
            need((up + eps_) * M_0 + eps_ * M_0 - down * M_s <= (up + 2 * eps_) * (M_0 - M_s) - (1 - 2 * eps_) * M_s + 1e-6 * M_0
                 and (1 - 2 * eps_) * M_s >= M_s / 20, "(14)")

# ---- units of one label: a monomial of the parent in the coordinates of a child
for L in (3, 9, 27):
    for delta in range(-(L // 2), L // 2 + 1):
        for deg in range(5):
            y = Q(random.randint(-9, 9), 7)
            whole = (y / L + Q(delta, L)) ** deg
            parts = [comb(deg, i) * Q(1, L) ** i * Q(delta, L) ** (deg - i) for i in range(deg + 1)]
            need(whole == sum(c * y ** i for i, c in enumerate(parts)) and all(abs(c) <= comb(deg, i) * Q(1, L) ** i for i, c in enumerate(parts)), "units of a_s")

# ---- (5): summation by parts on a ring
for trial in range(20):
    N = 12
    f, g = ([Q(random.randint(-5, 5)) for _ in range(N)] for _ in range(2))
    need(sum(f[o] * (g[(o + 1) % N] - g[o - 1]) + (f[(o + 1) % N] - f[o - 1]) * g[o] for o in range(N)) == 0, "summation by parts")

print("PASS", COUNT, "comparisons; no packet estimate and no interacting limit is tested")
