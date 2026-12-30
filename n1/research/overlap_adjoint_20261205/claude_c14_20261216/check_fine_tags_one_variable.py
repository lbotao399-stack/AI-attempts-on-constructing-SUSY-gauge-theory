# Exact checks for fine_tags_one_variable.md. Fractions only; single thread; small sizes.
import itertools, random
from fractions import Fraction as F
from math import comb, factorial

random.seed(20261216)

def esym(ws, k):
    e = [F(1)] + [F(0)] * k
    for w in ws:
        for i in range(k, 0, -1):
            e[i] += e[i - 1] * w
    return e[k]

def brute_coeffs(vs):
    n = len(vs); p = [F(0)] * (n + 1); ell = [F(0)] * (n + 1)
    for S in itertools.chain.from_iterable(itertools.combinations(range(n), r) for r in range(n + 1)):
        t = F(1)
        for i in range(n):
            t *= (1 - vs[i]) if i in S else vs[i]
        p[len(S)] += t
        if any(vs[i] <= THR for i in S):
            ell[len(S)] += t
    return p, ell

def poly_coeffs(vs):  # prod (v + x(1-v)) in x
    c = [F(1)]
    for v in vs:
        d = [F(0)] * (len(c) + 1)
        for i, a in enumerate(c):
            d[i] += a * v; d[i + 1] += a * (1 - v)
        c = d
    return c

def rand_field(n, nzero, nlow, nband):
    vs = [F(0)] * nzero
    vs += [F(random.randint(1, 50), 50 * BETA * random.choice([1, 7, 400])) for _ in range(nlow)]  # 0<v<=1/beta
    vs += [F(random.randint(1, 255), 256) for _ in range(nband)]                                  # hard band
    while len(vs) < n:
        vs.append(F(random.randint(1, 999), 1000) * (1 - F(1, BETA)) + F(1, BETA) + F(1, 10**6))
    random.shuffle(vs); return vs

BETA = 300; THR = F(1, BETA)
n = 9; Vq = F(n, 3)   # 3V quartets -> V = n/3
nchk = 0
fields = []
for trial in range(120):
    nzero = random.choice([0, 0, 0, 1, 2, 3]); nlow = random.randint(0, 3); nband = random.randint(2, 4)
    nlow = min(nlow, n - nzero - nband)
    vs = rand_field(n, nzero, nlow, nband)
    p, ell = brute_coeffs(vs)
    # (a) mass polynomial = brute coefficients
    assert poly_coeffs(vs) == p
    Z = [i for i in range(n) if vs[i] == 0]; h = len(Z)
    pos = [vs[i] for i in range(n) if vs[i] > 0]
    wlo = [(1 - v) / v for v in pos if v <= THR]; whi = [(1 - v) / v for v in pos if v > THR]
    wpos = wlo + whi
    pred = F(1)
    for v in pos: pred *= v
    Y = sum(wlo, F(0)) / Vq; A = sum(whi, F(0)) / Vq
    for j in range(0, n + 1):
        if h == 0:
            # (b) invertible: ell_j = p0 sum_{k>=1} e_k(lo) e_{j-k}(hi); high part = p0 e_j(hi)
            assert ell[j] == pred * sum(esym(wlo, k) * esym(whi, j - k) for k in range(1, j + 1))
            assert p[j] - ell[j] == pred * esym(whi, j)
        else:
            # (c) singular: p_{2j}=0 for j<h, p_{2j}=p_red e_{j-h}(pos), ell_j=p_{2j}
            if j < h: assert p[j] == 0
            else: assert p[j] == pred * esym(wpos, j - h)
            assert ell[j] == p[j]
        # (d) e_k <= (sum)^k/k!
        for k in range(0, j + 1):
            assert esym(wlo, k) <= sum(wlo, F(0)) ** k / factorial(k)
        nchk += 1
    # (e) upper constants
    for j in range(1, n + 1):
        if h == 0 and j >= 1:
            lhs = ell[j] / (pred * Vq ** j)
            eps = [esym(wlo, k) / Vq ** k for k in range(j + 1)]
            mid = sum(eps[k] * A ** (j - k) / factorial(j - k) for k in range(1, j + 1))
            assert lhs <= mid <= (Y + Y ** j) * (1 + A) ** j / factorial(j)
            expA = sum(A ** i / factorial(i) for i in range(j + 1))   # partial sum <= e^A
            assert mid <= expA * sum(eps[1:])
            assert sum(eps[1:]) <= sum(Y ** k / factorial(k) for k in range(1, j + 1)) <= 2 * (Y + Y ** j)
            # lower: ell_j/(p0 V^j) >= min_n c_n * sum eps_k, c_n = 1/(n!(32*255)^n) when V>=64j (band count M>=3V/64)
        if 1 <= h <= j:
            lhs = ell[j] / (pred * Vq ** (j - h))
            eps = [esym(wlo, k) / Vq ** k for k in range(j - h + 1)]
            mid = sum(eps[k] * A ** (j - h - k) / factorial(j - h - k) for k in range(0, j - h + 1))
            assert lhs <= mid <= (1 + Y ** (j - h)) * (1 + A) ** (j - h) / factorial(j - h)
            assert sum(eps) <= sum(Y ** k / factorial(k) for k in range(0, j - h + 1)) <= 3 * (1 + Y ** (j - h))
    # (f) lower bound via hard band count M (w in [1/255,255])
    M = sum(1 for v in vs if F(1, 256) <= v <= F(255, 256))
    for k in range(0, n + 1):
        wb = [(1 - v) / v for v in vs if F(1, 256) <= v <= F(255, 256)]
        assert esym(wb, k) >= F(comb(M, k), 255 ** k)
        assert esym(whi, k) >= esym(wb, k)   # band subset of high since beta>256
    # (g) high part pointwise <= p0 (3 beta)^j / j!  in units V^j (w < beta, 3V quartets)
    for j in range(n + 1):
        if h == 0:
            assert (p[j] - ell[j]) / Vq ** j <= pred * F(3 * BETA) ** j / factorial(j)
    fields.append((vs, p, ell, h, pred, Y))
# (f') S_N = E_0 Y: a single positive low mark on a singular field gives zero
for vs, p, ell, h, pred, Y in fields:
    if h >= 1:
        for l in range(n):
            if 0 < vs[l] <= THR:
                t = (1 - vs[l])
                for i in range(n):
                    if i != l: t *= vs[i]
                assert t == 0
# (k) binomial lower constant: comb(M,k) >= (M-k)^k/k! >= (V/32)^k/k! for M>=3V/64, V>=64k
for V in range(64, 2000, 37):
    M = -(-3 * V // 64)
    for k in range(0, V // 64 + 1):
        if k > 6: break
        assert comb(M, k) * factorial(k) * 32 ** k >= V ** k
print("pointwise checks passed:", nchk)

# (h) integrated identities on a discrete measure: L_1 = E_0 Y + zeta_1 exactly, and sector decomposition for all j
wts = [F(random.randint(1, 9)) for _ in fields]
Z0 = sum(w * (f[1][0]) for w, f in zip(wts, fields))
assert Z0 > 0
for j in range(1, 5):
    Lj = sum(w * f[2][j] for w, f in zip(wts, fields)) / (Vq ** j * Z0)
    inv = sum(w * f[2][j] for w, f in zip(wts, fields) if f[3] == 0) / (Vq ** j * Z0)
    sec = F(0)
    for hh in range(1, j + 1):
        zeta = sum(w * f[4] for w, f in zip(wts, fields) if f[3] == hh) / (Vq ** hh * Z0)
        if zeta == 0: continue
        num = sum(w * f[4] * esym([(1 - v) / v for v in f[0] if v > 0], j - hh) for w, f in zip(wts, fields) if f[3] == hh)
        den = sum(w * f[4] for w, f in zip(wts, fields) if f[3] == hh)
        sec += zeta * (num / den) / Vq ** (j - hh)
    assert Lj == inv + sec
    if j == 1:
        EY = sum(w * f[1][0] * f[5] for w, f in zip(wts, fields)) / Z0
        z1 = sum(w * f[4] for w, f in zip(wts, fields) if f[3] == 1) / (Vq * Z0)
        assert Lj == EY + z1
        print("L_1 = E_0 Y + zeta_1:", Lj == EY + z1)
print("sector decomposition of L_j exact for j=1..4")

# (i) absorption on a complement: L(1-e) <= main + e * (R-L) with R-L <= (3beta)^j/j!  (algebra)
# (j) one deep mode: Y^j / sum_k eps_k unbounded
for W in [F(10) ** 3, F(10) ** 6, F(10) ** 9]:
    wlo = [W]; Y = W / Vq
    lam = sum(esym(wlo, k) / Vq ** k for k in range(1, 4))
    print("deep mode W=%s: Y^3/Lambda_3 =" % W, float(Y ** 3 / lam))
