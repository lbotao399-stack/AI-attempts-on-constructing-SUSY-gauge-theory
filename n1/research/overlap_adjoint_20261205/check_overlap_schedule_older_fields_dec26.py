"""Finite checks for overlap_schedule_older_fields_dec26.md.

Only finite algebra and recursions with sample constants are tested.
No estimate of the packets and no interacting integral is tested.
"""
import itertools
import math
import random

import numpy as np

COUNT = 0


def ok(cond, what):
    global COUNT
    COUNT += 1
    if not cond:
        raise SystemExit("FAIL: " + what)


# ---------------------------------------------------------------- 1. ranks
P = 1000033            # a prime, 1 mod 4 (checked below)


def inv(a):
    return pow(int(a) % P, P - 2, P)


def rank_mod(rows):
    a = np.array(rows, dtype=np.int64) % P
    r = 0
    for c in range(a.shape[1]):
        piv = np.nonzero(a[r:, c])[0]
        if len(piv) == 0:
            continue
        k = r + piv[0]
        if k != r:
            a[[r, k]] = a[[k, r]]
        a[r] = a[r] * inv(a[r, c]) % P
        col = a[:, c].copy()
        col[r] = 0
        nz = np.nonzero(col)[0]
        a[nz] = (a[nz] - col[nz, None] * a[r][None, :]) % P
        r += 1
        if r == a.shape[0]:
            break
    return r


def sqrt_minus_one():
    for g in range(2, 50):
        x = pow(g, (P - 1) // 4, P)
        if x * x % P == P - 1:
            return x
    raise SystemExit("no root")


def gammas(im):
    s0 = np.eye(2, dtype=np.int64)
    s1 = np.array([[0, 1], [1, 0]], dtype=np.int64)
    s2 = np.array([[0, -im], [im, 0]], dtype=np.int64) % P
    s3 = np.array([[1, 0], [0, -1]], dtype=np.int64)
    g = [np.kron(s1, s1), np.kron(s1, s2), np.kron(s1, s3), np.kron(s2, s0)]
    return [x % P for x in g]


PLANES = list(itertools.combinations(range(4), 2))


def null_vector(rng, im):
    # p.p = 0 with random parameters: p = (a+b, i(a-b), c+d, i(c-d)) with ab+cd=0
    a, c = rng.randrange(1, P), rng.randrange(1, P)
    b = rng.randrange(1, P)
    d = (-a * b) * inv(c) % P
    return [(a + b) % P, im * (a - b) % P, (c + d) % P, im * (c - d) % P]


def gluon(rng, im):
    k = null_vector(rng, im)
    e = [rng.randrange(P) for _ in range(4)]
    # make e.k = 0 by changing one component with k_mu != 0
    m = next(i for i in range(4) if k[i])
    s = sum(e[i] * k[i] for i in range(4) if i != m) % P
    e[m] = (-s) * inv(k[m]) % P
    f = [(k[r] * e[t] - k[t] * e[r]) % P for r, t in PLANES]
    return k, f


def gluino(rng, im, gam):
    p = null_vector(rng, im)
    sl = sum(p[m] * gam[m] for m in range(4)) % P
    s = np.array([rng.randrange(P) for _ in range(4)], dtype=np.int64)
    s = sl @ s % P        # sl*sl = p.p = 0, so sl s = 0
    ok(not np.any(sl @ s % P), "free equation of the gluino")
    return p, [int(x) for x in s]


def ranks():
    rng = random.Random(7)
    ok(P % 4 == 1 and all(P % d for d in range(2, 1001)), "prime")
    im = sqrt_minus_one()
    gam = gammas(im)
    for m in range(4):
        for n in range(4):
            a = (gam[m] @ gam[n] + gam[n] @ gam[m]) % P
            ok(np.array_equal(a, (2 * (m == n)) * np.eye(4, dtype=np.int64)), "Clifford")
    # odd fields, two particles.  Columns: F X (24), its total derivatives (96),
    # F dX (96), dF X (96 with 16 Bianchi combinations).
    rows, rows_v, bianchi = [], [], []
    for _ in range(420):
        k, f = gluon(rng, im)
        p, s = gluino(rng, im, gam)
        base = [f[a] * s[b] % P for a in range(6) for b in range(4)]
        tot = [(k[m] + p[m]) * x % P for m in range(4) for x in base]
        fdx = [p[m] * x % P for m in range(4) for x in base]
        dfx = [k[m] * x % P for m in range(4) for x in base]
        rows.append(base + tot + fdx + dfx)
        rows_v.append(fdx + dfx)
        for (i, j, l) in itertools.combinations(range(4), 3):
            v = (k[i] * f[PLANES.index((j, l))] - k[j] * f[PLANES.index((i, l))]
                 + k[l] * f[PLANES.index((i, j))]) % P
            bianchi.append(v)
    ok(not any(bianchi), "Bianchi identity of the amplitudes")
    top = rank_mod(rows_v)
    ok(top == 136, f"two-particle rank of the weight 9/2: {top}")
    # three gluinos: symmetric spin tensors, 20 coordinates
    sym = list(itertools.combinations_with_replacement(range(4), 3))
    ok(len(sym) == 20, "20 symmetric triples")
    rows3 = []
    for _ in range(40):
        ss = [gluino(rng, im, gam)[1] for _ in range(3)]
        rows3.append([sum(ss[q[0]][a] * ss[q[1]][b] % P * ss[q[2]][c]
                          for q in itertools.permutations(range(3))) % P for a, b, c in sym])
    trip = rank_mod(rows3)
    ok(trip == 20, "rank of the triples")
    allodd = rank_mod(rows)
    dim_v = 24 + 96 + 196
    ok(dim_v == 316, "dim V odd")
    ok(96 + 80 + 20 == 196, "196 coordinates")
    # rows has degree-0 columns and degree-1 columns; scaling separates them
    ok(allodd == 24 + 136, f"rank of all two-particle columns {allodd}")
    ok(dim_v - (allodd + trip) == 136, "null fields for 9/2")
    # even fields: X X (6), derivatives (24), F F (21), X dX (64)
    rows0, rows1, rowsf = [], [], []
    pairs = list(itertools.combinations(range(4), 2))
    for _ in range(140):
        p, s = gluino(rng, im, gam)
        r, u = gluino(rng, im, gam)
        xx = [(s[a] * u[b] - u[a] * s[b]) % P for a, b in pairs]
        tot = [(p[m] + r[m]) * x % P for m in range(4) for x in xx]
        xdx = [(s[a] * r[m] % P * u[b] - u[a] * p[m] % P * s[b]) % P
               for m in range(4) for a in range(4) for b in range(4)]
        rows0.append(xx)
        rows1.append(tot + xdx)
        _, f = gluon(rng, im)
        _, g = gluon(rng, im)
        rowsf.append([(f[a] * g[b] + f[b] * g[a]) % P for a in range(6) for b in range(a, 6)])
    r0, r1, rf = rank_mod(rows0), rank_mod(rows1), rank_mod(rowsf)
    ok((r0, r1, rf) == (6, 48, 21), f"even ranks {r0, r1, rf}")
    dim_e = 6 + 24 + 85
    ok(21 + 64 == 85 and dim_e == 115, "dim V even")
    ok(dim_e - (r0 + r1 + rf) == 40, "null fields for 4")
    # more rows than each rank, so the ranks are saturated
    ok(allodd < 420 and r1 < 140, "saturated")


# ---------------------------------------------------------------- 2. colors and slots
def eps(a, b, c):
    return (a - b) * (b - c) * (c - a) // 2


def slots():
    def contracted(tensor):
        """the largest entry left after a pair of colors is joined"""
        out = 0
        for i, j in ((0, 1), (0, 2), (1, 2)):
            for c in range(3):
                tot = 0
                for t in itertools.product(range(3), repeat=3):
                    if t[i] == t[j] and t[3 - i - j] == c:
                        tot += tensor(*t)
                out = max(out, abs(tot))
        return out

    ok(contracted(eps) == 0, "contraction in one triple")
    ok(contracted(lambda a, b, c: eps(a, b, c) + (a == b) * (c == 0)) > 0, "the test can fail")
    # invariant tensors with three indices: the kernel of the generators is spanned by eps
    gens = []
    for g in range(3):
        m = np.array([[eps(g, a, b) for b in range(3)] for a in range(3)], dtype=float)
        e = np.eye(3)
        gens.append(np.kron(np.kron(m, e), e) + np.kron(np.kron(e, m), e) + np.kron(np.kron(e, e), m))
    sv = np.linalg.svd(np.vstack(gens))
    ok(int((sv[1] < 1e-9).sum()) + 27 - len(sv[1]) == 1, "one invariant with three colors")
    ker = sv[2][-1].reshape(3, 3, 3)
    ok(contracted(lambda a, b, c: ker[a, b, c]) < 1e-9, "it has no contraction")
    odd = [(1, 1), (0, 3)]
    even = [(0, 2), (2, 0)]
    best = 0
    for fam in (odd, even):
        for x, y in itertools.product(fam, repeat=2):
            for nf in range(min(x[0], y[0]) + 1):
                for nx in range(min(x[1], y[1]) + 1):
                    if nf + nx >= 1:
                        best = max(best, sum(x) + sum(y) - 2 * (nf + nx))
                        ok(x[0] + y[0] - 2 * nf <= 2, "at most two curvatures are open")
    ok(best == 4, "largest number of open slots")


# ---------------------------------------------------------------- 3. Lemma 2 with random blocks
NX, ND, NY, NQ = 2, 3, 4, 4          # lowest weight, its derivatives, top weight, remainder


def schedule(rng, target):
    """ratios that grow with the index until the total ratio is about 10**target"""
    out, j = [], 0
    while sum(math.log10(x) for x in out) < target:
        j += 1
        out += [3.0 + 2 * j] * int(rng.integers(3, 6))
    return out


def unit(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n)))[0]


def lemma2(wbar, rng, seed_top=True, seed_rem=True):
    """The coordinates are measured in units a_s.  All blocks are random with the sizes of
    the note.  Returns the logarithms, in units of log M, of the sizes that occur."""
    ratios = schedule(rng, 26)
    n = len(ratios)
    w0 = wbar - 1
    c = 0.7                                    # a constant C_j; the gain is L^{-1/2} or more
    x, d, y = slice(0, NX), slice(NX, NX + ND), slice(NX + ND, NX + ND + NY)
    dim = NX + ND + NY
    down, resid, reread = [], [], []           # from level s+1 to s, index s
    for lr in ratios:
        m = np.zeros((dim, dim))
        m[x, x] = lr ** (4 - w0) * unit(rng, NX)
        m[d, d] = lr ** (4 - wbar) * unit(rng, ND)
        m[y, y] = lr ** (4 - wbar) * unit(rng, NY)
        m[x, y] = c * lr ** (4 - wbar) * rng.normal(size=(NX, NY)) / 2
        m[d, y] = c * lr ** (4 - wbar) * rng.normal(size=(ND, NY)) / 2
        down.append(m)
        resid.append(c * lr ** (3 - wbar) * unit(rng, NQ))
        reread.append(c * lr ** (3 - wbar) * rng.normal(size=(dim, NQ)) / 3)
    logm = np.concatenate([[0.0], np.cumsum([math.log(z) for z in ratios])])   # log M_{0,s}
    big = logm[n]
    # a raw insertion: coordinates c0 and a remainder with zero readings
    c0 = np.zeros(dim)
    c0[y if seed_top else x] = rng.normal(size=NY if seed_top else NX)
    rem = rng.normal(size=NQ)
    size = math.exp((wbar - 4 + 0.01) * big)
    c0, rem = c0 * size / np.linalg.norm(c0), rem * size / np.linalg.norm(rem) * (1.0 if seed_rem else 1e-300)
    cs, qs = [None] * (n + 1), [None] * (n + 1)
    cs[n], qs[n] = c0, rem
    z = [None] * n
    for s in range(n - 1, -1, -1):
        z[s] = reread[s] @ qs[s + 1]
        cs[s] = down[s] @ cs[s + 1] + z[s]
        qs[s] = resid[s] @ qs[s + 1]
    # effective vector at the cutoff
    eff = c0.copy()
    back = np.eye(dim)
    for s in range(n - 1, -1, -1):
        back = back @ np.linalg.inv(down[s])
        eff = eff + back @ z[s]
    # the field with this vector, and the remainder at every level
    f = [None] * (n + 1)
    f[n] = eff
    for s in range(n - 1, -1, -1):
        f[s] = down[s] @ f[s + 1]
    # the array of the insertion minus the field with the effective vector.  Its coordinates are a
    # difference of large numbers, so only levels with M_{s,N} < e^23 can be tested in double precision.
    worst = -9.0
    for s in range(n + 1):
        if big - logm[s] <= 23:
            g = np.linalg.norm(qs[s]) + np.linalg.norm(cs[s] - f[s])
            bound = (wbar - 4 + 0.01) * big - (wbar - 3) * (big - logm[s])
            worst = max(worst, (math.log(g + 1e-300) - bound) / big)
    diff = np.linalg.norm(eff - c0) / size
    v = f[0]
    return (math.log(np.linalg.norm(v[NX:])) / big, math.log(np.linalg.norm(v[x])) / big,
            worst, diff, big, logm)


def scaling():
    rng = np.random.default_rng(11)
    with np.errstate(all="ignore"):
        for wbar in (4.0, 4.5):
            rest, low = [], []
            for _ in range(12):
                q, x, worst, diff, big, logm = lemma2(wbar, rng)
                ok(q <= 0.01 + 0.04, f"components outside the lowest weight {q}")
                ok(x <= 1.01 + 0.04, f"lowest component {x}")
                ok(worst <= 0.12, f"(4) at the levels near the cutoff {worst}")
                ok(diff <= 1.0, f"the effective vector is close to the readings {diff}")
                rest.append(q)
                low.append(x)
                for inside in (True, False):
                    null = q if inside else x
                    # coefficients of a null field of this size at the cutoff, relative to
                    # M_{0,s} M_{s,N}^{-1/20}
                    sizes = [(wbar - 4) + null - (wbar - 3) * (big - t) / big - t / big
                             + (big - t) / big / 20 for t in logm]
                    ok((max(sizes) <= -0.3) == inside, f"(9) needs the lowest weight in C {max(sizes)}")
            ok(max(rest) >= -0.03 and max(low) >= 0.95, f"the sizes are reached {max(rest), max(low)}")
            # without a remainder the lowest weight is reached through the matrices only
            q, x, _, _, _, _ = lemma2(wbar, rng, seed_rem=False)
            ok(x >= 0.9, "the top weight maps into the lowest one")
            # a field that starts in the lowest weight stays there
            q, x, _, _, _, _ = lemma2(wbar, rng, seed_top=False)
            ok(x >= 0.9, "the lowest weight is invariant")


# ---------------------------------------------------------------- 4. the filled torus
def filled(weight):
    """The saturated recursion for the sets that meet several cells, in logarithms.  weight is the
    power of L^{-(s-q)} in the label radius above q.  Returns (small, logarithm of the filled value)."""
    k, d = 2, 0.51
    ratio = math.log(27.0)
    s0, q, top = 6, 600, 1150
    pq = 60.0
    logr = -8 * pq

    def g(s):
        if s >= q:
            return logr + pq + (d - weight) * (s - q) * ratio
        return logr + pq + (14 / 5 - 29 / 10) * (q - max(s, s0)) * ratio

    def add(*x):
        m = max(x)
        return m + math.log(sum(math.exp(y - m) for y in x))

    h, small = -1e9, True
    for s in range(top - 1, s0 - 1, -1):
        cover = 2 * 0.05 * math.exp(min(19 / 20 * s * ratio, 700))
        sup = max((14 / 5 + weight * k) * m * ratio - cover * (m - 1) for m in range(2, 60))
        small = small and add(g(s + 1), h) + pq < math.log(0.5)
        if not small:
            return False, None
        h = sup + add(math.log(9 * 27) + h, pq + 2 * add(g(s + 1), h))
        if s >= s0 + 2:
            ok(h <= logr, "joint terms are small")
    return True, -k * logr - 14 / 5 * (q - s0) * ratio


def torus():
    small, kappa = filled(2.0)
    ok(small and kappa < 0, f"the filled value is small {kappa}")
    ok(not filled(0.0)[0], "without the weight above q the recursion is not small")
    ok(not filled(4 / 40)[0], "the weight for even fields does not pay the growth 51/100")


# ---------------------------------------------------------------- 5. a finite-dimensional model
CUTS = (1e2, 1e4, 1e6, 1e8)


def model():
    rng = np.random.default_rng(3)
    dim, nul, hil = 12, 5, 9
    keep = dim - nul

    def run(rank_old, remove_null=True):
        """The newer fields are the columns of f (dim -> hil) with a kernel of dimension nul.
        The older fields are a fixed matrix with values in the range of f.  V_N solves
        f_N V_N = older + error, plus an arbitrary null part that grows."""
        z = unit(rng, dim)
        null, comp = z[:, :nul], np.linalg.qr(z[:, nul:] + 0.3 * z[:, :nul] @ rng.normal(size=(nul, keep)))[0]
        f = rng.normal(size=(hil, dim)) @ (np.eye(dim) - null @ null.T)
        old = f @ comp @ rng.normal(size=(keep, rank_old)) @ rng.normal(size=(rank_old, dim))
        kappa = np.linalg.svd(f @ comp, compute_uv=False)[-1] ** 2
        out = []
        for n in CUTS:
            nn = np.linalg.qr(null + rng.normal(size=null.shape) / n ** 0.4)[0]
            fn = (f + rng.normal(size=f.shape) / n ** 0.4) @ (np.eye(dim) - nn @ nn.T)
            v = np.linalg.pinv(fn, rcond=1e-6) @ (old + rng.normal(size=old.shape) / n ** 0.4)
            grow = nn @ rng.normal(size=(nul, dim)) * n ** 0.3
            v = v + grow
            co = np.linalg.solve(np.hstack([comp, nn]), v)
            c = comp @ co[:keep] if remove_null else v
            # the older fields at the cutoff, with the remainder of the null part as in Lemma 4
            a = fn @ v + rng.normal(size=old.shape) * np.linalg.norm(grow) / n ** 0.7
            err = np.linalg.norm(a - f @ c)
            out.append((a, c, err))
        return f, comp, old, kappa, out

    with np.errstate(all="ignore"):
        for rank_old in (keep, keep - 2):
            f, comp, old, kappa, out = run(rank_old)
            limit = comp @ np.linalg.pinv(f @ comp) @ old
            for n, (a, c, err) in zip(CUTS, out):
                ok(err <= 8 * n ** -0.4 * (1 + np.linalg.norm(c)), f"the error in (12) {err}")
                ok(np.linalg.norm(c) <= 1.5 * np.linalg.norm(a) / math.sqrt(kappa) + 5, "c_N is bounded")
            dist = [np.linalg.norm(c - limit) for _, c, _ in out]
            ok(dist[-1] < 0.05 and dist[-1] < 0.05 * dist[0], f"c_N converges {dist}")
            ok(np.linalg.norm(out[-1][0] - old) < 0.05 * np.linalg.norm(old), "the older fields converge")
            last = out[-1][1]
            size = np.linalg.norm(old)
            ok(np.linalg.norm((f @ last).T @ (f @ last) - old.T @ old) < 0.02 * size ** 2, "scalar products are kept")
            rk = int((np.linalg.svd(last, compute_uv=False) > 0.05).sum())
            ok(rk == np.linalg.matrix_rank(old, tol=1e-8), f"rank of r {np.linalg.svd(last, compute_uv=False)}")
            ok((rk == keep) == (rank_old == keep), "onto only with the bound of Corollary 1")
        _, _, _, _, out = run(keep, remove_null=False)
        ok(np.linalg.norm(out[-1][1]) > 20 * np.linalg.norm(out[0][1]), "no limit with the null parts")


def main():
    ranks()
    slots()
    scaling()
    torus()
    model()
    print(f"PASS: {COUNT} comparisons")


if __name__ == "__main__":
    main()
