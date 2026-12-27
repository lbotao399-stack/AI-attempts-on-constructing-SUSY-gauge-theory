"""Finite checks for overlap_schedule_sectors_dec26.md. No estimate of the packets is tested."""
import itertools, math, random, time
from fractions import Fraction as Fr

COUNT = [0]


def ok(c, what):
    if not c:
        raise AssertionError(what)
    COUNT[0] += 1


def mul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def add(a, b, s=1):
    return [[x + s * y for x, y in zip(p, q)] for p, q in zip(a, b)]


def tr(a):
    return [list(c) for c in zip(*a)]


def app(a, v):
    return [sum(x * y for x, y in zip(r, v)) for r in a]


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def rank(rows):
    rows, r = [list(x) for x in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((i for i in range(r, len(rows)) if rows[i][c] != 0), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        rows[r] = [x / rows[r][c] for x in rows[r]]
        for i in range(len(rows)):
            if i != r and rows[i][c] != 0:
                rows[i] = [x - rows[i][c] * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


# ---------------------------------------------------------------- Theorem 2 in finite direct sums
def blocks(dims, rng, m=3):
    n = sum(dims)
    A = [[Fr(0)] * n for _ in range(n)]
    o = 0
    for d in dims:
        for i in range(d):
            for j in range(d):
                A[o + i][o + j] = Fr(rng.randint(-m, m))
        o += d
    return A


def test_commutant():
    """Sectors with full matrix algebras, Omega = sum of r_l e_l with sum r_l^2 = 1; E projects to the span of the e_l"""
    rng = random.Random(1)
    for dims, w in (((2, 3), (Fr(3, 5), Fr(4, 5))), ((2, 2, 3), (Fr(2, 7), Fr(3, 7), Fr(6, 7))), ((3, 1, 2), (Fr(1, 3), Fr(2, 3), Fr(2, 3)))):
        n, off = sum(dims), [sum(dims[:i]) for i in range(len(dims))]
        E = [[Fr(int(i == j and i in off)) for j in range(n)] for i in range(n)]
        Om = [Fr(0)] * n
        for o, x in zip(off, w):
            Om[o] = x
        ok(dot(Om, Om) == 1, "unit vector")
        for _ in range(12):
            A, B = blocks(dims, rng), blocks(dims, rng)
            ea, eb = mul(E, mul(A, E)), mul(E, mul(B, E))
            ok(mul(ea, eb) == mul(eb, ea), "the compressed operators commute")
            # z = E B E in the algebra; (2) and (10)
            zO = app(eb, Om)
            u, v = app(A, zO), app(A, Om)
            nz = max(abs(eb[o][o]) for o in off)
            ok(dot(u, u) <= nz ** 2 * dot(v, v), "(10)")
            hat = [[eb[off[max(k for k in range(len(off)) if off[k] <= i)]][off[max(k for k in range(len(off)) if off[k] <= i)]] if i == j else Fr(0)
                    for j in range(n)] for i in range(n)]
            ok(app(hat, v) == u, "(2) gives the diagonal operator")
        # the commutant of two generic elements and their transposes has the dimension of the number of sectors
        A, B = blocks(dims, rng), blocks(dims, rng)
        eqs = []
        for M in (A, B, tr(A), tr(B)):
            for i, j in itertools.product(range(n), repeat=2):
                row = [Fr(0)] * (n * n)
                for k in range(n):
                    row[i * n + k] += M[k][j]
                    row[k * n + j] -= M[i][k]
                eqs.append(row)
        ok(n * n - rank(eqs) == len(dims), "the commutant is abelian with one number for each sector")


# ---------------------------------------------------------------- Theorem 1: the full turn
def test_turn():
    """the matrices of a turn by an angle in the plane (4,k) for spins (j1, j2), and the one particle vectors exp(-y.p)"""
    def spin(j2):                                             # j2 = 2j; J_1 real symmetric, in a basis of weights
        d = j2 + 1
        J = [[0.0] * d for _ in range(d)]
        for i in range(d - 1):
            m = j2 / 2 - 1 - i
            J[i][i + 1] = J[i + 1][i] = 0.5 * math.sqrt((j2 / 2 - m) * (j2 / 2 + m + 1))
        return J

    def expi(J, t):                                           # exp(i t J) through cos and sin series with squaring
        d, k = len(J), 12
        s = t / 2 ** k
        R = [[complex(i == j) for j in range(d)] for i in range(d)]
        term = [r[:] for r in R]
        for n in range(1, 10):
            term = [[x * 1j * s / n for x in r] for r in mul(term, J)]
            R = add(R, term)
        for _ in range(k):
            R = mul(R, R)
        return R
    for a, b in itertools.product(range(5), repeat=2):
        for sg in (1, -1):                                    # self-dual and anti-self-dual parts turn by half the angle each, in opposite senses
            x, y = expi(spin(a), math.pi * 2 * 1), expi(spin(b), sg * math.pi * 2)
            D = [[p * q for p in r for q in s] for r in x for s in y]
            err = max(abs(D[i][j] - (i == j) * (-1) ** (a + b)) for i in range(len(D)) for j in range(len(D)))
            ok(err < 1e-7, "a full turn is (-1)^(2 j1 + 2 j2)")
    # exp(-theta K) maps exp(-E y4 + i k y) to the vector of the turned point: derivative of the boost p -> p(beta) at beta = i theta
    rng = random.Random(3)
    for _ in range(60):
        m, k, y4, y1 = rng.uniform(0.1, 2), rng.uniform(-2, 2), rng.uniform(0.5, 2), rng.uniform(-1, 1)
        E, th = math.sqrt(m * m + k * k), rng.uniform(-0.3, 0.3)
        Eb, kb = E * math.cos(th) + 1j * k * math.sin(th), k * math.cos(th) + 1j * E * math.sin(th)     # boost by an imaginary parameter
        z4, z1 = y4 * math.cos(th) + y1 * math.sin(th), y1 * math.cos(th) - y4 * math.sin(th)
        ok(abs((-Eb * y4 + 1j * kb * y1) - (-E * (y4 * math.cos(th) + y1 * math.sin(th)) + 1j * k * (y1 * math.cos(th) - y4 * math.sin(th)))) < 1e-12
           and abs(z4 ** 2 + z1 ** 2 - y4 ** 2 - y1 ** 2) < 1e-12, "a boost with an imaginary parameter turns the point")


# ---------------------------------------------------------------- averages and clustering
def test_averages():
    rng = random.Random(4)
    rho = 1
    for _ in range(400):
        R = Fr(rng.randint(5, 60))
        def pt():
            return [Fr(rng.randint(-10, 10), 20) for _ in range(4)]
        a, b = pt(), pt()                                     # |components| <= 1/2, so both lie in a ball of radius one
        x = [Fr(rng.randint(0, 100), 100) * R, 3 * R + Fr(rng.randint(0, 100), 100) * R, Fr(rng.randint(0, 100), 100) * R, Fr(rng.randint(0, 100), 100) * R]
        d = [p + q - s for p, q, s in zip(b, x, a)]
        ok(d[1] ** 2 + d[2] ** 2 + d[3] ** 2 > d[0] ** 2, "the translates are spacelike")
        ok(d[1] - abs(d[0]) >= 2 * R - 2 * rho, "distance to the light cone")
    sinc = lambda u: 1.0 if u == 0 else math.sin(u) / u
    for _ in range(200):
        p = [rng.choice((0.0, rng.uniform(-2, 2))) for _ in range(4)]
        for R in (10.0, 1e3, 1e5):
            m = 1.0
            for c in p:
                m *= abs(sinc(c * R / 2))
            big = max(abs(c) for c in p)
            ok(m <= 1 and (big == 0 and m == 1 or big > 0 and m <= 2 / (R * big) + 1e-15), "the multiplier")


def test_orbits():
    """the momentum in space moves in all directions under the Lorentz algebra, for each p != 0 in the closed cone; not for spacelike p with E = 0"""
    rng = random.Random(5)
    for _ in range(200):
        k = [Fr(rng.randint(-5, 5)) for _ in range(3)]
        E = sum(abs(x) for x in k) + rng.randint(0, 3)        # at least |k|
        if rng.random() < 0.3:                                # light-like: Pythagorean quadruples
            a, b, c = (rng.randint(-3, 3) for _ in range(3))
            k = [Fr(2 * a * c), Fr(2 * b * c), Fr(a * a + b * b - c * c)]
            E = Fr(a * a + b * b + c * c)
            ok(E ** 2 == dot(k, k), "light-like")
        rows = [[E if i == j else Fr(0) for j in range(3)] for i in range(3)]
        rows += [[Fr(0), -k[2], k[1]], [k[2], Fr(0), -k[0]], [-k[1], k[0], Fr(0)]]
        ok(rank(rows) == (3 if E != 0 else 0), "submersion")
        ok(rank(rows[3:]) == (2 if any(k) else 0), "rotations alone are not enough")
        if any(k):                                             # E = 0 is excluded by the spectral condition
            ok(rank([[Fr(0)] * 3] * 3 + rows[3:]) == 2, "no submersion for a spacelike momentum with E = 0")


# ---------------------------------------------------------------- Theorem 4
def test_chiral():
    """the four matrices t^nu = gamma_nu C^-1 between the two chiralities are linearly independent, exact"""
    Z, O, I = (0, 0), (1, 0), (0, 1)
    cm = lambda a, b: (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    ca = lambda a, b: (a[0] + b[0], a[1] + b[1])
    ng = lambda a: (-a[0], -a[1])

    def mm(A, B):
        out = []
        for r in A:
            row = []
            for c in zip(*B):
                s = Z
                for x, y in zip(r, c):
                    s = ca(s, cm(x, y))
                row.append(s)
            out.append(row)
        return out
    pauli = [[[Z, O], [O, Z]], [[Z, ng(I)], [I, Z]], [[O, Z], [Z, ng(O)]]]
    g = []
    for p in pauli:
        g.append([[Z, Z] + [cm(ng(I), x) for x in r] for r in p] + [[cm(I, x) for x in r] + [Z, Z] for r in p])
    g.append([[Z, Z, O, Z], [Z, Z, Z, O], [O, Z, Z, Z], [Z, O, Z, Z]])
    one = [[O if i == j else Z for j in range(4)] for i in range(4)]
    for a, b in itertools.product(range(4), repeat=2):
        s = [[ca(x, y) for x, y in zip(p, q)] for p, q in zip(mm(g[a], g[b]), mm(g[b], g[a]))]
        ok(s == [[((2, 0) if a == b else Z) if i == j else Z for j in range(4)] for i in range(4)], "Clifford relations")
    cands = [mm(g[1], g[3]), mm(g[0], g[2])]                  # C with C g C^-1 = -g^T
    tp = lambda A: [list(c) for c in zip(*A)]
    good = [C for C in cands if all(mm(tp(g[m]), C) == [[ng(x) for x in r] for r in mm(C, g[m])] for m in range(4))]
    ok(len(good) == 1, "charge matrix")
    C = good[0]
    sq = mm(C, C)
    ok(sq in (one, [[ng(x) for x in r] for r in one]), "C^2 is a sign, so C^-1 is C up to a sign")
    for rows, cols in (((0, 1), (2, 3)), ((2, 3), (0, 1))):
        t = [mm(g[n], C) for n in range(4)]
        flat = [[t[n][i][j] for i in range(4) for j in range(4)] for n in range(4)]
        real = [[Fr(x[0]) for x in r] + [Fr(x[1]) for x in r] for r in flat] + [[Fr(-x[1]) for x in r] + [Fr(x[0]) for x in r] for r in flat]
        ok(rank(real) == 8, "four independent matrices over the complex numbers")
        block = [[t[n][i][j] for i in rows for j in range(4) if any(t[k][i][j] != Z for k in range(4))] for n in range(4)]
        real = [[Fr(x[0]) for x in r] + [Fr(x[1]) for x in r] for r in block] + [[Fr(-x[1]) for x in r] + [Fr(x[0]) for x in r] for r in block]
        ok(len(block[0]) == 4 and rank(real) == 8, "also on one chirality")


def basis(rng, n):
    """a rational orthogonal matrix, product of two reflections; its columns are an orthonormal basis"""
    M = [[Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for _ in range(2):
        v = [Fr(rng.randint(-2, 2)) for _ in range(n)]
        if not any(v):
            v[0] = Fr(1)
        s = dot(v, v)
        M = mul(M, [[Fr(int(i == j)) - 2 * v[i] * v[j] / s for j in range(n)] for i in range(n)])
    return M


def test_variance():
    """(14) in a model with several sectors: H with one ground state in each, Omega a sum over the sectors, O and O' block diagonal"""
    rng = random.Random(6)
    strict = 0
    for w in ((Fr(3, 5), Fr(4, 5)), (Fr(2, 7), Fr(3, 7), Fr(6, 7)), (Fr(1),)):
        for _ in range(10):
            n, parts = 3, []
            for x in w:                                        # exp(-H) = sum r_i v_i v_i^T with r_0 = 1 > r_i > 0
                B = basis(rng, n)
                r = [Fr(1)] + [Fr(rng.randint(1, 8), 10) for _ in range(n - 1)]
                O, P = ([[Fr(rng.randint(-3, 3)) for _ in range(n)] for _ in range(n)] for _ in range(2))
                v0 = [B[i][0] for i in range(n)]
                Y = app(tr(O), app(P, v0))                     # O* O' Omega_lambda
                parts.append((x * x, dot(app(O, v0), app(P, v0)), [dot([B[i][k] for i in range(n)], Y) for k in range(n)], r))
            mean = sum(p * f for p, f, _, _ in parts)
            second = sum(p * f * f for p, f, _, _ in parts)
            ok(all(f == c[0] for _, f, c, _ in parts), "E Y is the function of the sector")
            last = None
            for T in (0, 1, 2, 5, 40):
                norm = sum(p * sum((r[k] ** T * c[k]) ** 2 for k in range(n)) for p, _, c, r in parts)
                ok(second <= norm and second - mean ** 2 <= norm - mean ** 2, "(14)")
                ok(last is None or norm <= last, "decreasing in T")
                last = norm
            ok(last - second <= Fr(1, 10 ** 4), "the bound is sharp for T to infinity")
            strict += len(w) > 1 and second > mean ** 2
    ok(strict >= 15, "the variance is not zero in a mixture in general")


def test_locality():
    """(9): operators at two of three sites, E on the span of e_l x e_l x e_l; the operators do not preserve the sectors"""
    rng = random.Random(8)
    same = two = mixed = 0
    for n in (2, 3):
        dims = range(n)
        for _ in range(25):
            A, B = ([[Fr(rng.randint(-3, 3)) for _ in dims] for _ in dims] for _ in range(2))
            AB = mul(A, B)
            d = lambda i, j: Fr(int(i == j))
            # matrix elements between e_l x e_l x e_l and e_m x e_m x e_m
            ea = [[A[l][m] * d(l, m) * d(l, m) for m in dims] for l in dims]
            eb = [[d(l, m) * B[l][m] * d(l, m) for m in dims] for l in dims]
            eab = [[sum(A[l][k] * d(l, p) * d(l, q) * d(k, m) * B[p][m] * d(q, m) for k in dims for p in dims for q in dims) for m in dims] for l in dims]
            ok(eab == mul(ea, eb) == mul(eb, ea), "(9) for operators at different sites")
            same += [[AB[l][m] * d(l, m) for m in dims] for l in dims] != mul(ea, eb)
            two += [[A[l][m] * B[l][m] for m in dims] for l in dims] != mul(ea, eb)     # two sites only: nothing is left between them
            mixed += any(A[l][m] for l in dims for m in dims if l != m)
    ok(same >= 40, "it fails for two operators at one site")
    ok(two >= 40, "it fails without a third site")
    ok(mixed >= 45, "the operators do not preserve the sectors")


# ---------------------------------------------------------------- Theorem 5
def test_kernels():
    """planted null space N0' in the forms of a sector; rank near the limit; a control with a large change"""
    rng = random.Random(7)
    dropped = 0
    for _ in range(80):
        n, k = 5, rng.randint(1, 3)
        N = [[Fr(rng.randint(-2, 2)) for _ in range(n)] for _ in range(k)]
        if rank(N) < k:
            continue
        # rows orthogonal to N: project integer vectors
        def project(v, basis_):
            for b in basis_:
                f = dot(v, b) / dot(b, b)
                v = [x - f * y for x, y in zip(v, b)]
            return v
        orth = []
        for v in N:
            orth.append(project(v, orth))
        rows = [project([Fr(rng.randint(-3, 3)) for _ in range(n)], orth) for _ in range(6)]
        if rank(rows) < n - k:
            continue
        G = mul(tr(rows), rows)
        ok(n - rank(G) == k and all(not any(app(G, v)) for v in N), "the planted space is the kernel")
        # forms near G whose kernel contains a space of dimension k near N: N moved by a matrix near one
        S = [[Fr(int(i == j)) + Fr(rng.randint(-1, 1), 1000) for j in range(n)] for i in range(n)]
        near = mul(rows, S)
        Gq = mul(tr(near), near)
        ok(n - rank(Gq) == k, "the kernel has exactly this dimension")
        extra = [[Fr(rng.randint(0, 1), 10 ** 6) if i == j else Fr(0) for j in range(n)] for i in range(n)]
        ok(rank(add(Gq, extra)) >= rank(G), "the rank does not drop near the limit")
        cut = [[Fr(0)] * n] * (len(rows) - 1) + [rows[0]]      # far from G
        dropped += rank(mul(tr(cut), cut)) < rank(G)
    ok(dropped >= 20, "far from the limit it can drop")


if __name__ == "__main__":
    for t in (test_commutant, test_turn, test_averages, test_orbits, test_chiral, test_variance, test_locality, test_kernels):
        c, s = COUNT[0], time.time()
        t()
        print(f"{t.__name__[5:]:12s}{COUNT[0] - c:8d} comparisons {time.time() - s:6.1f} s")
    print("PASS", COUNT[0])
