"""Free end columns of the m-fold centred average, built from the printed formulas (Bands (2), Ends (5)).

Checks the tile identity and the powers L^(-3/2-j), L^(5/2-j) of Kernels (3) on small periodic boxes.
NumPy only; shares no code with the project.  Finite volume, zero gauge field, width one and three.
"""
import itertools
import numpy as np

S = [np.array([[0, 1j], [1j, 0]]), np.array([[0, 1], [-1, 0]], complex),
     np.array([[1j, 0], [0, -1j]]), np.eye(2, dtype=complex)]
SHAPE = [[-1 if a == i else 1 for a in range(4)] for i in range(4)]
count = 0


def ok(condition, label):
    global count
    count += 1
    if not condition:
        raise AssertionError(label)


def box(M, q):
    s = np.sin(q / 2)
    zero = np.abs(s) < 1e-14
    return np.where(zero, 1.0, np.sin(M * q / 2) / np.where(zero, 1, M * s))


def graph(M, m, qs):
    out = [0.0] * 4
    for r in itertools.product(range(M), repeat=4):
        q = [(qs[i] + 2 * np.pi * r[i]) / M for i in range(4)]
        s = [np.sin(x) for x in q]
        k = -1 + sum(1 - np.cos(x) for x in q)
        w = np.sqrt(k * k + sum(x * x for x in s))
        g = 1.0
        for x in q:
            g = g * box(M, x) ** (2 * m)
        for i in range(4):
            out[i] = out[i] + g * s[i] / (w + k) / M
    return np.broadcast_arrays(*out)


def column(L, M, m, coarse, orders, tile=False):
    n = L * coarse
    p = (2 * np.pi * np.arange(n) + np.pi) / n              # antiperiodic, so zero never occurs
    p = (p + np.pi) % (2 * np.pi) - np.pi
    qs = [p.reshape(s) for s in SHAPE]
    vl = graph(M, m, qs)
    t = 1.0 / np.sqrt(L)
    for q in qs:
        t = t * box(L, q) ** m
    cells = [L, coarse] * 4
    out = [np.tile((t * t * x).reshape(cells).sum(axis=(0, 2, 4, 6)), (L,) * 4) for x in vl]
    if tile:                                                # Kernels (2)
        direct = graph(L * M, m, [L * q for q in qs])
        ok(max(np.abs(a - b).max() for a, b in zip(out, direct)) < 1e-10 * np.abs(direct[0]).max(), "(2)")
    n_out, n_in = sum(x * x for x in out), sum(x * x for x in vl)
    pc = (L * p + np.pi) % (2 * np.pi) - np.pi
    alias = np.abs(np.rint((L * p - pc) / (2 * np.pi)))
    ls = np.broadcast_arrays(*[alias.reshape(s) for s in SHAPE])
    bound = np.abs(t) * np.sqrt((1 + n_in) / (1 + n_out)) / np.sqrt(L) * (1 + np.maximum.reduce(ls))
    for a in ls:
        bound = bound * (1 + a) ** m

    def entry(w, a, b):
        return -1j * sum(S[i][a, b] * w[i] for i in range(4))

    result = []
    for j in orders:
        square = 0.0
        for a in range(4):
            left = [float(a == c) if a < 2 else entry(vl, a - 2, c) for c in range(2)]
            for b in range(4):
                right = [float(b == c) if b < 2 else np.conj(entry(out, b - 2, c)) for c in range(2)]
                f = t * (np.exp(1j * qs[0]) - 1) ** j * sum(left[c] * right[c] for c in range(2)) / (1 + n_out)
                square = square + np.abs(np.fft.ifftn(f)) ** 2
        k = np.sqrt(square) * n ** 4 / coarse ** 4 / L ** 2
        forward = k.reshape([coarse, L] * 4).sum(axis=(0, 2, 4, 6)).max()
        result.append((forward * L ** (1.5 + j), k.sum() * L ** (j - 2.5)))
    return bound.max(), result


print("  L  M  m   sup of (3)   forward*L^(3/2+j), reverse*L^(j-5/2)  for j = 0,1,2")
table = {}
for L, M, m in [(3, 1, 4), (9, 1, 4), (3, 3, 4), (9, 3, 4), (3, 1, 1), (9, 1, 1)]:
    sup, rows = column(L, M, m, 4, range(3), tile=(L * M <= 3))
    table[L, M, m] = sup, rows
    print("%3d%3d%3d   %8.3f    " % (L, M, m, sup) + "  ".join("%.3f %.3f" % r for r in rows))
for M in (1, 3):
    (s3, r3), (s9, r9) = table[3, M, 4], table[9, M, 4]
    ok(s9 < 1.05 * s3, "(3) bounded")
    for j in range(3):
        for side in range(2):
            ok(r9[j][side] < 1.05 * r3[j][side], "power at j = %d" % j)
ok(table[9, 1, 1][1][2][0] > 2.5 * table[3, 1, 1][1][2][0], "one average must fail at j = 2")

# Third difference, the last one used at D = 5.  The alias sum leaves a tail of order 1/L, so the
# scaled sums need not be flat.  They must approach a limit at that rate.
print("  L   forward*L^(9/2), reverse*L^(1/2)  at j = 3, m = 4, two coarse sites per side")
trend = {}
for L in (9, 13, 19):
    trend[L] = column(L, 1, 4, 2, [3])[1][0]
    print("%3d   %.4f %.4f" % ((L,) + trend[L]))
for side in range(2):
    a, b, c = (trend[L][side] for L in (9, 13, 19))
    slope = (c - a) / (1 / 9 - 1 / 19)
    limit = a + slope / 9
    ok(abs(limit - slope / 13 - b) < 0.01, "1/L approach")
    ok(limit < 1.1 * c, "limit")
print("%d finite checks pass" % count)
