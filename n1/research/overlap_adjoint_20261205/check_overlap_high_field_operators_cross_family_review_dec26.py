"""Finite checks for the review of PR 969. Models and exponents only; no interacting estimate is tested."""
import itertools, math, random, time
from fractions import Fraction as Fr

COUNT = [0]


def ok(c, what):
    if not c:
        raise AssertionError(what)
    COUNT[0] += 1


# ------------------------------------------------- the recursion for labels in different cells, in logarithms
def ladd(a, b):
    if min(a, b) == -math.inf:
        return max(a, b)
    return max(a, b) + math.log1p(math.exp(-abs(a - b)))


def run(q, W, p, A, ks, c=0.05, grow=0.1, power=3, cover=0.95):
    """m[l] = log m_l; returns the stop and the logarithms of the quantities that the proof bounds"""
    m = [0.0]
    for k in ks:
        m.append(m[-1] + k * math.log(3))
    N = len(m) - 1
    s0 = next(l for l in range(q, N + 1) if m[l] >= power * m[q])
    lu = -A * m[s0]
    lC = lambda l: math.log(2) + grow * math.log(1 + max(m[l], 1.0))
    g = lambda l: lu + (W + 0.05 - p) * m[max(l, s0)] + lC(l)
    h, vol, small, top, stages = -math.inf, -math.inf, -math.inf, -math.inf, 0
    for l in range(N - 1, q - 1, -1):
        L = m[l + 1] - m[l]
        both = ladd(g(l + 1), h)
        small = max(small, 3 * lC(l) + both)
        new = ladd(lC(l) + 9 / 8 * L + h, 3 * lC(l) + 2 * both)
        if l >= s0:                                            # the cover pays the change of the radii for k = 2 labels
            new += 2 * p * (m[l + 1] - m[s0]) - 4 * c * math.exp(min(cover * m[l] - m[q], 500))
        h = new
        vol = ladd(vol, 4 * (m[l] - m[q]) + h)
        top = max(top, h)
        stages += 1
    return s0, m[s0] / max(m[q], 1e-9), small, top - lu + 6 * m[s0], vol


def test_recursion():
    seen_bad = 0
    for W, q in itertools.product((0, 2, 6), (3, 6, 10, 15)):
        for ks in ([3] * 80, [3 + i // 12 for i in range(80)], [4] * 10 + [6] * 60):
            for A in (12, 20):
                s0, rat, small, top, vol = run(q, W, W + 3.5, A, ks)
                ok(3 <= rat <= 3 + max(ks[q:s0]) / sum(ks[:q]) + 1e-9, "the stop is a power of m_q with an exponent near three")
                ok(small <= math.log(.5), "smallness of the nonlinear term")
                ok(top <= 0, "h + w <= u m^-6")
                ok(vol <= 0, "sum of the scalars against the volume at q")
            # controls: too large radii for the singletons, or no choice of u
            bad = run(q, W, W - 1.0, 0, ks)
            seen_bad += bad[2] > math.log(.5) or bad[3] > 0 or bad[4] > 0
    ok(seen_bad == 36, "without the small radii the bounds fail in the model")


def test_exponents():
    for t in range(3, 200):                                    # m_l >= m_q^3
        ok(Fr(19, 20) - Fr(1, t) >= Fr(37, 60) > Fr(3, 5), "gain of the cover above the stop")
    for n in range(1, 9):
        ok((2 * 3 ** n * 16) % 32 == 0 and Fr(16 ** 4) == Fr(2 ** 16), "cells of side 16 a_q")
        side = 32 * 3 ** n                                     # sites of the period, cells of 16 sites
        ok(side % 16 == 0 and (side // 16) % 2 == 0 and Fr(side ** 4, (side // 16) ** 4) == 16 ** 4, "even number of cells")
    for x100 in range(100, 40000, 100):                        # beta t^3, beta t^4, t^2 against x with S = exp((log log x)^2) and the delayed constants
        lx = float(x100)                                       # log x
        S, C = math.log(lx) ** 2, 0.1 * math.log(1 + math.log(lx))
        for e, s in ((-0.5, 3), (-1, 4), (-1, 2)):
            v = C + e * lx + s * S
            ok(v <= lx, "the masked terms cost less than x per site")
            if lx > 1000:
                ok(v < 0, "and they tend to zero")


def test_lower_bound():
    """the constant of (10) of Reflection summed over the levels, per site of level q"""
    for ks in ([1] * 60, [1 + i // 10 for i in range(60)], [3] * 60):
        m = [0]
        for k in ks:
            m.append(m[-1] + k)
        for q in range(1, 60):
            x = lambda i: 10 + 0.37 * math.log(3) * m[i]
            s = sum((1 + math.log(1 + math.log(x(i + 1)))) * (1 + math.log(x(i + 1))) * 3.0 ** (-4 * (m[q] - m[i])) for i in range(q))
            ok(s <= 0.1 * (1 + x(q)), "the loss is small against 1 + x_q")


# ------------------------------------------------- the graph: singular values and trace norm
def test_graph():
    rng = random.Random(2)
    for _ in range(300):
        s = [rng.uniform(0, 4) for _ in range(rng.randint(1, 5))]
        top = math.prod((x + math.sqrt(x * x + 4)) / 2 for x in s)
        ok(top <= math.exp(sum(s) / 2) * (1 + 1e-12), "norm of the exterior power of 1 + C with C^2 = 0")
    for _ in range(300):                                       # 2 x 2 blocks: trace norm against the sum of the entries, exact squares
        a, b, c, d = (Fr(rng.randint(-9, 9), 3) for _ in range(4))
        lhs2 = a * a + b * b + c * c + d * d + 2 * abs(a * d - b * c)
        ok(lhs2 <= (abs(a) + abs(b) + abs(c) + abs(d)) ** 2, "trace norm")


# ------------------------------------------------- the primitive in time
def test_primitive():
    """(12) of Higher energy for a general order r, tested on polynomials: delta = (eta P)^(r+2) - sum of the Leibniz terms"""
    def der(p, n):
        for _ in range(n):
            p = [i * c for i, c in enumerate(p)][1:]
        return p or [Fr(0)]
    ev = lambda p, t: sum(c * t ** i for i, c in enumerate(p))
    mulp = lambda p, q: [sum(p[i] * q[k - i] for i in range(len(p)) if 0 <= k - i < len(q)) for k in range(len(p) + len(q) - 1)]
    rng = random.Random(4)
    for r in range(2, 13):
        P = [Fr(0)] * (r + 1) + [Fr(1, math.factorial(r + 1))]  # t_+^(r+1)/(r+1)! for t > 0
        for _ in range(4):
            eta = [Fr(1)] + [Fr(0)] * (r + 2) + [Fr(rng.randint(-3, 3)) for _ in range(4)]         # flat at zero to a high order
            total = der(mulp(eta, P), r + 2)
            leib = [Fr(0)]
            for i in range(1, r + 3):
                t = [math.comb(r + 2, i) * c for c in mulp(der(eta, i), der(P, r + 2 - i))]
                leib = [(leib[k] if k < len(leib) else 0) + (t[k] if k < len(t) else 0) for k in range(max(len(leib), len(t)))]
            for x in (Fr(1, 3), Fr(1, 2), Fr(2)):
                ok(ev(total, x) == ev(leib, x), "no other term for t > 0")
            ok(ev(der(P, r + 1), Fr(0)) == 1 and all(ev(der(P, i), Fr(0)) == 0 for i in range(r + 1)), "the jump of the last derivative is one")


# ------------------------------------------------- blocks of the energy: from the sandwich to one domain
def test_blocks():
    for M, k in itertools.product(range(5), range(4)):
        N, p = k + M + 4, k + M + 2
        f = lambda m, n: (1 + m) ** k * (1 + m + n) ** M * (1 + abs(m - n)) ** -float(N) * (1 + n) ** -float(p)
        rows = max(sum(f(m, n) for n in range(300)) for m in range(0, 300, 7))
        cols = max(sum(f(m, n) for m in range(300)) for n in range(0, 300, 7))
        far = sum(f(290, n) for n in range(300))
        ok(rows < 2.0 ** (M + 2) * 4 and cols < 2.0 ** (M + 2) * 4 and far < 1, "test of Schur for the blocks")


# ------------------------------------------------- locality: one configuration for both orders
def test_locality():
    rng = random.Random(5)
    dot = lambda a, b: sum(x * y for x, y in zip(a, b))
    for _ in range(300):
        n = rng.randint(3, 6)
        j = rng.randint(0, n - 2)                              # exchange the points j and j + 1
        pts, x = [], Fr(0)
        for i in range(n):
            if i != j + 1:
                x += rng.randint(3, 8)
            pts.append([x, Fr(rng.randint(-2, 2), 10), Fr(rng.randint(-2, 2), 10)])
        pts[j + 1] = [pts[j][0], pts[j][1] + rng.randint(1, 3), pts[j][2]]
        other = pts[:j] + [pts[j + 1], pts[j]] + pts[j + 2:]
        d = Fr(1, 10)
        ok(all(dot([1, d, 0], [b - a for a, b in zip(u, v)]) > 0 for u, v in zip(pts, pts[1:])), "ordered after a small turn")
        ok(all(dot([1, -d, 0], [b - a for a, b in zip(u, v)]) > 0 for u, v in zip(other, other[1:])), "the other order after the opposite turn")
    # an imaginary boost along the spatial difference gives it a future imaginary part, and keeps the other gaps in the cone
    for _ in range(300):
        s = rng.uniform(.2, 3)
        gaps = [[rng.uniform(.5, 2), 0, 0, 0] for _ in range(3)]
        for g in gaps:
            v = [rng.uniform(-1, 1) for _ in range(3)]
            r = math.sqrt(dot(v, v))
            f = g[0] * rng.uniform(0, .9) / r
            g[1:] = [f * y for y in v]
        e = 1e-4                                               # (t, x) -> (t cos e + i x sin e, x cos e + i t sin e)
        im = (s * math.sin(e), 0.0)
        ok(im[0] > abs(im[1]), "the pair moves into the tube")
        for g in gaps:
            re = [rng.uniform(-3, 3) for _ in range(4)]
            t = g[0] * math.cos(e) + re[1] * math.sin(e)
            x = g[1] * math.cos(e) + re[0] * math.sin(e)
            ok(t > math.sqrt(x * x + g[2] ** 2 + g[3] ** 2), "the other gaps stay in the cone")


if __name__ == "__main__":
    for t in (test_recursion, test_exponents, test_lower_bound, test_graph, test_primitive, test_blocks, test_locality):
        c, s = COUNT[0], time.time()
        t()
        print(f"{t.__name__[5:]:14s}{COUNT[0] - c:7d} comparisons {time.time() - s:5.1f} s")
    print("PASS", COUNT[0])
