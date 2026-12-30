"""Finite checks for README.md. Usage: python3 -I -B check_contact_is_lower.py (needs NumPy, a few seconds).

A  ordered and ordinary words of anticommuting letters (exact)
B  the first case, weight 7: contraction on SU(2) links, its value at identity, first readings, symmetries
C  the choice of the lower terms along the flow, in an exact rational model
D  the exponents (exact)
"""
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS"):
    os.environ.setdefault(k, "2")
from fractions import Fraction as Q
from itertools import product
import random
import numpy as np

count = {}


def ok(part, cond, msg):
    if not cond:
        raise SystemExit(f"FAILED {part}: {msg}")
    count[part] = count.get(part, 0) + 1


# --- A. letters x_i, contact J (antisymmetric). A word is a tuple of indices, a polynomial a dict {sorted tuple: number}.
def sort_word(w):
    w, s = list(w), 1
    for i in range(len(w)):
        for j in range(len(w) - 1 - i):
            if w[j] > w[j + 1]:
                w[j], w[j + 1], s = w[j + 1], w[j], -s
    return (0, ()) if len(set(w)) < len(w) else (s, tuple(w))


def matchings(w, J, sign):
    """Sum over all partial matchings of the letters of w: {rest: product of sign*J with the permutation sign}."""
    out = {}

    def rec(done, rest, c):
        if not rest:
            out[done] = out.get(done, 0) + c
            return
        a, tail = rest[0], rest[1:]
        rec(done + (a,), tail, c)
        for k, b in enumerate(tail):
            rec(done, tail[:k] + tail[k + 1:], c * (-1) ** k * sign * J[a][b])
    rec((), tuple(w), Q(1))
    return out


def apply(poly, J, sign):
    out = {}
    for w, c in poly.items():
        for r, d in matchings(w, J, sign).items():
            s, r = sort_word(r)
            if s:
                out[r] = out.get(r, 0) + s * c * d
    return {w: c for w, c in out.items() if c}


def part_a():
    rng = random.Random(1)
    for k in range(1, 9):
        for _ in range(6):
            J = [[Q(0)] * k for _ in range(k)]
            for i in range(k):
                for j in range(i):
                    J[i][j] = Q(rng.randint(-5, 5), rng.randint(1, 4))
                    J[j][i] = -J[i][j]
            w = {tuple(range(k)): Q(1)}
            ordered = apply(w, J, -1)
            ok("A", apply(ordered, J, 1) == w, "the two exponentials are not inverse")
            if k > 1:                                          # ordinary letters anticommute, so the expansion must change sign
                i = rng.randrange(k - 1)
                t = list(range(k))
                t[i], t[i + 1] = t[i + 1], t[i]
                Jt = [[J[t[x]][t[y]] for y in range(k)] for x in range(k)]
                swapped = {}
                for r, c in matchings(tuple(range(k)), Jt, 1).items():
                    sg, r = sort_word([t[x] for x in r])
                    swapped[r] = swapped.get(r, 0) + sg * c
                full = apply(w, J, 1)
                ok("A", all(swapped.get(r, 0) == -full.get(r, 0) for r in set(swapped) | set(full)), "exchange of two neighbours")
            ok("A", ordered[tuple(range(k))] == 1 and all((k - len(r)) % 2 == 0 for r in ordered), "slots do not drop by two")
            # iteration P -> P - A(P): it stops, since A lowers the number of slots
            P, n = dict(w), 0
            rest = {r: c for r, c in apply(w, J, 1).items() if r != tuple(range(k))}
            while rest:
                n += 1
                for r, c in rest.items():
                    P[r] = P.get(r, 0) - c
                full = apply(P, J, 1)
                rest = {r: c - w.get(r, 0) for r, c in full.items() if c != w.get(r, 0)}
            ok("A", n <= k // 2, "too many iterations")
            ok("A", {r: c for r, c in P.items() if c} == ordered, "iteration gives another polynomial")


# --- B. SU(2) as unit quaternions, links from a potential on R^4 or random.
SIG = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def expsu(v):
    n = np.linalg.norm(v)
    return np.eye(2) * np.cos(n / 2) - 1j * np.einsum("i,ijk", v, SIG) * (np.sin(n / 2) / (n / 2) / 2 if n > 1e-300 else .5)


def adj(u):
    return np.array([[.5 * np.trace(SIG[a] @ u @ SIG[b] @ u.conj().T).real for b in range(3)] for a in range(3)])


class Links:
    def __init__(self, f):
        self.f, self.c = f, {}

    def __call__(self, x, mu):
        key = (x, mu)
        if key not in self.c:
            self.c[key] = self.f(x, mu)
        return self.c[key]

    def step(self, x, mu, e):
        y = tuple(x[i] + (e if i == mu else 0) for i in range(4))
        return (self(x, mu), y) if e > 0 else (self(y, mu).conj().T, y)

    def path(self, x, steps):
        u = np.eye(2)
        for mu, e in steps:
            v, x = self.step(x, mu, e)
            u = u @ v
        return u, x


O = (0, 0, 0, 0)


def slot(U, dirs):
    """Row of nabla_{dirs} at the origin: list of (end point, 3x3 matrix)."""
    out = []
    for es in product((1, -1), repeat=len(dirs)):
        u, y = U.path(O, list(zip(dirs, es)))
        out.append((y, np.prod(es) / 2 ** len(dirs) * adj(u)))
    return out


def contraction(U, d1, d2):
    """Colour part of the fine contact of (nabla_d1 X)_a (nabla_d2 X)_a: only equal end points."""
    return sum(np.trace(m @ n.T) for y, m in slot(U, d1) for z, n in slot(U, d2) if y == z)


def clover(U, m, n):
    F = np.zeros((2, 2), complex)
    for e, g in product((1, -1), repeat=2):
        p, _ = U.path(O, [(m, e), (n, g), (m, -e), (n, -g)])
        F += e * g * (p - p.conj().T) / 8
    return np.array([(1j * np.trace(F @ s)).real for s in SIG])   # F = v.(-i sigma/2)


def potential(rng, deg=2):
    c = [(tuple(p), rng.normal(size=(4, 3))) for p in product(range(deg + 1), repeat=4) if 1 <= sum(p) <= deg]
    nodes, wt = np.polynomial.legendre.leggauss(4)

    def link(eps):
        def f(x, mu):
            v = np.zeros(3)
            for t, w in zip(nodes, wt):
                z = np.array(x, float)
                z[mu] += (t + 1) / 2
                v += w / 2 * sum(eps ** (sum(p) + 1) * np.prod(z ** np.array(p)) * a[mu] for p, a in c)
            return expsu(v)
        return Links(f)
    curl = lambda m, n: sum(a[n] * p[m] - a[m] * p[n] for p, a in c if sum(p) == 1)
    return link, curl


def random_links(rng):
    return Links(lambda x, mu: expsu(rng.normal(size=3) * 2))


def part_b():
    rng = np.random.default_rng(3)
    m, n = 0, 2
    for _ in range(8):
        U = random_links(rng)
        J = contraction(U, (m, n), (n, m))
        loops = [adj(U.path(O, [(m, e), (n, g), (m, -e), (n, -g)])[0]).trace() for e, g in product((1, -1), repeat=2)]
        ok("B", abs(J - sum(loops) / 16) < 1e-12, "contraction is not the mean of the four loops")
        sym = sum(contraction(U, a, b) for a in ((m, n), (n, m)) for b in ((m, n), (n, m))) / 4
        ok("B", abs(sym - sum(6 + 2 * t for t in loops) / 64) < 1e-12, "symmetrized form")
        g = {}
        gauge = lambda x: g.setdefault(x, expsu(rng.normal(size=3) * 3))
        V = Links(lambda x, mu: gauge(x) @ U(x, mu) @ gauge(tuple(x[i] + (i == mu) for i in range(4))).conj().T)
        ok("B", abs(contraction(V, (m, n), (n, m)) - J) < 1e-12, "gauge invariance")
        W = Links(lambda x, mu: U(tuple(-x[i] - (i == mu) for i in range(4)), mu).conj().T)
        ok("B", abs(contraction(W, (m, n), (n, m)) - J) < 1e-12, "inversion about the root")
        for a, b in (((m,), (n,)), ((m, n), (m,)), ((m, m, n), (n, m)), ((), (m, n))):
            ok("B", abs(contraction(U, a, b)) < 1e-14, "end points of different parity or place must not meet")
        for a, b in (((), ()), ((m,), (m,)), ((), (m, m))):
            one = contraction(Links(lambda x, mu: np.eye(2)), a, b)
            ok("B", abs(contraction(U, a, b) - one) < 1e-12, "weight at most five: the contact is a number")
    # readings on smooth potentials: value 3/4, then -F^2/4 in weight four, nothing in weight five, rest of weight six
    for _ in range(4):
        link, curl = potential(rng)
        F2 = curl(m, n) @ curl(m, n)
        r = []
        for eps in (.08, .04, .02):
            U = link(eps)
            J = contraction(U, (m, n), (n, m))
            r.append(abs(J - .75 + eps ** 4 * F2 / 4))
            c = clover(U, m, n)
            r.append(abs(J - .75 + c @ c / 4))
        ok("B", all(abs(np.log2(r[i] / r[i + 2]) - 6) < .5 for i in range(4)), f"order of the rest {r}")
    # a field with vanishing clover: the rest is not zero as a function, so smallness can only come from the flow
    th = 1.0
    U = Links(lambda x, mu: expsu(np.array([0, 0, th * (-1) ** (x[m]) * (.5)]) if mu == n else np.zeros(3)))
    c = clover(U, m, n)
    ok("B", np.linalg.norm(c) < 1e-14, "clover of the alternating field")
    ok("B", abs(contraction(U, (m, n), (n, m)) - .75) > .05, "contraction of the alternating field")


# --- C. arrays (v, q): v the coordinates of the lift D[v], q an array with zero readings.
def mat(rows):
    return [list(r) for r in rows]


def mul(A, B):
    return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def add(A, B, s=1):
    return [[a + s * b for a, b in zip(r, t)] for r, t in zip(A, B)]


def inv(A):
    n = len(A)
    M = [list(r) + [Q(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        p = next(k for k in range(i, n) if M[k][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for k in range(n):
            if k != i and M[k][i]:
                M[k] = [x - M[k][i] * y for x, y in zip(M[k], M[i])]
    return [r[n:] for r in M]


def norm(A):
    return max(sum(abs(x) for x in r) for r in A)


def part_c():
    rng = random.Random(7)
    L, weights, top = 27, (3, 4, 5, 6, 7), 7
    nv, nq, hh = len(weights), 3, Q(1, 40)          # hh stands for h_N^-2
    small = lambda size: Q(rng.randint(-100, 100), 100) * size
    for N in (3, 5, 7):
        steps = []
        for _ in range(N):
            # (5): L^4 M = L^(4-w)(H + O(L^-9/10)) by columns; (3): zero readings gain L^(4-top-1), L^4 children included
            M = mat([[(Q(1) + abs(small(Q(1, 20))) if i == j else Q(0)) * Q(L) ** (4 - weights[j])
                      + (small(Q(1, 20)) * Q(L) ** (4 - weights[j]) if weights[i] <= weights[j] else 0)
                      for j in range(nv)] for i in range(nv)])
            Z = mat([[small(Q(1, 2)) * Q(L) ** (3 - top) for _ in range(nq)] for _ in range(nv)])
            E = mat([[small(Q(1, 2)) * Q(L) ** (3 - top) for _ in range(nq)] for _ in range(nq)])
            steps.append((M, Z, E))
        # contact array of a coefficient vector: any small bounded linear map
        Av = mat([[small(hh) for _ in range(nv)] for _ in range(nv)])
        Aq = mat([[small(hh) for _ in range(nv)] for _ in range(nq)])
        one = mat([[Q(int(i == j)) for j in range(nv)] for i in range(nv)])
        # b(c) = sum_i Linv(N,i) z_i, matrices acting on c
        b, Qs, Li = Av, Aq, one
        for M, Z, E in reversed(steps):                       # steps[s] goes from level s+1 to s
            Li = mul(Li, inv(M))
            b = add(b, mul(Li, mul(Z, Qs)))
            Qs = mul(E, Qs)
        ok("C", norm(b) <= 10 * hh, "b is not of the size of the contact")
        cp = inv(add(one, b))                                 # c' = (1+b)^-1 c0
        it = one
        for _ in range(12):
            it = add(one, mul(b, it), -1)
        ok("C", norm(add(it, cp, -1)) <= (10 * hh) ** 12, "iteration does not give c'")
        # ordinary field of c' minus ordered field of c0
        v, q = add(add(cp, mul(Av, cp)), one, -1), mul(Aq, cp)
        size = [(norm(v), norm(q))]
        for M, Z, E in reversed(steps):
            v, q = add(mul(M, v), mul(Z, q)), mul(E, q)
            size.append((norm(v), norm(q)))
        ok("C", all(x == 0 for r in v for x in r), "readings at the reference level")
        unit = norm(Aq) * norm(cp)
        for k, (x, y) in enumerate(size):                     # k = N - s; one power per level, and v_s is smaller by 1/L
            unit_k = unit * (Q(3, 2) * Q(L) ** (3 - top)) ** k
            ok("C", y <= unit_k, "Q_s does not gain one power per level")
            ok("C", x <= Q(4, L) * unit_k, "v_s is too large")
        # without the later terms (only the readings at the start removed) the lowest weight grows back
        c1 = inv(add(one, Av))
        v, q = add(add(c1, mul(Av, c1)), one, -1), mul(Aq, c1)
        ok("C", norm(v) == 0, "start")
        for M, Z, E in reversed(steps):
            v, q = add(mul(M, v), mul(Z, q)), mul(E, q)
        if N > 3:
            ok("C", norm(v) > Q(L) ** (4 - top) ** 1 * Q(L) ** ((4 - top) * (N - 1)), "one subtraction at the start should not suffice")


# --- D. exponents of M_{0,N} = a_0/a_N at s = N - x(N - r), 0 <= x <= 1, M_{0,s} = M_{0,N}^y, M_{s,N} = M_{0,N}^(1-y)
def part_d():
    for tw in range(6, 41):
        w = Q(tw, 2)
        w0 = 3 if tw % 2 == 0 else Q(7, 2)
        if w < w0:
            continue
        ok("D", max(w + 1, w0) == w + 1, "zero readings gain one power")
        gain = Q(3, 20)
        for eps in (Q(1, 200), Q(1, 100), Q(1, 40), Q(1, 20)):
            for sig in (Q(0), eps, Q(1, 20), Q(1, 10)):
                if sig + 2 * eps > gain:
                    continue
                for y in (Q(k, 20) for k in range(21)):
                    lhs = (w - 4 + sig) + eps * y + (4 - w - gain) * (1 - y)
                    ok("D", lhs <= (w - 4 + sig + 2 * eps) * y - eps, "bound (9)")
            ok("D", (w - 4 + eps) + (4 - w - gain) < 0, "sum over levels in (6)")
        # Proposition 4: exponent w - p - 4 + (3 + p) eps, forcing and return to ordinary polynomials in each degree
        for pI in range(2, 14):
            eps = Q(1, 10) / (4 + pI)
            e = 3 * eps
            for deg in range(1, pI):
                solved = e + eps / 2
                ok("D", solved <= Q(1, 10), "loss allowed by Products section 3")
                ok("D", solved + 2 * (eps / 4) <= gain, "condition of (9)")
                e = solved + 2 * (eps / 4)
                ok("D", e == (3 + deg) * eps, "exponent of degree p")
        for wp2 in range(6, tw + 1):
            for al in range(0, (tw - wp2) // 2 + 1):
                if (tw - wp2) % 2 == 0:
                    ok("D", wp2 + 2 * al <= tw, "ren_dim")
    # allowed losses in Limits section 3: 3 eps <= delta = 1/(40 p)
    for p in range(1, 7):
        for D2 in range(6, 30):
            dl, Dl = Q(1, 40 * p), Q(D2, 2)
            ok("D", Dl - 4 + 3 * (dl / 3) <= max(Dl - 4, 0) + 2 * dl, "single label in (3) of Limits")


for f in (part_a, part_b, part_c, part_d):
    f()
print("passed", sum(count.values()), count)
