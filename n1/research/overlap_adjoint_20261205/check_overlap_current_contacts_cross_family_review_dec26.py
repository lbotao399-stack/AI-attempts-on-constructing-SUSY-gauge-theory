"""Finite checks for the review of PR 966 (contacts of one current).  Exact fractions.

rebase    the triangular recursion of the proof, in Berezin integrals with a second-order row
weights   weights and parities of the contacts, and the lists without a mixed contact
tails     exponents of the Taylor remainder and of the residual with growing ratios
jets      change to one tangential and several normal positions, and the independence of the normal jets
It tests no interacting estimate.
"""
import itertools
import math
import random
import time
from fractions import Fraction as Fr

COUNT = 0


def ok(c, text):
    global COUNT
    COUNT += 1
    if not c:
        raise SystemExit("FAILED: " + text)


# ---------------------------------------------------------------- exterior algebra: sources first, then letters
NL = 6                                                         # letters


class Alg:
    def __init__(self, par):                                   # par: parities of the sources, the letters follow
        self.par = list(par) + [1] * NL
        self.ns = len(par)
        self.odd = sum(1 << i for i, p in enumerate(self.par) if p)
        self.cache = {}

    def sign(self, a, b):
        key = (a & self.odd, b & self.odd)
        if key not in self.cache:
            x, y, n = key[0] >> 1, key[1], 0
            while x:
                n += bin(x & y).count("1")
                x >>= 1
            self.cache[key] = -1 if n & 1 else 1
        return self.cache[key]

    def mul(self, p, q):
        out = {}
        for a, u in p.items():
            for b, v in q.items():
                if not a & b:
                    out[a | b] = out.get(a | b, 0) + self.sign(a, b) * u * v
        return {k: v for k, v in out.items() if v}

    def der(self, p, l):                                       # left derivative in the letter l
        bit, out = 1 << (self.ns + l), {}
        for a, u in p.items():
            if a & bit:
                n = bin(a & (bit - 1) & self.odd).count("1")
                out[a ^ bit] = -u if n & 1 else u
        return out

    def exp(self, p):
        out, t, k = {0: Fr(1)}, {0: Fr(1)}, 0
        while t:
            k += 1
            t = scale(Fr(1, k), self.mul(t, p))
            out = add(out, t)
        return out


def add(*ps):
    out = {}
    for p in ps:
        for k, v in p.items():
            out[k] = out.get(k, 0) + v
    return {k: v for k, v in out.items() if v}


def scale(c, p):
    return {k: c * v for k, v in p.items() if c * v}


def inverse(M):
    n = len(M)
    A = [list(r) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c]), None)
        if p is None:
            return None
        A[c], A[p] = A[p], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                A[r] = [x - A[r][c] * y for x, y in zip(A[r], A[c])]
    return [r[n:] for r in A]


def moments(M):
    """Gaussian mean values of the monomials in the letters by the rule <X_i G> = sum_j M_ij <d_j G>"""
    val = {0: Fr(1)}
    for a in range(1, 1 << NL):
        idx = [i for i in range(NL) if a >> i & 1]
        val[a] = Fr(0) if len(idx) % 2 else sum((-1) ** (k - 1) * M[idx[0]][idx[k]] * val[a & ~(1 << idx[0]) & ~(1 << idx[k])] for k in range(1, len(idx)))
    return val


def test_rebase():
    rng = random.Random(20261226)
    controls = [0, 0, 0]
    cases = skew = 0
    while cases < 50:
        m = 2 if cases < 20 else 3
        par = [1] + [rng.randint(0, 1) for _ in range(m)]      # source 0 is the current
        al = Alg(par)
        C = [[Fr(0)] * NL for _ in range(NL)]
        for i in range(NL):
            for j in range(i):
                C[i][j] = Fr(rng.randint(-2, 2))
                C[j][i] = -C[i][j]
        M = inverse(C)
        if M is None:
            continue
        cases += 1
        val = moments(M)
        letters = ((1 << NL) - 1) << al.ns
        mean = lambda p: add(*({a & ~letters: v * val[a >> al.ns]} for a, v in p.items()), {})

        def poly(parity, terms, top=3):                        # random polynomial in the letters
            out = {}
            for _ in range(terms):
                k = rng.choice([d for d in range(top + 1) if d % 2 == parity])
                a = sum(1 << (al.ns + i) for i in rng.sample(range(NL), k))
                out[a] = out.get(a, 0) + Fr(rng.choice((-2, -1, 1, 2)))
            return {k: v for k, v in out.items() if v}

        def src(A):
            return {sum(1 << i for i in A): Fr(1)}

        def block(A, terms=4):                                 # even element with the sources A
            return al.mul(src(A), poly(sum(par[i] for i in A) % 2, terms))

        CX = [{1 << (al.ns + j): C[l][j] for j in range(NL) if C[l][j]} for l in range(NL)]

        def row(A):
            """(insertion, operator): eta_A R with <eta_A R G> = <eta_A delta G>, delta of first and of second order"""
            q, l = sum(par[i] for i in A) % 2, rng.randrange(NL)
            P1, P2 = poly(1 - q, 3), poly(q, 4)
            pairs = [(rng.sample(range(NL), 2), Fr(rng.choice((-1, 1, 2)))) for _ in range(3)]
            R = add(al.mul(CX[l], P1), scale(-1, al.der(P1, l)))
            for (a, b), c in pairs:                            # c (d_a d_b - d_b d_a), skew
                for x, y, s in ((a, b, c), (b, a, -c)):
                    R = add(R, scale(s, al.mul(al.mul(CX[x], CX[y]), P2)), scale(-s * C[y][x], P2), scale(s, al.der(al.der(P2, x), y)))

            def delta(G):
                out = [al.mul(P1, al.der(G, l))] if q else [scale(-1, al.mul(P1, al.der(G, l)))]
                out[0] = add(al.der(al.mul(P1, G), l), scale(-1, al.mul(al.der(P1, l), G)))
                for (a, b), c in pairs:
                    for x, y, s in ((a, b, c), (b, a, -c)):
                        out.append(scale(-s, al.der(al.der(al.mul(P2, G), x), y)))
                        out.append(scale(s, al.mul(al.der(al.der(P2, x), y), G)))
                return al.mul(src(A), add(*out))
            return al.mul(src(A), R), delta

        labels = range(1, m + 1)
        subsets = [A for k in range(1, m + 1) for A in itertools.combinations(labels, k)]
        Sx = add(*(block(A) for A in subsets))
        e = al.exp(Sx)
        W = add({0: Fr(1)}, poly(0, 2, 2))
        eW = al.mul(e, W)
        full = sum(1 << i for i in range(m + 1))
        top = lambda p: p.get(full, Fr(0))                     # coefficient of all sources

        def contacts(delta, cross=True):
            """K with delta e^S = K e^S; the control drops the products of two derivatives of S"""
            if cross:
                return al.mul(delta(e), al.exp(scale(-1, Sx)))
            return delta(Sx)

        ins, delta = row((0,))
        lhs = top(mean(al.mul(ins, eW)))
        Dx = add(*(block(A, 1) for A in subsets))   # change of the subtractions, second-order rule
        gamma = lambda a, b: add(delta(al.mul(a, b)), scale(-1, al.mul(delta(a), b)), scale(-1, al.mul(a, delta(b))))
        new = al.mul(delta(al.exp(add(Sx, Dx))), al.exp(scale(-1, add(Sx, Dx))))
        change = add(delta(Dx), gamma(Sx, Dx), scale(H, gamma(Dx, Dx)))
        ok(new == add(contacts(delta), change), "contacts after a change of the subtractions")
        skew += bool(gamma(Sx, Dx))

        def on_W(delta, K):                                    # terms with a derivative on W
            return add(mean(delta(eW)), scale(-1, mean(al.mul(K, eW))))

        def split(K):                                          # by the set of labels
            out = {}
            for a, v in K.items():
                A = tuple(i for i in labels if a >> i & 1)
                out.setdefault(A, {})[a] = v
            return out


        def run(cross=True, products=True, order=1):
            K0 = contacts(delta, cross)
            K = split(K0)
            ok(cross is False or () not in K, "a variation needs a label")
            rest = top(on_W(delta, contacts(delta)))           # small in the theory, kept here
            total = Fr(0)
            state = random.Random(cases)                       # the same splittings for the controls
            save = rng.getstate()
            rng.setstate(state.getstate())
            for A in subsets[::order]:
                a = (0,) + A
                big = [U for U in subsets if not set(U) & set(A)]
                KA = K.pop(A, {})
                F, (Rn, dn) = block(a), row(a)
                sigma = {} if sum(par[i] for i in a) % 2 else scale(Fr(rng.randint(-2, 2)), src(a))
                E = add(KA, scale(-1, add(F, Rn, sigma)))
                P = {U: block(tuple(sorted(a + U)), 1) for U in big}     # subtractions of the product with F
                G = {U: block(tuple(sorted(a + U)), 1) for U in big}     # those of the small residual
                D = split(contacts(dn))
                total += top(mean(al.mul(add(F, *P.values()), eW)))      # completed product with F
                total += top(mean(al.mul(sigma, eW)))
                rest += top(mean(al.mul(add(E, *G.values()), eW)))       # residual with its subtractions
                rest += top(on_W(dn, contacts(dn)))
                for U in big:
                    B = tuple(sorted(A + U))
                    K[B] = add(K.get(B, {}), scale(-1, P[U]) if products else {}, D.get(B, {}), scale(-1, G[U]))
            rng.setstate(save)
            return total + rest
        ok(run() == lhs, "the recursion gives the insertion of the row")
        controls[0] += run(cross=False) != lhs
        controls[1] += run(products=False) != lhs
        controls[2] += run(order=-1) != lhs
    ok(skew >= 25, "the mixed term of second order occurs")
    ok(min(controls) >= 15, "controls: no cross terms, no subtractions of products, decreasing order " + str(controls))


# ---------------------------------------------------------------- weights
H = Fr(1, 2)


def fields(W, parity):
    """pairs (weight, number of derivatives on the test) of nontrivial fields of total weight at most W"""
    low = Fr(7, 2) if parity else Fr(3)
    out, w = [], low
    while w <= W:
        out += [(w, n) for n in range(int(W - w) + 1)]
        w += 1
    return out


def test_weights():
    dims = [Fr(k, 2) for k in range(6, 17)]
    for k in range(1, 5):
        for D in itertools.combinations_with_replacement(dims, k):
            W = Fr(9, 2) + sum(d - 4 for d in D)
            parity = (1 + sum(int(2 * d) % 2 for d in D)) % 2
            ok((2 * W) % 2 == parity, "weights of one parity differ by integers")
            for j in range(1, k):                              # two blocks and the row
                A, B = D[:j], D[j:]
                wa, wb = (4 + sum(d - 4 for d in X) for X in (A, B))
                ok(H + (wa - 4) + (wb - 4) == W - 4, "size of a cross term")
                ok((wa - 3) + (wb - 3) < W, "derivatives in a cross term")
                WA = Fr(9, 2) + sum(d - 4 for d in A)
                ok(WA + sum(d - 4 for d in B) == W, "size after a merger")
            none = not fields(W, parity) and (parity or W < 0)
            if all(d == 3 for d in D):
                ok(none == (k > 1), "bilinears: contacts with one label only")
                ok(k > 1 or fields(W, parity) == [(Fr(7, 2), 0)], "one field of weight 7/2 and no derivative")
            if k == 2 and D[0] == 3:
                ok(none == (D[1] == 3), "the first mixed contact is that of the weights 3 and 7/2")
    ok(fields(Fr(3), 0) == [(Fr(3), 0)], "3 and 7/2: a bilinear without derivatives, or a number")


# ---------------------------------------------------------------- tails
def test_tails():
    eps = 0.02
    for ratios in ([3.0] * 60, [3.0 * 1.05 ** i for i in range(40)]):
        N = len(ratios)
        logs = [0.0]
        for r in ratios:
            logs.append(logs[-1] + math.log(r))
        for k in range(-8, 14):
            W = k / 2
            odd = k % 2
            w0 = 3.5 if odd else 3.0
            theta = W - math.floor(W) - 1 + eps if W >= 0 else W + eps
            ok(theta < 0, "the remainder decays")
            tot = sum(math.exp(theta * logs[s] + (theta - w0 + eps) * (logs[N] - logs[s])) for s in range(N + 1))
            ok(tot <= 2 * math.exp(theta * logs[N]), "sum of the scalars of the remainder")
            for s in range(N + 1):                             # against the hypothesis on a residual of the weight W
                lhs = (theta - 4) * logs[s] + (theta - w0 + eps) * (logs[N] - logs[s])
                rhs = (W - 4 + 2 * eps) * logs[s] - (logs[N] - logs[s]) / 20
                ok(lhs <= rhs + 1e-9, "the remainder is a residual")
            if W < w0:
                ok(w0 - W >= 1, "a contact below the lowest weight gains a full power")


# ---------------------------------------------------------------- jets
def test_jets():
    """polynomials in x_0, x_1, x_2 (one coordinate each) as polynomials in z = x_0 and xi_i = x_i - x_0"""
    rng = random.Random(3)
    idx = [a for a in itertools.product(range(5), repeat=3) if sum(a) <= 4]

    def shift(h):                                              # h(z, z + u, z + v)
        out = {}
        for (a, b, c), v in h.items():
            for i in range(b + 1):
                for j in range(c + 1):
                    k = (a + b - i + c - j, i, j)
                    out[k] = out.get(k, 0) + v * math.comb(b, i) * math.comb(c, j)
        return out

    def d(h, i):
        return {tuple(x - (n == i) for n, x in enumerate(a)): v * a[i] for a, v in h.items() if a[i]}

    for _ in range(40):
        h = {a: Fr(rng.randint(-3, 3)) for a in idx if rng.random() < .5}
        g = shift(h)
        z = Fr(rng.randint(-3, 3))
        at = lambda p: sum(v * z ** a[0] for a, v in p.items() if a[1] == a[2] == 0)
        for i, n1, n2 in ((1, 0, 0), (1, 1, 0), (2, 1, 1), (0, 2, 1), (3, 0, 1)):
            f, t = h, {(): 1}
            for _ in range(i):
                f = d(f, 0)
            for _ in range(n1):
                f = d(f, 1)
            for _ in range(n2):
                f = d(f, 2)
            lhs = sum(v * z ** sum(a) for a, v in f.items())
            cur = g                                            # d_0 = d_z - d_u - d_v, d_1 = d_u, d_2 = d_v
            for _ in range(i):
                p, q, r = d(cur, 0), d(cur, 1), d(cur, 2)
                cur = {k: p.get(k, 0) - q.get(k, 0) - r.get(k, 0) for k in set(p) | set(q) | set(r)}
            for _ in range(n1):
                cur = d(cur, 1)
            for _ in range(n2):
                cur = d(cur, 2)
            ok(lhs == at(cur), "a derivative on the diagonal in the new coordinates")


if __name__ == "__main__":
    for f in (test_rebase, test_weights, test_tails, test_jets):
        t, c = time.time(), COUNT
        f()
        print(f"{f.__name__[5:]:10s} {COUNT - c:6d} comparisons  {time.time() - t:5.1f} s")
    print("PASS", COUNT)
