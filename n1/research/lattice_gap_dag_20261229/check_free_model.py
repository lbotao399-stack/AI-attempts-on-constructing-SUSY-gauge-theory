"""Exact checks (integers mod a large prime) of the definition `freeM` in FreeModel.lean and of the facts `FreeFacts freeM`.
The definitions below repeat the Lean text: letters (type, colour, i, j, k, l) = type in (lam, lamb, F, Fb), monomial mu0^i mu1^j mub0^k mub1^l,
twice the dimension i+j+k+l+2.  Nothing about the interacting theory is tested."""
from itertools import combinations, combinations_with_replacement, product
from math import factorial

P = (1 << 61) - 1
inv = lambda a: pow(a % P, P - 2, P)
NCHECK = 0


def check(ok, what):
    global NCHECK
    NCHECK += 1
    if not ok:
        raise SystemExit("FAIL: " + what)


# --- elements: {word: coefficient}; a word is (odd letters sorted, even letters sorted) ---------------------------
odd = lambda l: l[0] < 2
wt = lambda l: sum(l[2:]) + 2
wwt = lambda w: sum(map(wt, w[0] + w[1]))
good = lambda l: l[2] + l[3] - l[4] - l[5] == (1, -1, 2, -2)[l[0]]


def put(r, k, v):
    v = (r.get(k, 0) + v) % P
    if v:
        r[k] = v
    else:
        r.pop(k, None)


def norm(letters):
    """sign and normal form of a product of letters"""
    o, e, s = [l for l in letters if odd(l)], tuple(sorted(l for l in letters if not odd(l))), 1
    for i in range(1, len(o)):
        j = i
        while j and o[j - 1] > o[j]:
            o[j - 1], o[j], s, j = o[j], o[j - 1], -s, j - 1
        if j and o[j - 1] == o[j]:
            return 0, None
    return s, (tuple(o), e)


def add(x, y, c=1):
    r = dict(x)
    for k, v in y.items():
        put(r, k, c * v)
    return r


def mul(x, y):
    r = {}
    for a, u in x.items():
        for b, v in y.items():
            s, k = norm(a[0] + b[0] + a[1] + b[1])
            if s:
                put(r, k, s * u * v)
    return r


def deriv(x, f, sigma):
    """derivation of the parity sigma with the values f(letter) = [(coefficient, letter)]; D(ab) = a' D(b) + D(a) b"""
    r = {}
    for (o, e), v in x.items():
        w = o + e
        for i, l in enumerate(w):
            s0 = sigma ** sum(map(odd, w[:i]))
            for c, m in f(l):
                s, k = norm(w[:i] + (m,) + w[i + 1:])
                if s:
                    put(r, k, s * s0 * c * v)
    return r


def up(l, pos, t=None):
    m = list(l)
    m[2 + pos] += 1
    m[0] = l[0] if t is None else t
    return tuple(m)


Qb = lambda a, x: deriv(x, lambda l: [(1, up(l, 2 + a, 0))] if l[0] == 2 else [(1, up(l, 2 + a, 3))] if l[0] == 1 else [], -1)
Q = lambda a, x: deriv(x, lambda l: [(1, up(l, a, 1))] if l[0] == 3 else [(1, up(l, a, 2))] if l[0] == 0 else [], -1)
D = lambda a, b, x: deriv(x, lambda l: [(1, up(up(l, a), 2 + b))], 1)


def move(i, j):
    """derivation of letters: variable i -> variable j"""
    def f(l):
        if not l[2 + i]:
            return []
        m = list(l)
        m[2 + i] -= 1
        m[2 + j] += 1
        return [(l[2 + i], tuple(m))]
    return lambda x: deriv(x, f, 1)


EPS = {(0, 1): (1, 2), (1, 2): (1, 0), (2, 0): (1, 1), (1, 0): (-1, 2), (2, 1): (-1, 0), (0, 2): (-1, 1)}


def col(a, x):
    return deriv(x, lambda l: [(EPS[a, l[1]][0], (l[0], EPS[a, l[1]][1]) + l[2:])] if l[1] != a else [], 1)


# --- linear algebra mod P --------------------------------------------------------------------------------------------
class Span:
    def __init__(self):
        self.rows = {}

    def reduce(self, v):
        v = dict(v)
        while True:
            k = next((k for k in v if k in self.rows), None)
            if k is None:
                return v
            c = v[k]
            for a, b in self.rows[k].items():
                put(v, a, -c * b)

    def insert(self, v):
        v = self.reduce(v)
        if not v:
            return False
        k = min(v)
        c = inv(v[k])
        v = {a: b * c % P for a, b in v.items()}
        for q, r in list(self.rows.items()):
            if k in r:
                c = r[k]
                r = dict(r)
                for a, b in v.items():
                    put(r, a, -c * b)
                self.rows[q] = r
        self.rows[k] = v
        return True


def kernel(basis, maps):
    """combinations of `basis` that all `maps` annihilate"""
    piv, ker = {}, []
    for x in basis:
        v = {(i, k): c for i, f in enumerate(maps) for k, c in f(x).items()}
        while v:
            k = min(v)
            if k not in piv:
                c = inv(v[k])
                piv[k] = ({a: b * c % P for a, b in v.items()}, {a: b * c % P for a, b in x.items()})
                break
            c = v[k]
            v, x = add(v, piv[k][0], -c), add(x, piv[k][1], -c)
        else:
            ker.append(x)
    return ker


def types(w):
    return [(t, i, j, k, l) for t in range(4) for i in range(w) for j in range(w) for k in range(w) for l in range(w)
            if i + j + k + l + 2 == w and good((t, 0, i, j, k, l))]


CACHE = {}


def invariants(w, left, right):
    """basis of the invariant polynomials of twice the dimension w and the given weights"""
    if (w, left, right) in CACHE:
        return CACHE[w, left, right]
    ts = [(v, t) for v in range(3, w + 1) for t in types(v)]
    contents = []

    def go(i, rest, acc):
        if rest == 0:
            contents.append(tuple(acc))
        for n in range(i, len(ts)):
            if ts[n][0] <= rest:
                go(n, rest - ts[n][0], acc + [ts[n][1]])
    go(0, w, [])
    out = []
    for c in contents:
        if sum(t[1] - t[2] for t in c) != left or sum(t[4] - t[3] for t in c) != right:
            continue
        words = set()
        for cs in product(range(3), repeat=len(c)):
            s, k = norm([(t[0], a) + t[1:] for t, a in zip(c, cs)])
            if s:
                words.add(k)
        out += kernel([{k: 1} for k in sorted(words)], [lambda x: col(0, x), lambda x: col(1, x)])
    CACHE[w, left, right] = out
    return out


def LS(N, n, exact=False):
    """left scalars of right weight n in X N: left weight mu0^i mu1^j -> i-j"""
    b = [x for w in ([N] if exact else range(1, N + 1)) for x in invariants(w, 0, n)]
    return kernel(b, [move(0, 1), move(1, 0)])


raise_right = move(2, 3)                       # mub0 -> mub1, that is Sl2.up up to the sign


def structure():
    ls = [(t, 0) + m for t in range(4) for w in range(3, 8) for m in [q[1:] for q in types(w) if q[0] == t]]
    for l in ls:
        x = {((l,), ()) if odd(l) else ((), (l,)): 1}
        for a, b in product(range(2), repeat=2):
            check(not add(Qb(a, Qb(b, x)), Qb(b, Qb(a, x))) and not add(Q(a, Q(b, x)), Q(b, Q(a, x))), "charges anticommute")
            check(add(Q(a, Qb(b, x)), Qb(b, Q(a, x))) == D(a, b, x), "Symmetry (6): {Q, Qb} = d")
        # rot (Qb_a x) = sum (B^-1)_ab Qb_b rot x, infinitesimally for B = 1 + t e_01: mub0 -> mub0 - t mub1
        r = lambda x: {k: -v % P for k, v in move(2, 3)(x).items()}
        check(add(r(Qb(0, x)), Qb(0, r(x)), -1) == {k: -v % P for k, v in Qb(1, x).items()} and r(Qb(1, x)) == Qb(1, r(x)), "LabelRules.rot_δb")


def dims():
    n = {w: sum(len(invariants(w, a, b)) for a in range(-w, w + 1) for b in range(-w, w + 1)) for w in range(1, 9)}
    check([n[w] for w in (1, 2, 3, 4, 5, 6, 7, 8)] == [0, 0, 0, 0, 0, 6, 24, 69], "numbers of free fields 6, 24, 69: " + str(n))
    return n


def facts():
    one = kernel(LS(8, 2), [raise_right])
    check(len(one) == 1, "one: the type (0,1) occurs once up to dimension four: %d" % len(one))
    chi = kernel(LS(7, 3), [raise_right])
    check(len(chi) == 1, "chi: the type (0,3/2) occurs once up to dimension 7/2: %d" % len(chi))
    check(len(kernel(chi, [lambda x: Qb(1, x)])) == 0, "live")
    b2 = Span()
    b2.insert(Qb(1, chi[0]))
    trbb = {((), ((3, c, 0, 0, 0, 2),) * 2): 1 for c in range(3)}
    check(not b2.reduce(trbb), "live: the image is tr Fb11 Fb11")
    check(len(kernel(LS(8, 3), [lambda x: Qb(0, x)])) == 0, "low")
    c = kernel(LS(9, 3), [lambda x: Qb(0, x)])
    check(len(c) == 1, "turn: one closed left scalar of right weight 3/2 up to dimension 9/2")
    c0 = {}
    for a in range(3):
        c0 = add(c0, add({(((0, a, 1, 0, 0, 0),), ((3, a, 0, 1, 0, 3),)): 1}, {(((0, a, 0, 1, 0, 0),), ((3, a, 1, 0, 0, 3),)): 1}, -1))
    s = Span()
    s.insert(c[0])
    check(not s.reduce(c0), "turn: it is C0 = tr lam_a p^a b")
    return len(LS(8, 3)), len(LS(9, 3)), c0


# --- the propagator -----------------------------------------------------------------------------------------------
# functions of u: {(a0, a1, b0, b1, k): coefficient} = z0^a0 z1^a1 y0^b0 y1^b1 / s^k, s = z0 y1 - z1 y0
def fmul(f, g):
    r = {}
    for a, u in f.items():
        for b, v in g.items():
            put(r, tuple(i + j for i, j in zip(a, b)), u * v)
    return r


ONE = {(0, 0, 0, 0, 0): 1}
Z = [{(1, 0, 0, 0, 0): 1}, {(0, 1, 0, 0, 0): 1}]
Y = [{(0, 0, 1, 0, 0): 1}, {(0, 0, 0, 1, 0): 1}]
BETA = {(1, 0, 0, 1): Y[1], (0, 1, 0, 1): {k: P - 1 for k in Y[0]}, (1, 0, 1, 0): {k: P - 1 for k in Z[1]}, (0, 1, 1, 0): Z[0]}
POW = [{(0, 0, 0, 0): ONE}]


def beta_power(k):
    while len(POW) <= k:
        r = {}
        for m, f in POW[-1].items():
            for n, g in BETA.items():
                q = tuple(i + j for i, j in zip(m, n))
                r[q] = add(r.get(q, {}), fmul(f, g))
        POW.append(r)
    return POW[k]


PROP = {}


def prop(m):
    if m not in PROP:
        k = m[0] + m[1]
        c = (-1) ** k * inv(factorial(k))
        for i in m:
            c *= factorial(i)
        PROP[m] = {q[:4] + (q[4] + k + 1,): v * c % P for q, v in beta_power(k).get(m, {}).items()}
    return PROP[m]


def fclean(f):
    """normal form: replace z0 y1 by s + z1 y0"""
    f, r = dict(f), {}
    while f:
        q, v = f.popitem()
        if q[0] and q[3]:
            put(f, (q[0] - 1, q[1], q[2], q[3] - 1, q[4] - 1), v)
            put(f, (q[0] - 1, q[1] + 1, q[2] + 1, q[3] - 1, q[4]), v)
        else:
            put(r, q, v)
    return r


def fdiff(f, i):
    """derivative by z0, z1, y0, y1"""
    r, ds = {}, [((0, 0, 0, 1), 1), ((0, 0, 1, 0), -1), ((0, 1, 0, 0), -1), ((1, 0, 0, 0), 1)][i]
    for q, v in f.items():
        if q[i]:
            put(r, tuple(q[j] - (j == i) for j in range(4)) + (q[4],), v * q[i])
        put(r, tuple(a + b for a, b in zip(q, ds[0])) + (q[4] + 1,), -q[4] * ds[1] * v)
    return r


def pair(l, m):
    """<l(u) m(0)>, as `pair` in Lean: flip gives (-1)^(degree in mu of m); lam lamb: +, lamb lam: -, F Fb and Fb F: -"""
    if l[1] != m[1] or {l[0], m[0]} not in ({0, 1}, {2, 3}):
        return {}
    c = (-1) ** (m[2] + m[3]) * (1 if l[0] == 0 else -1)
    return {q: v * c % P for q, v in prop(tuple(i + j for i, j in zip(l[2:], m[2:]))).items()}


def propagator():
    var = {(1, 0, 0, 1): 0, (0, 1, 0, 1): 1, (1, 0, 1, 0): 2, (0, 1, 1, 0): 3}       # d/dz_a = mu_a mub_1, d/dy_a = mu_a mub_0
    check(prop((0, 0, 0, 0)) == {(0, 0, 0, 0, 1): 1}, "prop 1 = 1/s")
    for k in range(4):
        for i, j in product(range(k + 1), repeat=2):
            m = (i, k - i, j, k - j)
            for d, n in var.items():
                check(fclean(fdiff(prop(m), n)) == fclean(prop(tuple(a + b for a, b in zip(m, d)))), "prop is a derivative of 1/s")
    ls = [(t, 0) + m for t in range(4) for w in range(3, 8) for m in [q[1:] for q in types(w) if q[0] == t]]
    for ch in (lambda x: Qb(0, x), lambda x: Qb(1, x), lambda x: Q(0, x), lambda x: Q(1, x)):
        im = {l: [(k[0] + k[1])[0] for k in ch({((l,), ()) if odd(l) else ((), (l,)): 1})] for l in ls}
        for l, m in product(ls, repeat=2):
            if odd(l) == odd(m):
                continue
            t = {}
            for a in im[l]:
                t = add(t, pair(a, m))
            for a in im[m]:
                t = add(t, pair(l, a), -1 if odd(l) else 1)
            check(not fclean(t), "Ward identity of the free charges")


# --- the shell -------------------------------------------------------------------------------------------------------
def translate(l, order):
    """[(function, letter)] for l(u) up to the order"""
    out, cur = [(ONE, l)], {l: ONE}
    for k in range(1, order + 1):
        new = {}
        for m, f in cur.items():
            for a, b, v in ((0, 1, Z[0]), (1, 1, Z[1]), (0, 0, Y[0]), (1, 0, Y[1])):
                q = up(up(m, a), 2 + b)
                new[q] = add(new.get(q, {}), fmul(f, v))
        cur = new
        out += [({q: v * inv(factorial(k)) % P for q, v in f.items()}, m) for m, f in cur.items()]
    return out


def ope(A, V, n):
    """{word: function}: A(u) V(0) up to twice the dimension n, without the constant"""
    res = {}
    for wa, ca in A.items():
        for wv, cv in V.items():
            # terms: (function, letters of the copy 1, letters of the copy 2), letters of A act from the right end
            terms = [({q: ca * cv * v % P for q, v in ONE.items()}, (), wv[0] + wv[1])]
            for l in reversed(wa[0] + wa[1]):
                new = []
                for f, one, two in terms:
                    new.append((f, (l,) + one, two))
                    for i, m in enumerate(two):
                        g = pair(l, m) if odd(l) == odd(m) else {}
                        if g:
                            s = (-1) ** (sum(map(odd, one)) + sum(map(odd, two[:i]))) if odd(l) else 1
                            new.append((fmul({q: s * v % P for q, v in f.items()}, g), one, two[:i] + two[i + 1:]))
                terms = new
            for f, one, two in terms:
                room = n - sum(map(wt, one + two))
                if room < 0 or not one + two:
                    continue
                parts = [(f, (), room)]
                for l in one:
                    parts = [(fmul(g, h), w + (m,), r - (wt(m) - wt(l))) for g, w, r in parts for h, m in translate(l, r // 2)]
                for g, w, r in parts:
                    s, k = norm(w + two)
                    if s:
                        res[k] = add(res.get(k, {}), g, s)
    return res


def sphere(f):
    """average over the directions of u with y0 = -conj z1, y1 = conj z0, as {power of s: coefficient}"""
    r = {}
    for (a0, a1, b0, b1, k), v in f.items():
        if a0 == b1 and a1 == b0:
            put(r, a0 + a1 - k, (-1) ** b0 * v * factorial(a0) * factorial(a1) * inv(factorial(a0 + a1 + 1)))
    return r


def bracket(g, E, V, n):
    """{power p: vector}.  d_0 cut = -z1 X'(s), d_1 cut = z0 X'(s), and int X'(s) s^p s ds is a free number for each p"""
    tot = {}
    for a, zf in ((1, {k: P - v for k, v in Z[1].items()}), (0, {k: P - v for k, v in Z[0].items()})):
        for k, f in ope(Q(a, E), V, n).items():
            for p, c in sphere(fmul(fmul(zf, g), f)).items():
                put(tot.setdefault(p, {}), k, c)
    return {p: v for p, v in tot.items() if v}


def turn(c0, top):
    g = {(1, 1, 0, 0, 0): 1}
    kappa, seen = set(), 0
    for w in range(6, top + 1):
        for right in range(-3, 6):
            for left in (0, 1, 2, 3):
                closed = kernel(invariants(w, left, right), [lambda x: Qb(0, x)])
                exact = Span()
                for v in range(max(w - 6, 1), top):
                    for x in invariants(v, left, right + 1):
                        exact.insert(Qb(0, x))
                for x in closed:
                    trivial = not exact.reduce(x)
                    b = bracket(g, c0, x, top)
                    for p, vec in b.items():
                        rest = exact.reduce(vec)
                        if trivial or p != -1:
                            check(not rest, "turn: other powers and exact fields give variations (w=%d, left=%d, right=%d, p=%d)" % (w, left, right, p))
                        else:
                            y = exact.reduce(x)
                            k = min(y)
                            c = rest.get(k, 0) * inv(y[k]) % P
                            check(rest == {q: c * u % P for q, u in y.items()}, "turn: a multiple of the field")
                            check(left != 0 or c == 0, "turn: weight zero")
                            if left:
                                kappa.add(c * inv(left) % P)
                                seen += 1
                    if not trivial and left:
                        check(-1 in b, "turn: the rotation is there")
    check(len(kappa) == 1 and 0 not in kappa, "turn: one constant for all fields")
    k = kappa.pop()
    return seen, k if k < P // 2 else k - P


def square():
    """[Lemma 6]: linear g, E = eps lam lam lam, V = eps lam lam Fb_11 give a nonzero multiple of S^2, S = tr lam^a lam_a, up to variations"""
    lam = lambda a, al: {(((0, a, 1 - al, al, 0, 0),), ()): 1}
    b = lambda a: {((), ((3, a, 0, 0, 0, 2),)): 1}
    eps = {(0, 1, 2): 1, (1, 2, 0): 1, (2, 0, 1): 1, (0, 2, 1): -1, (2, 1, 0): -1, (1, 0, 2): -1}
    S, X, U = {}, {}, {}
    for a in range(3):
        S = add(S, mul(lam(a, 0), lam(a, 1)))
    for (a, c, d), s in eps.items():
        X = add(X, mul(mul(lam(a, 0), lam(c, 0)), lam(d, 1)), s)
        U = add(U, mul(mul(lam(a, 0), lam(c, 1)), b(d)), s)
    s2, exact = mul(S, S), Span()
    check(bool(X) and bool(s2), "X and S^2 are not zero")
    for v in range(6, 12):
        for x in invariants(v, 0, 1):
            exact.insert(Qb(0, x))
    y = exact.reduce(s2)
    check(bool(y), "S^2 is not a variation in the free theory")
    k, found = min(y), 0
    for g in ({(1, 0, 0, 0, 0): 1}, {(0, 1, 0, 0, 0): 1}):
        for p, vec in bracket(g, X, U, 12).items():
            r = exact.reduce(vec)
            c = r.get(k, 0) * inv(y[k]) % P
            check(r == {q: c * u % P for q, u in y.items()} and (p == -1 or not r), "square: a multiple of S^2")
            found += bool(c)
    check(found == 1, "square: not zero for the g of the right weight")


if __name__ == "__main__":
    import sys
    structure()
    print("numbers of fields", dims())
    a, b, c0 = facts()
    print("one, chi, live, low hold; left scalars of right weight 3/2: %d up to dimension 4, %d up to 9/2" % (a, b))
    propagator()
    print("propagator and Ward identities hold")
    print("turn: fields tested, constant:", turn(c0, int(sys.argv[1]) if len(sys.argv) > 1 else 9))
    square()
    print("square: {z X, U} is a nonzero multiple of S^2 up to variations")
    print("PASS", NCHECK, "checks")
