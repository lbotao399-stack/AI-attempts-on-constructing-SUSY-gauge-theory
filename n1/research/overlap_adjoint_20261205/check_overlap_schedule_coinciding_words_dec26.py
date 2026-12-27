"""Finite checks for overlap_schedule_coinciding_words_dec26.md. Exact arithmetic; algebra and exponents, no estimate."""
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
        raise SystemExit("FAIL " + what)


def add(d, k, v):
    v = d.get(k, 0) + v
    if v:
        d[k] = v
    else:
        d.pop(k, None)


# ------------------------------------------------ subtraction of thin products, (10)-(13), in a free model on the line
# A field is a normal ordered polynomial in the jets phi_k, k = 0, 1, ..., of dimension k + 1, read at the center.
# A label at c has the letters phi_k(c) = sum_l c^l phi_{k+l} / l!. Two labels are contracted by any bilinear form.
# Labels at one point have arbitrary contractions too. They model the completed products.
def dim(m):
    return sum(k + 1 for k in m)


def shift(p, c, top):
    """polynomial in the letters at c, written in the letters at the center, through dimension top"""
    r = {}
    for m, x in p.items():
        terms = {(): x}
        for k in m:
            new = {}
            for t, y in terms.items():
                for i in range(top - dim(t)):
                    if i >= k:
                        add(new, tuple(sorted(t + (i,))), y * c ** (i - k) / math.factorial(i - k))
            terms = new
        for t, y in terms.items():
            if dim(t) <= top:
                add(r, t, y)
    return r


def graphs(objs, form, connected):
    """normal ordered parts of the T-product of the objects (name, c, poly), as polynomials in letters (object, k)"""
    out = {}

    def rec(rest, lines, coef):
        """rest: letters not yet treated, as (object index, k); returns terms with chosen lines"""
        if not rest:
            yield (), lines, coef
            return
        a, tail = rest[0], rest[1:]
        for t, l, c in rec(tail, lines, coef):
            yield (a,) + t, l, c
        for i, b in enumerate(tail):
            if b[0] != a[0]:
                g = form(objs[a[0]][0], a[1], objs[b[0]][0], b[1])
                yield from rec(tail[:i] + tail[i + 1:], lines + [(a[0], b[0])], coef * g)

    for choice in itertools.product(*[list(o[2].items()) for o in objs]):
        letters = tuple((i, k) for i, (m, _) in enumerate(choice) for k in m)
        coef = Fr(1)
        for _, x in choice:
            coef *= x
        for free, lines, c in rec(letters, [], coef):
            if connected:
                comp = list(range(len(objs)))
                for a, b in lines:
                    x, y = comp[a], comp[b]
                    comp = [x if z == y else z for z in comp]
                if len(set(comp)) > 1:
                    continue
            add(out, free, c)
    return out


def at_center(p, objs, top):
    """free letters of several objects written at the center"""
    r = {}
    for free, x in p.items():
        terms = {(): x}
        for i, k in free:
            new, c = {}, objs[i][1]
            for t, y in terms.items():
                for l in range(k, top - dim(t)):
                    add(new, tuple(sorted(t + (l,))), y * c ** (l - k) / math.factorial(l - k))
            terms = new
        for t, y in terms.items():
            if dim(t) <= top:
                add(r, t, y)
    return r


# a second evaluation of (11): no reading at a common center and no Taylor coefficient. The letter phi_k at c is the
# derivative of a polynomial there, all lengths are multiplied by lam, and results are cut lists of powers of lam.
def letter(phi, k, c, high):
    """lam^(k+1) phi^(k)(lam c) as a list of the coefficients of lam^0, ..., lam^high"""
    r, p = [Fr(0)] * (high + 1), list(phi)
    for _ in range(k):
        p = [j * p[j] for j in range(1, len(p))]
    for j, y in enumerate(p):
        if j + k + 1 <= high:
            r[j + k + 1] += y * c ** j
    return r


def letter_product(monomial, phi):
    """value of a monomial in the letters at the center 0: phi^(k)(0) = k! times the coefficient"""
    r = Fr(1)
    for k in monomial:
        r *= letter(phi, k, 0, k + 1)[k + 1]
    return r


def cut(p, q):
    r = [Fr(0)] * len(p)
    for i, x in enumerate(p):
        if x:
            for j in range(len(p) - i):
                r[i + j] += x * q[j]
    return r


def direct(p, objs, phi, high):
    """p: polynomial in the letters (object, k); its value on phi"""
    r = [Fr(0)] * (high + 1)
    for free, x in p.items():
        term = [Fr(x)] + [Fr(0)] * high
        for i, k in free:
            term = cut(term, letter(phi, k, objs[i][1], high))
        r = [a + b for a, b in zip(r, term)]
    return r


def partitions(s):
    if not s:
        yield []
        return
    for r in range(len(s)):
        for rest in itertools.combinations(s[1:], r):
            block = (s[0],) + rest
            for p in partitions([x for x in s[1:] if x not in rest]):
                yield [block] + p


def test_subtraction():
    rng = random.Random(1)
    jets = [m for n in range(1, 4) for m in itertools.combinations_with_replacement(range(3), n) if dim(m) <= 3]
    nonzero = 0
    for m, top in [(1, 3), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4)] * 2:
        table = {}

        def form(a, k, b, l):
            a, k, b, l = (a, k, b, l) if (str(a), k) <= (str(b), l) else (b, l, a, k)
            return table.setdefault((a, k, b, l), Fr(rng.randint(-4, 4), rng.randint(1, 3)))

        # fields of the product, with a number each: the first two labels are at one point
        number = lambda: Fr(rng.randint(1, 3))
        labels = [("O%d" % i, Fr([1, 1, -1][i]), {rng.choice(jets[:5]): number(), (): number()}) for i in range(m)]
        full = tuple(range(m))
        d, thin, numbers = {}, {}, {}
        high = top + 2

        def connected(I, skip):
            """D(I): connected graphs of the exponent in (10), without the thin field of I itself if skip"""
            r, num = {}, Fr(0)
            for k in range(len(I) + 1):
                for B in itertools.combinations(I, k):
                    for pi in partitions([i for i in I if i not in B]):
                        if skip and pi == [I]:
                            continue
                        objs = [labels[i] for i in B] + [thin[J] for J in pi]
                        for t, y in at_center(graphs(objs, form, True), objs, high).items():
                            if t:
                                add(r, t, y)
                            else:
                                num += y
            return r, num

        for k in range(1, m + 1):
            for I in itertools.combinations(full, k):
                c = Fr(3 + sum(2 ** i for i in I), 2)      # center of psi_I, different for all I
                r, num = connected(I, True)
                # choose d_I with vanishing readings through the dimension top
                dI, rest = {}, {t: y for t, y in r.items() if dim(t) <= top}
                while rest:
                    t = min(rest, key=lambda t: (dim(t), t))
                    y = rest[t]
                    add(dI, t, y)
                    for u, z in shift({t: y}, c, top).items():
                        add(rest, u, -z)
                    if t in rest:
                        raise SystemExit("FAIL the subtraction does not end")
                d[I], numbers[I] = dI, num
                thin[I] = ("d%s" % (I,), c, {t: -y for t, y in dI.items()})
                r2, _ = connected(I, False)
                ok(all(dim(t) > top for t in r2), "readings of D(I)")
        # X from (11): all graphs, with the numbers
        X = {}
        phis = [[Fr(rng.randint(1, 5), rng.randint(1, 3)) for _ in range(high)] for _ in range(3)]
        value = [[Fr(0)] * (high + 1) for _ in phis]
        for k in range(m + 1):
            for B in itertools.combinations(full, k):
                for pi in partitions([i for i in full if i not in B]):
                    for pick in itertools.product((0, 1), repeat=len(pi)):
                        objs = [labels[i] for i in B] + [thin[J] for J, u in zip(pi, pick) if u]
                        num = Fr(1)
                        for J, u in zip(pi, pick):
                            if not u:
                                num *= -numbers[J]
                        if not num:
                            continue
                        all_graphs = graphs(objs, form, False) if objs else {(): Fr(1)}
                        for t, y in at_center(all_graphs, objs, high).items():
                            add(X, t, num * y)
                        for v, phi in zip(value, phis):
                            for t, y in enumerate(direct(all_graphs, objs, phi, high)):
                                v[t] += num * y
        ok(all(dim(t) > top for t in X), "(10), (11): X has readings above the order only")
        ok(any(d.values()), "not empty")
        for v, phi in zip(value, phis):
            for t in range(top + 1):
                ok(v[t] == 0, "X has no power through the order, second evaluation")
            for t in range(top + 1, high + 1):
                ok(v[t] == sum(y * letter_product(u, phi) for u, y in X.items() if dim(u) == t), "both evaluations agree")
        nonzero += any(any(v) for v in value)
        # without the subtraction the coinciding product has low readings
        low = at_center(graphs(labels, form, False), labels, high)
        ok(any(dim(t) <= top for t in low), "control")
    ok(nonzero >= 5, "the remainder is seen in several cases")


# ------------------------------------------------ exponents
def test_exponents():
    eps, half = Fr(1, 100), Fr(1, 2)

    def splits(n, odd, top=None):
        """multisets of blocks (size, number of odd labels) with n labels in total, odd of them odd"""
        if n == 0:
            if odd == 0:
                yield ()
            return
        for k in range(1, n + 1):
            for o in range(max(0, odd - (n - k)), min(k, odd) + 1):
                if top is None or (k, o) <= top:
                    for rest in splits(n - k, odd - o, (k, o)):
                        yield ((k, o),) + rest

    def margin(top, blocks):
        theta = lambda k, o: top + half * (o % 2) + 1 - eps  # the same for all sizes k
        n, odd = sum(k for k, _ in blocks), sum(o for _, o in blocks)
        return sum(theta(*b) for b in blocks) - theta(n, odd) - eps

    # the smallest margin in (15) is top + 1 - 2 eps; it is zero for the first value of top
    for top in (-1 + 2 * eps, Fr(2)):
        for n in range(2, 8):
            cases = [margin(top, blocks) for odd in range(n + 1) for blocks in splits(n, odd) if len(blocks) > 1]
            ok(min(cases) == top + 1 - 2 * eps, "smallest margin in (15)")


# ------------------------------------------------ cutting away from the diagonal
def test_split():
    rng = random.Random(3)

    def chain(m, scale):
        """points on a line with a = 1, steps between 0.6 and 0.99 of scale / m; largest distance from the first one"""
        x = [Fr(0)]
        for _ in range(m - 1):
            x.append(x[-1] + rng.choice((1, 1, 1, -1)) * Fr(rng.randint(60, 99), 100) * scale / m)
        return max(abs(y) for y in x)

    beyond = 0
    for _ in range(300):
        m = rng.randint(3, 8)
        ok(chain(m, 1) < 1, "one component is near the diagonal")
        beyond += chain(m, 2) >= 1
    ok(beyond > 30, "control with a larger threshold")


# ------------------------------------------------ fluxes on a chain with a rotation symmetry
def inverse(A):
    n = len(A)
    M = [list(map(Fr, r)) + [Fr(int(i == j)) for j in range(n)] for i, r in enumerate(A)]
    for i in range(n):
        p = next(r for r in range(i, n) if M[r][i])
        M[i], M[p] = M[p], M[i]
        M[i] = [x / M[i][i] for x in M[i]]
        for r in range(n):
            if r != i and M[r][i]:
                M[r] = [x - M[r][i] * y for x, y in zip(M[r], M[i])]
    return [r[n:] for r in M]


def pm(p, q):
    r = {}
    for (a, x), (b, y) in itertools.product(p.items(), q.items()):
        add(r, tuple(i + j for i, j in zip(a, b)), x * y)
    return r


def test_flux():
    """(5), (6): sites 0..4 with two components; the cluster is 1..3; the shell consists of the links (0,1) and (3,4)"""
    rng = random.Random(4)
    n, link = 5, [Fr(1), Fr(3, 2), Fr(2), Fr(1, 2)]
    mass = [Fr(1), Fr(1, 2), Fr(1), Fr(2), Fr(1)]

    def model(broken, site=2):
        K = [[Fr(0)] * (2 * n) for _ in range(2 * n)]
        for c in range(2):
            for i in range(n):
                K[2 * i + c][2 * i + c] += mass[i] + (broken if c and i == site else 0)
            for i in range(n - 1):
                for a, b, s in ((i, i, 1), (i + 1, i + 1, 1), (i, i + 1, -1), (i + 1, i, -1)):
                    K[2 * a + c][2 * b + c] += s * link[i]
        C, memo = inverse(K), {}

        def moment(e):
            if sum(e) == 0:
                return Fr(1)
            if sum(e) % 2:
                return Fr(0)
            if e not in memo:
                i = next(k for k in range(2 * n) if e[k])
                d = list(e)
                d[i] -= 1
                s = Fr(0)
                for j in range(2 * n):
                    if d[j]:
                        g = list(d)
                        g[j] -= 1
                        s += d[j] * C[i][j] * moment(tuple(g))
                memo[e] = s
            return memo[e]

        return lambda p: sum((c * moment(e) for e, c in p.items()), Fr(0))

    unit = lambda *k: tuple(sum(int(j == i) for i in k) for j in range(2 * n))
    # current on the link (i, i+1): link * (x_i y_{i+1} - y_i x_{i+1})
    cur = lambda i: {unit(2 * i, 2 * i + 3): link[i], unit(2 * i + 1, 2 * i + 2): -link[i]}

    def rot(p, sites):
        r = {}
        for e, c in p.items():
            for i in sites:
                for a, b, s in ((2 * i, 2 * i + 1, -1), (2 * i + 1, 2 * i, 1)):
                    if e[a]:
                        f = list(e)
                        f[a] -= 1
                        f[b] += 1
                        add(r, tuple(f), s * c * e[a])
        return r

    def poly(sites, k):
        r = {}
        for _ in range(3):
            add(r, unit(*[2 * rng.choice(sites) + rng.randint(0, 1) for _ in range(k)]), Fr(rng.randint(1, 4)))
        return r

    good, bad, outer, seen, seen1 = model(0), model(Fr(1)), model(Fr(1), 0), 0, 0
    SIGN = -1  # the change of the action when the sites 1, 2, 3 are rotated is minus the shell
    minus = lambda p: {e: -c for e, c in p.items()}
    join = lambda *ps: {e: c for e, c in ((e, sum(p.get(e, 0) for p in ps)) for e in set().union(*ps)) if c}
    shell = join(cur(3), minus(cur(0)))
    for _ in range(40):
        k = rng.choice((1, 2, 3))
        P, W = poly((1, 2, 3), k), poly((0, 4), k)
        E = poly((1, 2, 3), rng.choice((2, 4)))  # an even degree, otherwise the moment is zero for a trivial reason
        ok(good(pm(shell, E)) == 0, "total flux is zero for W = 1")
        seen1 += outer(pm(shell, E)) != 0  # the symmetry is broken at the site 0, outside of the cluster
        lhs = good(pm(pm(shell, P), W))
        ok(lhs == SIGN * good(pm(rot(P, (1, 2, 3)), W)), "flux is the variation")
        ok(lhs == -SIGN * good(pm(P, rot(W, (0, 4)))), "moved to the other product")
        seen += bool(lhs) and bad(pm(pm(shell, P), W)) != SIGN * bad(pm(rot(P, (1, 2, 3)), W))
    ok(seen > 5, "control without the symmetry in the cluster")
    ok(seen1 > 20, "control without the symmetry outside of the cluster")


if __name__ == "__main__":
    for name, fn in sorted((k, v) for k, v in globals().items() if k.startswith("test_")):
        t, n0 = time.time(), COUNT
        fn()
        print(f"{name[5:]:13s}{COUNT - n0:7d} comparisons {time.time() - t:6.1f} s")
    print("PASS", COUNT)
