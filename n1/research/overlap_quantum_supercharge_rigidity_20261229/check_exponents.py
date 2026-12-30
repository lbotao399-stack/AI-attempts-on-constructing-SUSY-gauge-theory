"""Checks for exponents.md: gaugino bilinears that survive at one loop, for every simple gauge algebra.

    python3 -I -B -W error check_exponents.py --jobs 16            # about a minute
    python3 -I -B -W error check_exponents.py --jobs 40 --long     # larger degrees, SU(5)

1. The equation (1) on invariant polynomials, for all types: solutions and affine exponents.
2. The charge itself on all invariant words with one derivative on each ghost, for SU(N).
3. The index of SU(N), N-cores, and the closed formula (5).
Ranks are modulo 2^31 - 1, at random points. The third part is exact.
"""
import argparse
import itertools
import random
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

P = 2**31-1
# Coxeter number, exponents, degrees of the basic invariants from power sums over the orbit of one weight
EXCEPTIONAL = {"G2": (6, (1, 5)), "F4": (12, (1, 5, 7, 11)), "E6": (12, (1, 4, 5, 7, 8, 11)),
               "E7": (18, (1, 5, 7, 9, 11, 13, 17)), "E8": (30, (1, 7, 11, 13, 17, 19, 23, 29))}


def ok(value, what):
    if not value:
        raise SystemExit("FAIL "+what)
    print("PASS", what, flush=True)


def exponents(name):
    kind, n = name[0], int(name[1:])
    if name in EXCEPTIONAL:
        return EXCEPTIONAL[name]
    if kind == "A":
        return n+1, tuple(range(1, n+1))
    if kind in "BC":
        return 2*n, tuple(range(1, 2*n, 2))
    return 2*n-2, tuple(sorted([*range(1, 2*n-2, 2), n-1]))


def rank(rows):
    pivots = {}
    for row in rows:
        row = {k: v % P for k, v in row.items() if v % P}
        while row:
            c = min(row)
            if c not in pivots:
                inverse = pow(row[c], P-2, P)
                pivots[c] = {k: v*inverse % P for k, v in row.items()}
                break
            f = row[c]
            for k, v in pivots[c].items():
                z = (row.get(k, 0)-f*v) % P
                if z:
                    row[k] = z
                else:
                    row.pop(k, None)
    return len(pivots)


# ---- 1. the equation, in the coordinates y_i = value of the i-th simple root ---------------------------------------------------

def gram(name):
    """Inner products of the simple roots."""
    kind, n = name[0], int(name[1:])
    if name == "G2":
        return [[2, -3], [-3, 6]]
    if name == "F4":
        return [[4, -2, 0, 0], [-2, 4, -2, 0], [0, -2, 2, -1], [0, 0, -1, 2]]
    g = [[2*(i == j) for j in range(n)] for i in range(n)]
    links = [(i, i+1) for i in range(n-1)]
    if kind == "D":
        links[-1] = (n-3, n-1)
    if kind == "E":
        links = [(0, 2), (2, 3), (1, 3)]+[(k, k+1) for k in range(3, n-1)]
    for a, b in links:
        g[a][b] = g[b][a] = -1
    if kind == "B" and n > 1:                    # the last root is short
        g = [[2*x for x in row] for row in g]
        g[n-1][n-1] = 2
    if kind == "C" and n > 1:                    # the last root is long
        g[n-1][n-1], g[n-1][n-2], g[n-2][n-1] = 4, -2, -2
    return g


def orbit(g, start):
    n, seen, todo = len(g), {tuple(start)}, [tuple(start)]
    while todo:
        v = todo.pop()
        for i in range(n):
            w = list(v)
            w[i] -= Fraction(2*sum(v[j]*g[j][i] for j in range(n)), g[i][i])
            w = tuple(w)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return seen


def positive_roots(g):
    n, out = len(g), set()
    for i in range(n):
        out |= orbit(g, [int(i == k) for k in range(n)])
    return [tuple(int(x) for x in r) for r in out if min(r) >= 0]


def fundamental(g, i):
    """The multiple of the i-th fundamental weight with inner product 1 with the i-th simple root, in simple roots."""
    n = len(g)
    m = [[Fraction(x) for x in row]+[Fraction(int(k == i))] for k, row in enumerate(g)]
    for c in range(n):
        p = next(k for k in range(c, n) if m[k][c])
        m[c], m[p] = m[p], m[c]
        m[c] = [x/m[c][c] for x in m[c]]
        for k in range(n):
            if k != c:
                m[k] = [a-m[k][c]*b for a, b in zip(m[k], m[c])]
    return [m[k][n] for k in range(n)]


def residue(x):
    x = Fraction(x)
    return x.numerator*pow(x.denominator, P-2, P) % P


def product(a, b):
    """Product of two jets (value, gradient, second derivatives)."""
    n = range(len(a[1]))
    return (a[0]*b[0] % P, [(a[0]*b[1][i]+a[1][i]*b[0]) % P for i in n],
            [[(a[0]*b[2][i][j]+a[2][i][j]*b[0]+a[1][i]*b[1][j]+a[1][j]*b[1][i]) % P for j in n] for i in n])


def power_sum(vectors, k, y):
    n = range(len(y))
    value, first, second = 0, [0 for _ in n], [[0 for _ in n] for _ in n]
    for v in vectors:
        s = sum(a*b for a, b in zip(v, y)) % P
        low = pow(s, k-2, P)
        value += low*s*s
        for a in n:
            if v[a]:
                first[a] += k*low*s*v[a]
                t = k*(k-1)*low*v[a] % P
                for b in n:
                    second[a][b] += t*v[b]
    return value % P, [x % P for x in first], [[x % P for x in row] for row in second]


def solutions(name, last):
    """Numbers of invariant polynomials of degree d <= last whose second derivatives commute with all c_g."""
    rng, g = random.Random(name), gram(name)
    n, roots, special = len(g), positive_roots(g), None
    kind = name[0]
    if name == "E8" or name == "F4":             # (long) roots
        top = max(sum(r[i]*r[j]*g[i][j] for i in range(n) for j in range(n)) for r in roots)
        vectors = [r for r in roots if sum(r[i]*r[j]*g[i][j] for i in range(n) for j in range(n)) == top]
    else:                                        # the smallest representation
        vectors = orbit(g, fundamental(g, n-1 if kind == "E" else 0))
        if kind in "BCDG" or name in ("E7", "A1"):
            vectors = [v for v in vectors if next(x for x in v if x) > 0]
    vectors = [tuple(residue(x) for x in v) for v in vectors]
    degrees = [e+1 for e in exponents(name)[1]]
    if kind == "D":                              # the product of the n vectors replaces one power sum
        special = degrees.index(n)
    out = {}
    for d in range(2, last+1):
        words = []

        def extend(i, left, word):
            if i == n:
                if not left:
                    words.append(word)
                return
            for e in range(left//degrees[i]+1):
                extend(i+1, left-e*degrees[i], word+(e,))

        extend(0, d, ())
        if not words:
            continue
        rows = [{} for _ in words]
        for point in range(len(words)+4):
            y = [rng.randrange(1, P) for _ in range(n)]
            jets = [power_sum(vectors, k, y) for k in degrees]
            if special is not None:
                jet = (1, [0]*n, [[0]*n for _ in range(n)])
                for v in vectors:
                    jet = product(jet, (sum(a*b for a, b in zip(v, y)) % P, list(v), [[0]*n for _ in range(n)]))
                jets[special] = jet
            direction = [rng.randrange(P) for _ in range(n)]
            c = [[0]*n for _ in range(n)]
            for r in roots:
                s = sum(a*b for a, b in zip(direction, r))*pow(sum(a*b for a, b in zip(r, y)) % P, P-2, P) % P
                for a in range(n):
                    for b in range(n):
                        c[a][b] += s*r[a]*r[b]
            c = [[sum(c[a][k]*g[k][b] for k in range(n)) % P for b in range(n)] for a in range(n)]
            for row, word in zip(rows, words):
                jet = (1, [0]*n, [[0]*n for _ in range(n)])
                for i, e in enumerate(word):
                    for _ in range(e):
                        jet = product(jet, jets[i])
                x = [[sum(c[a][k]*jet[2][k][b] for k in range(n)) for b in range(n)] for a in range(n)]
                for a in range(n):
                    for b in range(a):
                        row[point, a, b] = x[a][b]-x[b][a]
        count = len(words)-rank(rows)
        if count:
            out[d] = count
    return out


# ---- 2. the charge on words with one derivative on each ghost ------------------------------------------------------------------

def times(a, b):
    """Product in the odd letters, a bit mask, and at most one derivative of beta."""
    out = {}
    for (x, s), c in a.items():
        for (y, t), d in b.items():
            if not x & y:
                n, z = 0, x >> 1
                while z:
                    n += bin(z & y).count("1")
                    z >>= 1
                k = (x | y, max(s, t))
                out[k] = (out.get(k, 0)+(-c*d if n & 1 else c*d)) % P
    return out


def add(a, b, f=1):
    for k, c in b.items():
        a[k] = (a.get(k, 0)+f*c) % P


def closed(task):
    """SU(N), 2k ghosts, b letters beta: dimensions of the words, of the closed ones, and of the products of bilinears (4)."""
    N, k, b, points = task
    rng, ell = random.Random(str(task)), N-1
    diagonal = [[int(i == a) for a in range(ell)] for i in range(ell)]+[[-1]*ell]
    perms = list(itertools.permutations(range(N)))
    pairs = list(itertools.combinations_with_replacement(range(N), 2))

    def odd(kind, v):
        return {(1 << (kind*ell+a), -1): x % P for a, x in enumerate(v) if x % P}

    def slope(i, v):
        return {(0, i*ell+a): x % P for a, x in enumerate(v) if x % P}

    def move(s, q):
        return tuple(sorted(tuple(sorted((s[x], s[y]))) for x, y in q))

    seeds = set()                                # orbits of a monomial in x_1, ..., x_N times a product of eps^{ij} g_i^a g_j^b
    inverse = [tuple(sorted(range(N), key=s.__getitem__)) for s in perms]
    for e in itertools.product(range(b+1), repeat=N):
        if sum(e) == b and list(e) == sorted(e):
            stabilizer = [(s, t) for s, t in zip(perms, inverse) if all(e[s[i]] == e[i] for i in range(N))]
            for q in itertools.combinations_with_replacement(pairs, k):
                seeds.add((e, min(move(t, q) for s, t in stabilizer)))
    seeds = sorted(seeds)
    good = [m for m in range(b+1) if (m+1) % N]
    factors = [m for m in itertools.combinations_with_replacement(good, k) if sum(m) == b]
    value, image, special = [{} for _ in seeds], [{} for _ in seeds], [{} for _ in factors]
    for point in range(points):
        y = [rng.randrange(1, P) for _ in range(ell)]
        x = [sum(m*c for m, c in zip(row, y)) % P for row in diagonal]
        ghost = [(odd(0, row), odd(1, row)) for row in diagonal]
        d_ghost, d_beta = [({}, {}) for _ in range(N)], [{} for _ in range(N)]
        for i in range(N):
            for j in range(i+1, N):
                v = [p-q for p, q in zip(diagonal[i], diagonal[j])]
                u = pow((x[i]-x[j]) % P, P-2, P)
                g1, g2, g11, g12, g22 = (odd(kind, v) for kind in range(5))
                one, two = times(g11, g2), times(g12, g2)
                add(one, times(g1, g12))
                add(two, times(g1, g22))
                for i_, t in ((0, one), (1, two)):
                    add(t, times(slope(i_, v), times(g1, g2)), -u)
                three = times(slope(0, v), g2)
                add(three, times(slope(1, v), g1), -1)
                for a, sign in ((i, 1), (j, -1)):
                    add(d_ghost[a][0], one, sign*u)
                    add(d_ghost[a][1], two, sign*u)
                    add(d_beta[a], three, -sign*u)
        memory = {}

        def word(q):
            if q not in memory:
                total, change = {}, {}
                for choice in itertools.product((0, 1), repeat=k):
                    letters = [z for (a, c), s in zip(q, choice) for z in (((0, c), (1, a)) if s else ((0, a), (1, c)))]
                    for m in range(-1, 2*k):     # m = -1: the word itself, else the charge on the letter m
                        w = {(0, -1): 1}
                        for n, (i, a) in enumerate(letters):
                            w = times(w, d_ghost[a][i] if n == m else ghost[a][i])
                        add(total if m < 0 else change, w, -1 if m >= 0 and m & 1 else 1)
                memory[q] = total, change
            return memory[q]

        for n, (e, q) in enumerate(seeds):
            total, change = {}, {}
            for s, t in zip(perms, inverse):
                power = [e[s[i]] for i in range(N)]
                w, dw = word(move(t, q))
                v = 1
                for i in range(N):
                    v = v*pow(x[i], power[i], P) % P
                add(total, w, v)
                add(change, dw, v)
                for i in range(N):
                    if power[i]:
                        f = power[i]
                        for m in range(N):
                            f = f*pow(x[m], power[m]-(m == i), P) % P
                        add(change, times(d_beta[i], w), f)
            value[n].update({(point, *key): c for key, c in total.items()})
            image[n].update({(point, *key): c for key, c in change.items()})
        bilinear = {}
        for m in good:                           # second derivatives of F_d, d = m+2, from the exponents in (3)
            power, out = Fraction(m+1, N), {}
            weight = [Fraction(1)]
            for i in range(m+2):
                weight.append(weight[-1]*(i-power)/(i+1))
            weight = [residue(w) for w in weight]
            for e in itertools.product(range(m+3), repeat=N):
                if sum(e) != m+2:
                    continue
                for a, c in itertools.product(range(N), repeat=2):
                    f = e[a]*(e[c]-(a == c))
                    if f:
                        for i in range(N):
                            f = f*weight[e[i]]*pow(x[i], e[i]-(i == a)-(i == c), P) % P
                        out[a, c] = (out.get((a, c), 0)+f) % P
            bilinear[m] = {}
            for (a, c), f in out.items():
                add(bilinear[m], times(ghost[a][0], ghost[c][1]), f)
        for n, ms in enumerate(factors):
            w = {(0, -1): 1}
            for m in ms:
                w = times(w, bilinear[m])
            special[n].update({(point, *key): c for key, c in w.items()})
    words = rank(value)
    return words, words-rank(image), rank(special), rank(value+special) == words


def series(N, k, last):
    """Coefficients of (1-t^(N-k)) / ((1-t^N)(1-t)...(1-t^k))."""
    s = [1]+[0]*last
    for i in [*range(1, k+1), N]:
        for a in range(i, last+1):
            s[a] += s[a-i]
    return [s[a]-(s[a-N+k] if a >= N-k else 0) for a in range(last+1)]


# ---- 3. the index --------------------------------------------------------------------------------------------------------------

def index(N, w):
    """Constant term at p^w q^w: Weyl density times prod_m det(1 - p^m Ad) det(1 - q^m Ad). Integers."""
    ell = N-1
    up = [tuple(int(i <= k < j) for k in range(ell)) for i in range(N) for j in range(i+1, N)]
    every = up+[tuple(-a for a in r) for r in up]+[(0,)*ell]*ell

    def expand(start):
        poly = {((0,)*ell, 0): 1}
        for m, r in [(0, r) for r in start]+[(m, r) for m in range(1, w+1) for r in every]:
            out = dict(poly)
            for (x, i), c in poly.items():
                if i+m <= w:
                    key = (tuple(a+b for a, b in zip(x, r)), i+m)
                    out[key] = out.get(key, 0)-c
            poly = {key: c for key, c in out.items() if c}
        return {x: c for (x, i), c in poly.items() if i == w}

    left, right = expand(up), expand([])
    return sum(c*right.get(tuple(-a for a in x), 0) for x, c in left.items())


def cores(N, last):
    """Numbers of N-cores: prod_n (1-x^(N n))^N / (1-x^n)."""
    s = [1]+[0]*last
    for n in range(1, last+1):
        for a in range(n, last+1):
            s[a] += s[a-n]
    for n in range(1, last//N+1):
        for _ in range(N):
            for a in range(last, N*n-1, -1):
                s[a] -= s[a-N*n]
    return s


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--long", action="store_true")
    args = parser.parse_args()
    ranges = {"A1": 14, "A2": 16, "A3": 16, "A4": 14, "A5": 14, "B2": 18, "B3": 16, "B4": 16, "C3": 16, "C4": 16, "D4": 16,
              "D5": 16, "D6": 14, "G2": 26, "F4": 20, "E6": 18, "E7": 20, "E8": 20}
    if args.long:
        ranges.update({"A5": 20, "A6": 17, "B4": 26, "C4": 26, "D5": 26, "D6": 22, "D7": 20, "G2": 40, "F4": 32, "E6": 30, "E7": 38,
                       "E8": 62})
    tasks = [(2, 1, b, 3) for b in range(9)]+[(3, 1, b, 4) for b in range(10)]+[(3, 2, b, 4) for b in range(10)]
    tasks += [(4, 1, b, 5) for b in range(9)]+[(4, 2, b, 4) for b in range(6)]+[(4, 3, b, 4) for b in range(5)]
    if args.long:
        tasks += [(4, 2, b, 5) for b in range(6, 11)]+[(4, 3, b, 6) for b in range(5, 8)]
        tasks += [(5, 1, b, 5) for b in range(8)]+[(5, 2, b, 4) for b in range(7)]+[(5, 3, b, 3) for b in range(5)]
    with ProcessPoolExecutor(args.jobs) as pool:
        first = {name: pool.submit(solutions, name, last) for name, last in ranges.items()}
        second = {task: pool.submit(closed, task) for task in tasks}
        for name, future in first.items():
            coxeter, ex = exponents(name)
            want = {}
            for e in ex:
                for d in range(e+1, ranges[name]+1, coxeter):
                    want[d] = want.get(d, 0)+1
            ok(future.result() == dict(sorted(want.items())), f"{name}: solutions of (1) of degree d <= {ranges[name]} are at d-1 = "
               + ", ".join(map(str, ex))+f" modulo {coxeter}")
        for N, k in sorted({task[:2] for task in tasks}):
            found = [(task[2], future.result()) for task, future in second.items() if task[:2] == (N, k)]
            want = series(N, k, len(found))
            numbers = [c for b, (_, c, _, _) in found]
            ok(all(c == want[b] for b, (_, c, _, _) in found), f"SU({N}), {2*k} ghosts, b = 0, 1, ...: closed words {numbers}, formula (5)")
            ok(all(c == s and inside for b, (_, c, s, inside) in found), f"SU({N}), {2*k} ghosts: they are the span of the products of (4)")
    for N, last in ((2, 8), (3, 8), (4, 6), (5, 4)):
        ok([index(N, w) for w in range(last+1)] == cores(N, last), f"SU({N}): index = number of N-cores through w = {last}")
    for N in range(2, 25):
        total = [sum(series(N, k, w-k)[w-k] for k in range(min(N-1, w)+1)) for w in range(N+4)]
        excess = [a-b for a, b in zip(total, cores(N, N+3))]
        if any(excess[:N+2]) or (N > 2 and excess[N+2] != 1) or (N > 3 and excess[N+3] != 2):
            raise SystemExit(f"FAIL excess for N = {N}")
    print("PASS formula (5) minus the index: 0 for w <= N+1, 1 at N+2 for N >= 3, 2 at N+3 for N >= 4, N <= 24")
    print("PASS all")


if __name__ == "__main__":
    main()
