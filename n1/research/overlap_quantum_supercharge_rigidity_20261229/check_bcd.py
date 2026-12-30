"""Closed words with 2k ghosts for the types B, C and D, by linear algebra from the charge itself. See exponents.md, Theorem L.

    python3 -I -B check_bcd.py --jobs 16         # about a minute

The words are products of k scalar pairs eps^{ij} g_i^a g_j^c and a monomial in beta, summed over the Weyl group. The charge is
evaluated at random points modulo a prime. This uses none of the steps of the proof.
"""
import argparse
import itertools
import random
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parent))
from check_exponents import P, add, rank, times  # noqa: E402


def closed(task):
    """Dimension of the invariant words and of the closed ones. The short or long roots of B and C have square 1 or 4."""
    kind, n, k, b, points = task
    rng, square = random.Random(str(task)), {"B": 1, "C": 4, "D": 0}[kind]
    perms = list(itertools.permutations(range(n)))
    pairs = list(itertools.combinations_with_replacement(range(n), 2))

    def allowed(e, q):                           # invariance under the sign changes
        parity = {(e[a]+sum((x == a)+(y == a) for x, y in q)) % 2 for a in range(n)}
        return parity == {0} or (kind == "D" and parity == {1})

    def move(s, q):
        return tuple(sorted(tuple(sorted((s[x], s[y]))) for x, y in q))

    seeds = set()
    for e in itertools.product(range(b+1), repeat=n):
        if sum(e) == b and list(e) == sorted(e):
            stabilizer = [s for s in perms if all(e[s[i]] == e[i] for i in range(n))]
            for q in itertools.combinations_with_replacement(pairs, k):
                if allowed(e, q):
                    seeds.add((e, min(move(s, q) for s in stabilizer)))
    seeds = sorted(seeds)
    if not seeds:
        return 0, 0
    roots = [([int(c == i)+s*int(c == j) for c in range(n)], 1) for i in range(n) for j in range(i+1, n) for s in (1, -1)]
    if square:
        roots += [([int(c == i) for c in range(n)], square) for i in range(n)]

    def odd(what, v):
        return {(1 << (what*n+a), -1): x % P for a, x in enumerate(v) if x % P}

    def slope(i, v):
        return {(0, i*n+a): x % P for a, x in enumerate(v) if x % P}

    unit = [[int(i == a) for a in range(n)] for i in range(n)]
    ghost = [(odd(0, v), odd(1, v)) for v in unit]
    value, image = [{} for _ in seeds], [{} for _ in seeds]
    for point in range(points):
        x = [rng.randrange(1, P) for _ in range(n)]
        d_ghost, d_beta = [({}, {}) for _ in range(n)], [{} for _ in range(n)]
        for v, norm in roots:
            u = pow(sum(c*y for c, y in zip(v, x)) % P, P-2, P)
            g1, g2, g11, g12, g22 = (odd(what, v) for what in range(5))
            one, two = times(g11, g2), times(g12, g2)
            add(one, times(g1, g12))
            add(two, times(g1, g22))
            for i, t in ((0, one), (1, two)):
                add(t, times(slope(i, v), times(g1, g2)), -u)
            three = times(slope(0, v), g2)
            add(three, times(slope(1, v), g1), -1)
            for a in range(n):
                if v[a]:
                    add(d_ghost[a][0], one, v[a]*norm*u)
                    add(d_ghost[a][1], two, v[a]*norm*u)
                    add(d_beta[a], three, -v[a]*norm*u)
        memory = {}

        def word(q):
            if q not in memory:
                total, change = {}, {}
                for choice in itertools.product((0, 1), repeat=k):
                    letters = [z for (a, c), s in zip(q, choice) for z in (((0, c), (1, a)) if s else ((0, a), (1, c)))]
                    for m in range(-1, 2*k):
                        w = {(0, -1): 1}
                        for j, (i, a) in enumerate(letters):
                            w = times(w, d_ghost[a][i] if j == m else ghost[a][i])
                        add(total if m < 0 else change, w, -1 if m >= 0 and m & 1 else 1)
                memory[q] = total, change
            return memory[q]

        for number, (e, q) in enumerate(seeds):
            total, change = {}, {}
            for s in perms:                      # the variable x_i becomes x_{s(i)}
                power = [0]*n
                for i in range(n):
                    power[s[i]] = e[i]
                w, dw = word(move(s, q))
                v = 1
                for i in range(n):
                    v = v*pow(x[i], power[i], P) % P
                add(total, w, v)
                add(change, dw, v)
                for i in range(n):
                    if power[i]:
                        add(change, times(d_beta[i], w), power[i]*v*pow(x[i], P-2, P) % P)
            value[number].update({(point, *key): c for key, c in total.items()})
            image[number].update({(point, *key): c for key, c in change.items()})
    words = rank(value)
    return words, words-rank(image)


def times_series(a, b, last):
    return [sum(a[i]*b[j-i] for i in range(j+1)) for j in range(last+1)]


def geometric(step, last):
    return [int(i % step == 0) for i in range(last+1)]


def formula(kind, n, k, last):
    even = geometric(1, 0)+[0]*last
    for i in range(1, k+1):
        even = times_series(even, geometric(2*i, last), last)
    if kind != "D":
        return even
    if k == n:                                   # the Pfaffian times the invariants of the sign changes
        pfaffian = [0]*n+even
    else:
        pfaffian = geometric(2*n-2, last)        # one bilinear of Pfaffian type, times k-1 others
        for i in range(1, k):
            pfaffian = times_series(pfaffian, geometric(2*i, last), last)
        pfaffian = [0]*(n-2)+pfaffian
    return [x+y for x, y in zip(even, pfaffian)]


POINTS = 8                       # enough to separate all words in the cases below
CASES = {("B", 2, 1): 10, ("B", 2, 2): 8, ("C", 2, 1): 10, ("C", 2, 2): 8, ("B", 3, 1): 8, ("B", 3, 2): 8, ("B", 3, 3): 6,
         ("C", 3, 1): 8, ("C", 3, 2): 8, ("C", 3, 3): 6, ("B", 4, 1): 6, ("B", 4, 2): 6, ("B", 4, 3): 4, ("C", 4, 2): 6, ("C", 4, 3): 4,
         ("D", 3, 1): 9, ("D", 3, 2): 9, ("D", 3, 3): 7, ("D", 4, 1): 8, ("D", 4, 2): 8, ("D", 4, 3): 5, ("D", 5, 1): 5, ("D", 5, 2): 5}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=8)
    parser.add_argument("--case", nargs=5, metavar=("TYPE", "n", "k", "b", "points"), help="print one count and the formula")
    a = parser.parse_args()
    if a.case:
        kind, n, k, b, points = a.case[0], *map(int, a.case[1:])
        print(closed((kind, n, k, b, points)), formula(kind, n, k, b)[b])
        return 0
    good, tasks = True, [(*c, b, POINTS) for c, last in CASES.items() for b in range(last+1)]
    with ProcessPoolExecutor(a.jobs) as pool:
        jobs = {t: pool.submit(closed, t) for t in sorted(tasks, key=lambda t: (-t[1], -t[2], -t[3]))}
        for (kind, n, k), last in CASES.items():
            got = [jobs[kind, n, k, b, POINTS].result()[1] for b in range(last+1)]
            want = formula(kind, n, k, last)
            good &= got == want
            print("PASS" if got == want else "FAIL", f"{kind}_{n}, {2*k} ghosts, b = 0, 1, ...: closed words {got}"
                  + ("" if got == want else f", formula {want}"), flush=True)
    print("PASS all" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
