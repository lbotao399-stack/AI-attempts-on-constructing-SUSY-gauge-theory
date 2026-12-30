"""SU(N): a tree class with an odd number of ghosts at p^(N+2) q^(N+2) without letters b, for every N >= 3. See su3.md, section 2.

    python3 -I -B check_sun.py              # half a minute with 8 processes

1. The products of N jets of S have at most one relation at this weight: exact ranks for N = 3 and a minor for all N >= 4.
2. The formula for the signed number of classes, against exact counts from characters of the symmetric group at all weights p^i q^j
   with i+j < 4N, i, j <= w.
3. The two numbers of the proof: at most 4 relations, and a signed number that is 5 less than the number of products.
"""
import argparse
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations_with_replacement, product
from pathlib import Path
from sys import path

path.insert(0, str(Path(__file__).resolve().parent))
from check_su3 import signed_numbers  # noqa: E402


def wedge(a, b):
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            if set(u) & set(v):
                continue
            word = u+v
            sign = (-1)**sum(word[i] > word[j] for j in range(len(word)) for i in range(j))
            word = tuple(sorted(word))
            out[word] = out.get(word, 0)+sign*c*d
    return {k: v for k, v in out.items() if v}


def jet(a):
    """Taylor coefficient of d_1 g d_2 g for one ghost g."""
    out = Counter()
    for i, j in product(range(a[0]+1), range(a[1]+1)):
        for word, c in wedge({((i+1, j),): i+1}, {((a[0]-i, a[1]-j+1),): a[1]-j+1}).items():
            out[word] += c
    return {k: v for k, v in out.items() if v}


def excesses(e, first=(0, 1)):
    """Partitions of the vector e into vectors other than zero."""
    if e == (0, 0):
        yield ()
    for a in product(range(e[0]+1), range(e[1]+1)):
        if a >= first:
            for rest in excesses((e[0]-a[0], e[1]-a[1]), a):
                yield (a,)+rest


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = min(row)
            if k not in pivots:
                pivots[k] = {a: b/row[k] for a, b in row.items()}
                break
            f = row[k]
            for a, b in pivots[k].items():
                row[a] = row.get(a, 0)-f*b
                if not row[a]:
                    del row[a]
    return len(pivots)


def system(n, e):
    """Rows: products of n jets of S = s_1+...+s_(n-1) at the weight (n,n)+e. Only the part with four ghosts in one copy and two in
    each other copy. The entries are linear in n for a fixed product."""
    rows = []
    for parts in excesses(e):
        if len(parts) > n:
            continue
        jets, row = Counter(parts), defaultdict(Fraction)
        jets[0, 0] = n-len(parts)
        for a, b in combinations_with_replacement(sorted(a for a in jets if jets[a]), 2):
            ways = Fraction(jets[a]*(jets[a]-1), 2) if a == b else Fraction(jets[a]*jets[b])
            if ways:
                rest = jets.copy()
                rest[a] -= 1
                rest[b] -= 1
                key = tuple(sorted(x for x in rest.elements() if x != (0, 0)))
                for word, c in wedge(jet(a), jet(b)).items():
                    row[key, word] += ways*c
        rows.append({k: v for k, v in row.items() if v})
    return rows


def determinant(m):
    m, value = [list(row) for row in m], Fraction(1)
    for i in range(len(m)):
        pivot = next((r for r in range(i, len(m)) if m[r][i]), None)
        if pivot is None:
            return Fraction(0)
        if pivot != i:
            m[i], m[pivot], value = m[pivot], m[i], -value
        value *= m[i][i]
        for r in range(i+1, len(m)):
            f = m[r][i]/m[i][i]
            m[r] = [x-f*y for x, y in zip(m[r], m[i])]
    return value


def minor():
    """An 8 x 8 minor of the 9 rows as a polynomial in n, by its differences at n = 4."""
    rows = system(20, (2, 2))
    chosen, reduced = [], []
    for i in range(1, 9):
        row = dict(rows[i])
        for k, r in reduced:
            f = row.get(k, 0)
            if f:
                row = {a: row.get(a, 0)-f*r.get(a, 0) for a in set(row) | set(r)}
        k = min(k for k, v in row.items() if v)
        reduced.append((k, {a: v/row[k] for a, v in row.items() if v}))
        chosen.append(k)
    # the degree is at most 8, so the differences beyond the eighth vanish; ten values also test this
    values = [determinant([[row.get(k, Fraction(0)) for k in chosen] for row in system(n, (2, 2))[1:]]) for n in range(4, 14)]
    differences = []
    while values:
        differences.append(values[0])
        values = [y-x for x, y in zip(values, values[1:])]
    return differences


def series(w, over, under):
    """Coefficients up to p^w q^w of the product of 1 - p^i q^j over the first list, divided by that over the second."""
    t = [[0]*(w+1) for _ in range(w+1)]
    t[0][0] = 1
    for i, j in over:
        for a in range(w, i-1, -1):
            for b in range(w, j-1, -1):
                t[a][b] -= t[a-i][b-j]
    for i, j in under:
        for a in range(i, w+1):
            for b in range(j, w+1):
                t[a][b] += t[a-i][b-j]
    return t


def formula(n, w):
    """Products of jets of S, and the first correction for finite n."""
    free = [(i, j) for i in range(1, w+1) for j in range(1, w+1)]
    products, shifted = series(w, [], free), series(w, [(2, 1), (1, 2)], [(1, 0), (0, 1), (2, 2)]+free)
    return products, [[shifted[i-n][j-n] if min(i, j) >= n else 0 for j in range(w+1)] for i in range(w+1)]


def compare(case):
    n, w = case
    exact, (products, correction) = signed_numbers(n, w), formula(n, w)
    places = [(i, j) for i in range(w+1) for j in range(w+1) if i+j < 4*n]
    return n, w, all(exact.get((i, j), 0) == products[i][j]-correction[i][j] for i, j in places)


def ok(value, what):
    if not value:
        raise SystemExit("FAIL "+what)
    print("PASS", what, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    rows = system(3, (2, 2))
    ok((len(rows), rank(rows)) == (8, 7), "N = 3: the products of 3 jets of S have at most one relation at p^5 q^5")
    d = minor()
    sign = 1 if d[0] > 0 else -1
    ok(d[0] and all(sign*x >= 0 for x in d) and not d[9], "N >= 4: 9 products of N jets, and a minor of size 8 with no zero at N = 4, 5, 6, ...: "
       "at most one relation")
    more = [sum(len(x) <= k for x in excesses((2-j, 2-j))) for j, k in ((1, 4), (2, 5))]
    ok(more == [2, 1], "there are 2 products of N+1 jets and 1 of N+2, so there are at most 4 relations")
    with ProcessPoolExecutor(args.jobs) as pool:
        for n, w, good in pool.map(compare, [(2, 5), (3, 8), (4, 8), (5, 9), (6, 9), (7, 9), (8, 10)]):
            ok(good, f"SU({n}): the formula for the signed number agrees with the exact one at all p^i q^j with i, j <= {w}, i+j < {4*n}")
    ok(formula(3, 5)[1][5][5] == 5, "the signed number at p^(N+2) q^(N+2) is 5 less than the number of products, for every N, so an odd class exists")
    print("PASS all")


if __name__ == "__main__":
    main()
