"""SU(3): the tree cohomology and the one-loop page in full colour, compared with the lists, the walls and the index. See su3.md.

The first part is exact: signed numbers of singlets are integers, and a rank modulo a prime is a lower bound for the rank over Q.
The rest are ranks modulo a prime, by colour.cpp, lists3.cpp and walls.cpp. By su3.md section 7 they prove the tables in full colour,
because no two entries that a lost rank could have raised together are free. The function certified() checks this.
"""

import argparse
import os
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from functools import cache
from math import factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
PRIME = 2**31-1
ROOTS = [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]
# signed numbers of classes at (w,w), from the constant term in index(), for w = 0, 1, ..., 8
INDEX = [1, 1, 2, 0, 2, 1, 2, 0, 1]
# the one-loop page of SU(3) at (w,w): numbers (r, b) of ghosts and of letters b
PAGE = {1: {(2, 0): 1}, 2: {(4, 0): 1, (2, 1): 1}, 3: {}, 4: {(4, 2): 1, (2, 3): 1},
        5: {(7, 0): 1, (4, 3): 1, (2, 4): 1}, 6: {(6, 1): 1, (4, 4): 1}}
# tree classes that are highest weights of the rotations and are not seen by the lists
EXTRA = {(5, 5): {(7, 0): 1}, (5, 6): {(7, 0): 1, (6, 1): 1}, (6, 6): {(6, 1): 2, (5, 2): 1}}
# beyond, on the Cartan subalgebra: one-loop classes, and exact signed number of tree classes minus the number from R, by b
WALLS = {(5, 7): ({}, {}), (6, 7): ({}, {}), (7, 7): ({(2, 6): 1, (4, 5): 1, (7, 2): 1}, {0: -1}), (7, 8): ({}, {0: -1, 1: 1}),
         (8, 8): ({(2, 7): 1, (4, 6): 2, (7, 3): 2, (9, 0): 1}, {1: 2, 2: -1})}
# the classes with rho = 0 that remain on the one-loop page
HIDDEN = {7: {(9, 0): 1}, 8: {(8, 1): 1}}
# SU(2), for comparison with physical.md
PAGE2 = {2: {}, 3: {(2, 2): 1}, 4: {}, 5: {(5, 1): 1, (2, 4): 1}, 6: {(4, 2): 1}}


# signed number of classes without letters b, and independent products of jets of S by ghosts
COUNTS = [(3, 4, 7, {2: 1, 4: 5, 6: 1}), (3, 5, 15, {2: 1, 4: 8, 6: 7}), (4, 5, 18, {2: 1, 4: 8, 6: 8, 8: 1}),
          (4, 6, 40, {2: 1, 4: 13, 6: 19, 8: 8})]


def ok(value, what):
    if not value:
        sys.exit("FAIL "+what)
    print("PASS", what, flush=True)


def index(w):
    """Signed number of SU(3) singlets at the weight (w,w). Integer arithmetic."""
    poly = {(0, 0, 0, 0): 1}

    def times(a, m, n, x, y):                # the factor 1 - p^m q^n e^(x,y)
        out = dict(a)
        for (i, j, s, t), c in a.items():
            if i+m <= w and j+n <= w:
                k = (i+m, j+n, s+x, t+y)
                out[k] = out.get(k, 0)-c
        return {k: c for k, c in out.items() if c}

    def over(a, m, n, x, y):                 # the factor 1/(1 - p^m q^n e^(x,y))
        out = dict(a)
        for i, j, s, t in sorted(a):
            c, k = a[i, j, s, t], (i+m, j+n, s+x, t+y)
            while k[0] <= w and k[1] <= w:
                out[k] = out.get(k, 0)+c
                k = (k[0]+m, k[1]+n, k[2]+x, k[3]+y)
        return {k: c for k, c in out.items() if c}

    for x, y in ROOTS:
        poly = times(poly, 0, 0, x, y)
    # all factors with m, n > 0 cancel between c and b
    for m in range(w+1):
        for n in range(w+1):
            if m+n and not (m and n):
                for x, y in ROOTS+[(0, 0)]*2:
                    poly = times(poly, m, n, x, y)
    value = poly.get((w, w, 0, 0), 0)
    if value % 6:
        sys.exit("FAIL index")
    return value//6


def partitions(n, largest=None):
    if not n:
        yield ()
    for k in range(min(n, largest or n), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,)+rest


@cache
def character(shape, cycles):
    """Character of the symmetric group, by removing rim hooks. The shape is given by its beta numbers."""
    if not cycles:
        return 1
    total = 0
    for x in shape:
        y = x-cycles[0]
        if y >= 0 and y not in shape:
            sign = (-1)**sum(y < z < x for z in shape)
            total += sign*character(tuple(sorted(set(shape)-{x} | {y})), cycles[1:])
    return total


def signed_numbers(n, w):
    """Signed numbers of SU(n) singlets without letters b at the weights (i,j) with i, j <= w, exact.

    They are the coefficients of p^i q^j in the average of prod det(1 - p^i q^j Ad g) over (i,j) != (0,0). For U(n) the product is
    exp(-sum_k X(p^k,q^k) |tr g^k|^2/k) with X = sum p^i q^j, and the average of prod |tr g^k|^2 over the parts k of a partition mu
    is the sum of chi(mu)^2 over the characters of the symmetric group with at most n rows.
    """
    places = [(i, j) for i in range(w+1) for j in range(w+1)]

    def times(a, b):
        out = {}
        for (i, j), x in a.items():
            for (k, l), y in b.items():
                if i+k <= w and j+l <= w:
                    out[i+k, j+l] = out.get((i+k, j+l), 0)+x*y
        return out

    total = Counter()
    for size in range(2*w+1):
        shapes = [tuple(sorted(x+n-1-i for i, x in enumerate(shape+(0,)*(n-len(shape))))) for shape in partitions(size) if len(shape) <= n]
        for mu in partitions(size):
            poly, order = {(0, 0): 1}, 1
            for k, m in Counter(mu).items():
                order *= k**m*factorial(m)
                for _ in range(m):
                    poly = times(poly, {(k*i, k*j): -1 for i, j in places if i+j and k*i <= w and k*j <= w})
            if poly:
                weight = Fraction(sum(character(shape, mu)**2 for shape in shapes), order)
                for place, x in poly.items():
                    total[place] += weight*x
    for i, j in places:                      # from U(n) to SU(n): divide by the product of 1 - p^i q^j
        if i+j:
            for k, l in places:
                if k >= i and l >= j:
                    total[k, l] += total[k-i, l-j]
    if any(x.denominator != 1 for x in total.values() if x):
        sys.exit("FAIL characters")
    return {k: int(x) for k, x in total.items() if x}


def without_b(n, w):
    return signed_numbers(n, w).get((w, w), 0)


def wedge(a, b):
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            if set(u) & set(v):
                continue
            t, s = list(u), 1
            for x in v:
                j = len(t)
                while j and t[j-1] > x:
                    j -= 1
                if (len(t)-j) & 1:
                    s = -s
                t.insert(j, x)
            out[tuple(t)] = (out.get(tuple(t), 0)+s*c*d) % PRIME
    return {k: v for k, v in out.items() if v}


def products_of_s(n, w):
    """Rank modulo a prime, on the Cartan subalgebra of SU(n), of the products of jets of S at the weight (w,w), by ghosts."""
    jets = {}
    for m in range(w):
        for k in range(w):                   # the coefficient of z^m w^k in  sum_i d_1 g_i d_2 g_i,  g_n = -(the sum of the others)
            s = {}
            for i in range(m+1):
                for j in range(k+1):
                    x, y = (i+1, j), (m-i, k-j+1)
                    for p in range(n-1):
                        for q in range(n-1):
                            u, v = (p,)+x, (q,)+y
                            if u != v:
                                key, sign = ((u, v), 1) if u < v else ((v, u), -1)
                                s[key] = (s.get(key, 0)+sign*x[0]*y[1]*(1+(p == q))) % PRIME
            jets[m+1, k+1] = {a: b for a, b in s.items() if b}
    keys, rank, pivots = sorted(jets), Counter(), {}

    def reduce(row, ghosts):
        row = dict(row)
        while row:
            k = min(row)
            if k not in pivots:
                inverse = pow(row[k], -1, PRIME)
                pivots[k] = {a: b*inverse % PRIME for a, b in row.items()}
                rank[ghosts] += 1
                return
            f = row[k]
            for a, b in pivots[k].items():
                value = (row.get(a, 0)-f*b) % PRIME
                if value:
                    row[a] = value
                else:
                    row.pop(a, None)

    def go(first, x, y, poly, ghosts):
        if not x and not y:
            reduce(poly, ghosts)
        for q in range(first, len(keys)):
            a, b = keys[q]
            if a <= x and b <= y:
                new = wedge(poly, jets[keys[q]])
                if new:
                    go(q, x-a, y-b, new, ghosts+2)

    go(0, w, w, {(): 1}, 0)
    return dict(sorted(rank.items()))


def table(program, *arguments):
    run = subprocess.run([str(program), *map(str, arguments)], capture_output=True, text=True)
    if run.returncode or "FAIL" in run.stdout:
        sys.exit("FAIL "+" ".join(map(str, arguments))+run.stdout[-200:]+run.stderr[-200:])
    lines = [x.split() for x in run.stdout.splitlines()]
    counts = {int(x[1]): int(x[2])-int(x[3]) for x in lines if x[0] == "count"}
    return {(int(r), int(b)): tuple(map(int, rest)) for r, b, *rest in lines if r != "count"}, counts


def nonzero(counts):
    return {k: v for k, v in counts.items() if v}


def certified(tree, seen, page):
    """No lost rank is possible: it would raise two neighbours at once, but one of them is zero or bounded below by the lists."""
    return (all(tree.get((r+1, b), 0) == 0 or tree[r, b] == seen.get((r, b), 0) or tree[r+1, b] == seen.get((r+1, b), 0) for r, b in tree)
            and not any((r+1, b-1) in page for r, b in page))


def signed(classes):
    return sum((-1)**r*n for (r, b), n in classes.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--first", type=int, default=1, help="leave out the full-colour pages at (u,v) with v below this")
    parser.add_argument("--last", type=int, default=5, help="largest w of the full-colour pages at (w,w)")
    parser.add_argument("--walls", type=int, default=0, help="7 or 8: also the places up to p^w q^w, on the Cartan subalgebra")
    parser.add_argument("--threads", type=int, default=os.cpu_count())
    args = parser.parse_args()

    last = max(6, args.walls)
    ok([index(w) for w in range(last+1)] == INDEX[:last+1], f"index of SU(3) through p^{last} q^{last}: "+str(INDEX[:last+1]))
    for n, w, number, independent in COUNTS:
        got, products = without_b(n, w), products_of_s(n, w)
        ok(got == number and products == independent, f"SU({n}) at p^{w} q^{w} without letters b: signed number of classes {number}, "
           f"{sum(products.values())} independent products of jets of S"+(", so an odd class exists" if sum(products.values()) > number else ""))

    os.environ["OMP_NUM_THREADS"] = str(args.threads)
    with tempfile.TemporaryDirectory() as folder:
        colour, lists, walls = (Path(folder)/x for x in ("colour", "lists3", "walls"))
        for program in (colour, lists, walls):
            source = HERE/(program.name+".cpp")
            subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-std=c++17", "-o", str(program), str(source)], check=True)
        for w, page in PAGE2.items():
            got = table(colour, 2, w, w)[0]
            ok(nonzero({k: v[3] for k, v in got.items()}) == page, f"SU(2) at p^{w} q^{w}: one-loop classes {page}")
        places = [(w, w) for w in range(1, args.last+1)]+[(w-1, w+1) for w in range(2, args.last)]+[(w-1, w) for w in range(2, args.last+1)]
        for u, v in sorted(places, key=sum):
            if v < args.first:
                continue
            got, here, above = table(colour, 3, u, v)[0], table(lists, u, v)[0], table(lists, u-1, v+1)[0] if u > 1 else {}
            tree, visible, loop = (nonzero({k: x[i] for k, x in got.items()}) for i in (1, 2, 3))
            seen, page = ({k: here.get(k, (0, 0))[i]-above.get(k, (0, 0))[i] for k in set(here) | set(above)} for i in (0, 1))
            more = nonzero({k: tree.get(k, 0)-seen.get(k, 0) for k in set(tree) | set(seen)})
            where = f"SU(3) at p^{u} q^{v}: "
            ok(more == EXTRA.get((u, v), {}), where+"tree classes are those of the lists"+(f" and {more}" if more else ""))
            ok(visible == tree, where+"the restriction to the Cartan subalgebra is injective")
            ok(loop == (PAGE[u] if u == v else {}), where+f"one-loop classes {loop}")
            ok(certified(tree, seen, loop), where+"no rank can have been lost, so the numbers hold over Q")
            if not more:
                ok(nonzero(page) == loop, where+"the same from formula (3) of localization.md on the lists")
            cartan, missing = table(walls, u, v)
            ok(nonzero({k: x[0] for k, x in cartan.items()}) == tree and nonzero({k: x[1] for k, x in cartan.items()}) == loop
               and not nonzero(missing), where+"the same tree classes and one-loop classes from the walls")
            if u == v:
                ok(signed(loop) == INDEX[u], where+"agrees with the index")
        for (u, v), (page, difference) in WALLS.items():
            if v > args.walls:
                continue
            cartan, missing = table(walls, u, v)
            loop = nonzero({k: x[1] for k, x in cartan.items()})
            where = f"SU(3) at p^{u} q^{v}, walls: "
            ok(loop == page, where+f"one-loop classes {loop}")
            ok(nonzero(missing) == difference, where+f"exact signed number of tree classes minus the number from R, by b: {difference or 0}")
            if u == v:
                ok(signed(loop)+signed(HIDDEN[u]) == INDEX[u], where+f"agrees with the index together with {HIDDEN[u]}")
    print("PASS all")


if __name__ == "__main__":
    main()
