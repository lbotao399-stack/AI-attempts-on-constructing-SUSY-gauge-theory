"""SU(3): the tree cohomology and the one-loop page in full colour, compared with the lists, the walls and the index. See su3.md.

The first part is exact: integers and rational numbers. The rest are ranks modulo a prime, by colour.cpp, lists3.cpp and walls.cpp.
"""

import argparse
import os
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOTS = [(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)]
# signed numbers of classes at (w,w), from the constant term in index(), for w = 0, 1, ..., 8
INDEX = [1, 1, 2, 0, 2, 1, 2, 0, 1]
# the one-loop page of SU(3) at (w,w): numbers (r, b) of ghosts and of letters b
PAGE = {1: {(2, 0): 1}, 2: {(4, 0): 1, (2, 1): 1}, 3: {}, 4: {(4, 2): 1, (2, 3): 1},
        5: {(7, 0): 1, (4, 3): 1, (2, 4): 1}, 6: {(6, 1): 1, (4, 4): 1}}
# tree classes that are highest weights of the rotations and are not seen by the lists
EXTRA = {(5, 5): {(7, 0): 1}, (5, 6): {(7, 0): 1, (6, 1): 1}, (6, 6): {(6, 1): 2, (5, 2): 1}}
# beyond, on the Cartan subalgebra: one-loop classes, and exact signed number of tree classes minus the number from R, by b
WALLS = {(7, 7): ({(2, 6): 1, (4, 5): 1, (7, 2): 1}, {0: -1}), (7, 8): ({}, {0: -1, 1: 1}),
         (8, 8): ({(2, 7): 1, (4, 6): 2, (7, 3): 2, (9, 0): 1}, {1: 2, 2: -1})}
# the classes with rho = 0 that remain on the one-loop page
HIDDEN = {7: {(9, 0): 1}, 8: {(8, 1): 1}}
# SU(2), for comparison with physical.md
PAGE2 = {2: {}, 3: {(2, 2): 1}, 4: {}, 5: {(5, 1): 1, (2, 4): 1}, 6: {(4, 2): 1}}


def ok(value, what):
    if not value:
        sys.exit("FAIL "+what)
    print("PASS", what, flush=True)


def index(w, letters=True):
    """Signed number of singlets at the weight (w,w), without letters b or with them. Integer arithmetic."""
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
    # with the letters b all factors with m, n > 0 cancel between c and b
    for m in range(w+1):
        for n in range(w+1):
            if m+n and not (letters and m and n):
                for x, y in ROOTS+[(0, 0)]*2:
                    poly = times(poly, m, n, x, y)
    value = poly.get((w, w, 0, 0), 0)
    if value % 6:
        sys.exit("FAIL index")
    return value//6


def wedge(a, b):
    out = {}
    for u, c in a.items():
        for v, d in b.items():
            if set(u) & set(v):
                continue
            t, s = list(u+v), 1
            for i in range(1, len(t)):
                j = i
                while j and t[j-1] > t[j]:
                    t[j-1], t[j] = t[j], t[j-1]
                    s, j = -s, j-1
            out[tuple(t)] = out.get(tuple(t), 0)+s*c*d
    return {k: v for k, v in out.items() if v}


def products_of_s(w):
    """Rank over Q, on the Cartan subalgebra, of the products of jets of S at the weight (w,w), by the number of ghosts."""
    jets = {}
    for m in range(w):
        for n in range(w):                   # the coefficient of z^m w^n in  sum_k d_1 g_k d_2 g_k,  g_3 = -g_1-g_2
            s = {}
            for i in range(m+1):
                for j in range(n+1):
                    x, y = (i+1, j), (m-i, n-j+1)
                    for k, l, h in ((0, 0, 2), (1, 1, 2), (0, 1, 1), (1, 0, 1)):
                        u, v = (k,)+x, (l,)+y
                        if u != v:
                            key, sign = ((u, v), 1) if u < v else ((v, u), -1)
                            s[key] = s.get(key, 0)+sign*x[0]*y[1]*h
            jets[m+1, n+1] = {k: v for k, v in s.items() if v}
    keys, rank, pivots = sorted(jets), Counter(), {}

    def reduce(row, ghosts):
        row = {k: Fraction(v) for k, v in row.items()}
        while row:
            k = min(row)
            if k not in pivots:
                pivots[k] = {a: b/row[k] for a, b in row.items()}
                rank[ghosts] += 1
                return
            f = row[k]
            for a, b in pivots[k].items():
                row[a] = row.get(a, 0)-f*b
                if not row[a]:
                    del row[a]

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


def signed(classes):
    return sum((-1)**r*n for (r, b), n in classes.items())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--last", type=int, default=5, help="largest w of the full-colour pages at (w,w)")
    parser.add_argument("--walls", type=int, default=0, help="7 or 8: also p^w q^w up to this w, on the Cartan subalgebra")
    parser.add_argument("--threads", type=int, default=os.cpu_count())
    args = parser.parse_args()

    last = max(6, args.walls)
    ok([index(w) for w in range(last+1)] == INDEX[:last+1], f"index of SU(3) through p^{last} q^{last}: "+str(INDEX[:last+1]))
    number, independent = index(5, letters=False), products_of_s(5)
    ok(number == 15 and independent == {2: 1, 4: 8, 6: 7},
       "at p^5 q^5 without letters b: signed number of classes 15, but 16 independent products of jets of S, so an odd class exists")
    ok(index(4, letters=False) == sum(products_of_s(4).values()) == 7, "at p^4 q^4 the two numbers agree")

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
            got, here, above = table(colour, 3, u, v)[0], table(lists, u, v)[0], table(lists, u-1, v+1)[0] if u > 1 else {}
            tree, visible, loop = (nonzero({k: x[i] for k, x in got.items()}) for i in (1, 2, 3))
            seen, page = ({k: here.get(k, (0, 0))[i]-above.get(k, (0, 0))[i] for k in set(here) | set(above)} for i in (0, 1))
            more = nonzero({k: tree.get(k, 0)-seen.get(k, 0) for k in set(tree) | set(seen)})
            where = f"SU(3) at p^{u} q^{v}: "
            ok(more == EXTRA.get((u, v), {}), where+"tree classes are those of the lists"+(f" and {more}" if more else ""))
            ok(visible == tree, where+"the restriction to the Cartan subalgebra is injective")
            ok(loop == (PAGE[u] if u == v else {}), where+f"one-loop classes {loop}")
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
            ok(nonzero(missing) == difference, where+f"exact signed number of tree classes minus the number from R, by b: {difference}")
            if u == v:
                ok(signed(loop)+signed(HIDDEN[u]) == INDEX[u], where+f"agrees with the index together with {HIDDEN[u]}")
    print("PASS all")


if __name__ == "__main__":
    main()
