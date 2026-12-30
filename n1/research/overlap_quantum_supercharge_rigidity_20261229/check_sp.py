"""Sp(4) and Sp(6): a class at p^(n+3) q^(n+3) with one letter b that is not a polynomial in the single-trace classes. See classical.md, §5.

    python3 -I -B check_sp.py               # about a minute, needs g++
    python3 -I -B check_sp.py --page        # also the one-loop page of Sp(4) at w = 5 in full colour, minutes with --threads 24

1. Exact: the signed number of tree classes with one letter b, from characters (signed_sp.cpp).
2. Exact: the products of jets of S and J_i on the Cartan subalgebra, ranks over the rational numbers. All have an odd number of
   ghosts. Their number exceeds minus the signed number by one, so there is a class with an even number of ghosts.
3. The full-colour program symplectic.cpp, ranks modulo a prime: Sp(2) against SU(2), and the pages of Sp(4).
"""
import argparse
import subprocess
import tempfile
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path


def times(a, b):
    """Words: (ghosts in order, letters b in order); a letter is (copy, derivatives)."""
    out = {}
    for (x, u), c in a.items():
        for (y, v), d in b.items():
            if set(x) & set(y):
                continue
            z = x+y
            sign = (-1)**sum(z[i] > z[j] for j in range(len(z)) for i in range(j))
            key = tuple(sorted(z)), tuple(sorted(u+v))
            out[key] = out.get(key, 0)+sign*c*d
    return {k: c for k, c in out.items() if c}


def jet_s(n, p, q):
    out = {}
    for a in range(n):
        for i in range(p+1):
            for j in range(q+1):
                x, y, c = (a, i+1, j), (a, p-i, q-j+1), comb(p, i)*comb(q, j)
                if x != y:
                    key, c = (((x, y), ()), c) if x < y else (((y, x), ()), -c)
                    out[key] = out.get(key, 0)+c
    return {k: c for k, c in out.items() if c}


def jet_j(n, t, p, q):
    return {(((a, i+(t == 0), j+(t == 1)),), ((a, p-i, q-j),)): comb(p, i)*comb(q, j)
            for a in range(n) for i in range(p+1) for j in range(q+1)}


def rank(rows):
    pivots = {}
    for row in rows:
        row = {k: Fraction(c) for k, c in row.items()}
        while row:
            k = min(row)
            f = row[k]
            if k not in pivots:
                pivots[k] = {a: c/f for a, c in row.items()}
                break
            for a, c in pivots[k].items():
                t = row.get(a, 0)-f*c
                if t:
                    row[a] = t
                else:
                    del row[a]
    return len(pivots)


def dimension(task):
    """Dimension of the span of J_i and s factors S, all with derivatives, at p^u q^v on n copies."""
    n, u, v, s = task
    jets, rows = [(p, q) for p in range(u) for q in range(v)], []
    for t in (0, 1):
        for p in range(u):
            for q in range(v):
                x, y = u-(p+1+(t == 0)), v-(q+1+(t == 1))
                for c in combinations_with_replacement(jets, s) if x >= 0 and y >= 0 else ():
                    if sum(i+1 for i, _ in c) == x and sum(j+1 for _, j in c) == y:
                        e = jet_j(n, t, p, q)
                        for z in c:
                            e = times(e, jet_s(n, *z))
                        if e:
                            rows.append(e)
    return rank(rows)


def run(program, *args, threads=8):
    return subprocess.run([str(program), *map(str, args)], check=True, capture_output=True, text=True,
                          env={"OMP_NUM_THREADS": str(threads), "OMP_WAIT_POLICY": "passive"}).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--page", action="store_true")
    parser.add_argument("--threads", type=int, default=8)
    a = parser.parse_args()
    good, here = True, Path(__file__).resolve().parent

    def ok(value, what):
        nonlocal good
        good &= bool(value)
        print("PASS" if value else "FAIL", what, flush=True)

    with tempfile.TemporaryDirectory() as folder, ProcessPoolExecutor(6) as pool:
        for name in ("signed_sp", "symplectic", "colour"):
            subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-o", f"{folder}/{name}", str(here/f"{name}.cpp")], check=True)
        signed = {n: pool.submit(run, f"{folder}/signed_sp", n, n+3, 1) for n in (2, 3)}
        ranks = {(n, s, k): pool.submit(dimension, (n, n+3+k, n+3-k, s)) for n in (2, 3) for s in range(n+3) for k in (0, 1)}
        for n in (2, 3):
            number = int(signed[n].result().split()[1])
            seen = [ranks[n, s, 0].result()-ranks[n, s, 1].result() for s in range(n+3)]
            ok(sum(seen)+number == 1, f"Sp({2*n}) at p^{n+3} q^{n+3}, one letter b: signed number {number}, products with 1, 3, 5, ... "
               f"ghosts on the Cartan subalgebra {seen}")
        table = {}
        for w in (3, 4):
            ok(run(f"{folder}/symplectic", 2, w, w) == run(f"{folder}/colour", 2, w, w), f"Sp(2) = SU(2) in full colour at w = {w}")
        for w, page in ((2, {(4, 0): 1}), (3, {(2, 2): 1}), (4, {(4, 2): 1}))+((5, {(2, 4): 1, (6, 1): 1}),)*a.page:
            rows = [[int(x) for x in line.split()] for line in run(f"{folder}/symplectic", 4, w, w, threads=a.threads).splitlines()]
            table = {(r, b): (tree, seen) for r, b, _, tree, seen, _ in rows}
            by_b = [sum((-1)**r*t for (r, b), (t, _) in table.items() if b == c) for c in range(w+1)]
            ok(by_b == [int(x) for x in run(f"{folder}/signed_sp", 2, w, w).split()], f"Sp(4), w = {w}: signed numbers of tree classes {by_b}")
            ok({(r, b): p for r, b, _, _, _, p in rows if p} == page, f"Sp(4), w = {w}: one-loop page (ghosts, b) {page}")
            hidden = {k: t for k, (t, s) in table.items() if t != s}
            ok(hidden == ({(6, 1): 1} if w == 5 else {}), f"Sp(4), w = {w}: classes not seen on the Cartan subalgebra {hidden}")
    print("PASS all" if good else "FAIL")
    return 0 if good else 1


if __name__ == "__main__":
    raise SystemExit(main())
