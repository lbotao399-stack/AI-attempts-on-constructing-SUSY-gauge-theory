"""Sp(2n): a class at p^(n+3) q^(n+3) with one letter b that is not a polynomial in the single-trace classes. See classical.md, §5.

    python3 -I -B check_sp.py               # about a minute, needs g++
    python3 -I -B check_sp.py --page        # also the one-loop page of Sp(4) at w = 5 in full colour, minutes with --threads 24

1. Exact: the signed number of tree classes with one letter b, from characters (signed_sp.cpp).
2. Exact: the products of jets of S and J_i on the Cartan subalgebra, ranks over the rational numbers. All have an odd number of
   ghosts. Their number exceeds minus the signed number by one, so there is a class with an even number of ghosts.
3. For all n: the matrix of step 1 of Proposition O, and formula (5) against the exact signed numbers for w <= 2n+1.
4. Proposition P: secondary.cpp finds that Y_2 is closed and not exact, and Sp(4) has no class in the places that the case n > 2 needs.
5. The charge squares to zero through two loops. With --page also the rank of the two-loop term at p^6 q^6 for Sp(4).
6. The full-colour program symplectic.cpp, ranks modulo a prime: Sp(2) against SU(2), and the pages of Sp(4).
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


def reduced_rank(u, v):
    """Rank of the products with n+1 factors on the component of step 1, divided by (n-l)!; independent of n >= 4."""
    jets, rows = [(p, q) for p in range(u+1) for q in range(v+1) if p+q], []
    for t in (0, 1):
        for p in range(u):
            for q in range(v):
                x, y = u-(p+1+(t == 0)), v-(q+1+(t == 1))
                for size in range(x+y+1) if x >= 0 and y >= 0 else ():
                    for c in combinations_with_replacement(jets, size):
                        if sum(i for i, _ in c) == x and sum(j for _, j in c) == y:
                            row = {}
                            for own, rest in [(c[i], c[:i]+c[i+1:]) for i in range(size)]+[((0, 0), c)]:
                                terms = {(): 1}
                                for z in rest:
                                    new = {}
                                    for m, f in terms.items():
                                        for (g, _), d in jet_s(1, *z).items():
                                            key = tuple(sorted(m+(g,)))
                                            new[key] = new.get(key, 0)+f*d
                                    terms = new
                                for a, f in times(jet_j(1, t, p, q), jet_s(1, *own)).items():
                                    for m, d in terms.items():
                                        row[a, m] = row.get((a, m), 0)+f*d
                            rows.append({k: f for k, f in row.items() if f})
    return len(rows), rank(rows)


def formula(n, w):
    """Signed numbers of scalars with 0 and 1 letters b at p^w q^w by (5), and the free products with one letter b."""
    top = w+1

    def mul(a, b):
        out = {}
        for (i, j), c in a.items():
            for (k, m), d in b.items():
                if i+k <= top and j+m <= top:
                    out[i+k, j+m] = out.get((i+k, j+m), 0)+c*d
        return out

    def plus(a, b, f=1):
        out = dict(a)
        for k, c in b.items():
            out[k] = out.get(k, 0)+f*c
        return out

    def scalar(a):
        return a.get((w, w), 0)-a.get((w+1, w-1), 0)
    geometric = {(i, j): 1 for i in range(top+1) for j in range(top+1)}
    stable = {(0, 0): 1}
    for i in range(1, top+1):
        for j in range(1, top+1):
            stable = mul(stable, {(k*i, k*j): 1 for k in range(top+1)})
    free = mul({(2, 1): 1, (1, 2): 1}, geometric)
    first = mul(mul(mul({(n+1, n+1): 1}, geometric), {(0, 0): 1, (2, 1): -1}), {(0, 0): 1, (1, 2): -1})
    bracket = plus({(1, 0): 1, (0, 1): 1, (1, 1): 1, (2, 1): -1, (1, 2): -1, (3, 3): -1}, free)
    products = mul(stable, free)
    return scalar(plus(stable, mul(stable, first), -1)), scalar(plus(mul(mul(stable, first), bracket), products, -1)), scalar(products)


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
        for name in ("signed_sp", "symplectic", "colour", "secondary", "two_loop"):
            subprocess.run(["g++", "-O3", "-march=native", "-fopenmp", "-o", f"{folder}/{name}", str(here/f"{name}.cpp")], check=True)
        signed = {n: pool.submit(run, f"{folder}/signed_sp", n, n+3, 1) for n in (2, 3)}
        ranks = {(n, s, k): pool.submit(dimension, (n, n+3+k, n+3-k, s)) for n in (2, 3) for s in range(n+3) for k in (0, 1)}
        for n in (2, 3):
            number = int(signed[n].result().split()[1])
            seen = [ranks[n, s, 0].result()-ranks[n, s, 1].result() for s in range(n+3)]
            ok(sum(seen)+number == 1, f"Sp({2*n}) at p^{n+3} q^{n+3}, one letter b: signed number {number}, products with 1, 3, 5, ... "
               f"ghosts on the Cartan subalgebra {seen}")
        (products, r), (above, s) = reduced_rank(3, 3), reduced_rank(4, 2)
        ok(products-above == r-s == 4, f"products with n+1 factors, all n >= 4: {products-above} scalars, rank {r-s}")
        cases = [(n, w) for n in (2, 3) for w in range(1, min(2*n+1, 6)+1)]
        exact = [pool.submit(run, f"{folder}/signed_sp", n, w, 1) for n, w in cases]
        ok(all(tuple(map(int, x.result().split())) == formula(n, w)[:2] for (n, w), x in zip(cases, exact)),
           "formula (5) against the exact signed numbers, n = 2, 3 and w <= 2n+1, 6")
        ok(all(formula(n, n+3)[1]+formula(n, n+3)[2] == 3 for n in range(2, 12)), "signed number = 3 - free products at w = n+3, n <= 11")
        ok(run(f"{folder}/two_loop", 4, 6, 6, threads=a.threads).startswith("d^2 = 0 through two loops: 1,"), "Sp(4): d^2 = 0 through two loops on six words")
        if a.page:
            ranks = [int(x) for x in run(f"{folder}/two_loop", 4, 6, 6, 4, 4, threads=a.threads).split()[-3:]]
            ok(ranks[2]-ranks[1] == 1, f"Sp(4) at p^6 q^6: two-loop term from (4,4) to (5,2), ranks {ranks}")
        words = run(f"{folder}/secondary", threads=a.threads).splitlines()
        ok(words[1:] == ["S^3 exact: 1", "J_1 S^2 exact: 1", "J_2 S^2 exact: 1", "Y closed: 1", "Y exact: 0", words[-1]], "Sp(4): the element (6) is closed and not exact")
        rows = [x.split() for x in run(f"{folder}/symplectic", 4, 5, 5, 1, 1, 1, 0, 10, threads=a.threads).splitlines()]
        rank = {int(x[1]): int(x[3]) for x in rows}
        tree = {int(x[1]): int(x[5].rstrip(","))-int(x[3])-rank.get(int(x[1])-1, 0) for x in rows}
        ok({r: t for r, t in tree.items() if t} == {3: 2, 5: 4, 6: 1}, "Sp(4) at p^5 q^5, one letter b: scalar tree classes with 3, 5, 6 ghosts: 2, 4, 1")
        left = {}
        for total, b, r in ((6, 0, 5), (7, 0, 6), (7, 1, 4), (10, 1, 7)):
            for w in range(b, total//2+1):
                rows = [x.split() for x in run(f"{folder}/symplectic", 4, w, total-w, b, b, 1, r-1, total, threads=a.threads).splitlines()]
                rank = {int(x[1]): int(x[3]) for x in rows}
                left.update({(total, w, b, int(x[1])): int(x[5].rstrip(","))-int(x[3])-rank.get(int(x[1])-1, 0) for x in rows if int(x[1]) >= r})
        ok(len(left) > 20 and not any(left.values()), f"Sp(4): no class in the {len(left)} places of the table in Proposition P")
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
