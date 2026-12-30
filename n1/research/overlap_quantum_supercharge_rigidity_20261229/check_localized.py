"""Checks for localization.md: the lines for invertible B, the classes on the image of the lists, and injectivity.

    python3 -I -B -W error check_localized.py                    # j_0 <= 4, N <= 18, comparison for N <= 12, half a minute
    python3 -I -B -W error check_localized.py --lines 6 --last 22 --compare 16 --jobs 30 --threads 6

Needs a C++17 compiler with OpenMP for localized.cpp and highest.cpp.  Ranks are modulo 2^31 - 19.
"""
import argparse
import os
import random
import shutil
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
P = 2**31-19
# j_0: classes (ghosts, derivatives) for generic b
LINES = {-2: [(2, 2), (5, 8)], 0: [(4, 8), (7, 14)], 4: [(4, 12), (7, 18)], 6: [(5, 16), (8, 22)],
         8: [(4, 16)]*2+[(7, 22)]*3+[(10, 28)]}
# N: classes (ghosts, letters b), all at w_1 = w_2 = N/2
CLASSES = {2: [(2, 0)], 6: [(2, 2)], 10: [(2, 4), (5, 1)], 12: [(4, 2)], 14: [(2, 6), (5, 3)], 16: [(4, 4), (7, 1)],
           18: [(2, 8), (5, 5)], 20: [(4, 4), (4, 6), (7, 3)], 22: [(2, 10), (5, 7)],
           24: [(4, 6), (4, 8), (7, 3), (7, 5)]}


def wedge(letters):
    """Sorted tuple of odd letters and the sign, 0 if one repeats."""
    letters, sign = list(letters), 1
    for i in range(len(letters)):
        for k in range(i, 0, -1):
            if letters[k-1] == letters[k]:
                return 0, ()
            if letters[k-1] < letters[k]:
                break
            letters[k-1], letters[k] = letters[k], letters[k-1]
            sign = -sign
    return sign, tuple(letters)


def splits(l):
    for a in range(l[0]+1):
        for b in range(l[1]+1):
            for c in range(l[0]-a+1):
                for d in range(l[1]-b+1):
                    yield comb(l[0], a)*comb(l[1], b)*comb(l[0]-a, c)*comb(l[1]-b, d), (a, b), (c, d), (l[0]-a-c, l[1]-b-d)


def charge(word):
    """D of a polynomial {(even letters, odd letters): integer} in the jets of u and gamma, equation (2)."""
    out = {}
    def add(c, even, odd):
        s, odd = wedge(odd)
        k = tuple(sorted(even)), odd
        out[k] = out.get(k, 0)+s*c
    for (even, odd), c in word.items():
        for i, l in enumerate(even):
            for k, x, y, z in splits(l):
                rest = even[:i]+even[i+1:]+(x,)
                add(-c*k, rest+((y[0]+1, y[1]),), ((z[0], z[1]+1),)+odd)
                add(c*k, rest+((y[0], y[1]+1),), ((z[0]+1, z[1]),)+odd)
        for i, l in enumerate(odd):
            for k, x, y, z in splits(l):
                add((-1)**i*c*k, even+(x,), odd[:i]+((y[0]+1, y[1]), (z[0], z[1]+1))+odd[i+1:])
    return {k: c for k, c in out.items() if c}


def roots(kind, n):
    """Positive roots in the standard orthogonal coordinates."""
    if kind == "G":
        return [(1, -1, 0), (1, 0, -1), (0, 1, -1), (2, -1, -1), (1, -2, 1), (1, 1, -2)]
    size = n+1 if kind == "A" else n
    pair = [tuple((k == i)+s*(k == j) for k in range(size)) for i in range(size) for j in range(i+1, size)
            for s in ((-1,) if kind == "A" else (1, -1))]
    return pair+[tuple((2 if kind == "C" else 1)*(k == i) for k in range(size)) for i in range(size) if kind != "A"]


def square_on_ghost(positive, weight, rng):
    """D^2 gamma for the charge (3) of localization.md at random jets of beta; weight = coefficient of each root."""
    size = len(positive[0])
    jets = {d: [rng.randrange(1, P) for _ in range(size)] for d in ((0, 0), (1, 0), (0, 1))}
    beta = [{d: sum(a*b for a, b in zip(al, v)) % P for d, v in jets.items()} for al in positive]
    u = [pow(b[0, 0], P-2, P) for b in beta]
    gamma = lambda al, m, n: {((m, n, a),): x for a, x in enumerate(al) if x}
    dot = lambda x, y: sum(a*b for a, b in zip(x, y))

    def times(p, q):
        out = {}
        for x, c in p.items():
            for y, d in q.items():
                s, z = wedge(x+y)
                if s:
                    out[z] = (out.get(z, 0)+s*c*d) % P
        return out

    def total(terms):
        out = {}
        for c, p in terms:
            for x, d in p.items():
                out[x] = (out.get(x, 0)+c*d) % P
        return {x: c for x, c in out.items() if c}

    def derivative(al, i):                    # d_i D gamma_al
        e, terms = ((1, 0), (0, 1))[i], []
        for k, r in enumerate(positive):
            c = dot(al, r)*weight[k]*u[k]
            terms += [(-c*u[k]*beta[k][e], times(gamma(r, 1, 0), gamma(r, 0, 1))),
                      (c, times(gamma(r, 1+e[0], e[1]), gamma(r, 0, 1))), (c, times(gamma(r, 1, 0), gamma(r, e[0], 1+e[1])))]
        return total(terms)

    out = []
    for a in range(size):
        terms = []
        for k, al in enumerate(positive):
            one, two, c = gamma(al, 1, 0), gamma(al, 0, 1), al[a]*weight[k]*u[k]
            d_beta = total([(-dot(al, r)*weight[m]*u[m]*s*beta[m][x], gamma(r, *y)) for m, r in enumerate(positive)
                            for s, x, y in ((1, (1, 0), (0, 1)), (-1, (0, 1), (1, 0)))])
            terms += [(-c*u[k], times(times(d_beta, one), two)), (c, times(derivative(al, 0), two)),
                      (-c, times(one, derivative(al, 1)))]
        out.append(total(terms))
    return any(out)


def least(r):
    """Fewest derivatives that r different ghosts can carry."""
    total, k = 0, 1
    while r > k+1:
        total, r, k = total+k*(k+1), r-k-1, k+1
    return total+k*r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--lines", type=int, default=4, help="largest j_0")
    ap.add_argument("--last", type=int, default=18, help="largest N for the classes on the lists")
    ap.add_argument("--compare", type=int, default=12, help="largest N for the comparison with all colours")
    ap.add_argument("--jobs", type=int, default=8)
    ap.add_argument("--threads", type=int, default=4, help="OpenMP threads of each job")
    args = ap.parse_args()
    begin, rng = time.time(), random.Random(20261229)

    letters = [(m, n) for m in range(4) for n in range(4) if m+n < 4]
    for _ in range(200):
        even = tuple(rng.choice(letters) for _ in range(rng.randrange(1, 4)))
        odd = tuple(rng.sample(letters[1:], rng.randrange(3)))
        if charge(charge({(even, odd): 1})):
            raise SystemExit("FAIL D^2")
    for kind, n in (("A", 1), ("A", 2), ("A", 3), ("B", 2), ("C", 3), ("G", 2)):
        positive = roots(kind, n)
        if square_on_ghost(positive, [1]*len(positive), rng):
            raise SystemExit(f"FAIL D^2 for {kind}{n}")
        if n > 1 and not square_on_ghost(positive, [rng.randrange(1, P) for _ in positive], rng):
            raise SystemExit(f"FAIL the test for {kind}{n} does not see the weights")
    print("D^2 = 0 on 200 random words, and on the ghosts for A1, A2, A3, B2, C3, G2", flush=True)

    with tempfile.TemporaryDirectory() as tmp, ThreadPoolExecutor(args.jobs) as pool:
        def build(name, *flags):
            subprocess.run([shutil.which("c++") or "g++", "-O3", "-march=native", "-fopenmp", *flags,
                            "-o", f"{tmp}/{name}", str(HERE/f"{name}.cpp")], check=True)
        build("localized", "-std=c++17")
        build("highest")

        def run(name, *task):
            done = subprocess.run([f"{tmp}/{name}", *map(str, task)], capture_output=True, text=True, check=True,
                                  env=dict(os.environ, OMP_NUM_THREADS=str(args.threads)))
            return [[int(x) for x in line.split("words")[0].replace(":", "").split()] for line in done.stdout.splitlines()]

        def table(name, tasks, size):
            tasks = sorted(set(tasks), key=size, reverse=True)
            return dict(zip(tasks, (rows[0] for rows in pool.map(lambda t: run(name, *t), tasks))))

        # 1. the localized complex; b_0 is even for classes that come from words, a random residue is a generic value
        for j0 in range(-3, args.lines+1):
            for b0 in (rng.randrange(P), 0 if j0 else 2, 6):
                places = [(r, j0+2*r) for r in range(60) if least(r) <= j0+2*r]
                got = table("localized", [("free", r, j-k, k, b0) for r, j in places for k in range(j//2+1)], lambda t: t[2]+t[3])
                left = []
                for r, j in places:
                    total = [got["free", r, j-k, k, b0] for k in range(j//2+1)]
                    total = [d-rk-(got["free", r-1, j-k-1, k-1, b0][1] if k and ("free", r-1, j-k-1, k-1, b0) in got else 0)
                             for k, (d, rk) in enumerate(total)]
                    for k, t in enumerate(total):
                        multiplicity = t-(total[k-1] if k else 0)
                        if multiplicity:
                            left += [(r, j)]*multiplicity
                            if j != 2*k:
                                raise SystemExit(f"FAIL spin at {j0}, {r}")
                if left != LINES.get(j0, []):
                    raise SystemExit(f"FAIL lines at j_0={j0}, b_0={b0}: {left}")
            print(f"j_0 = {j0}: (ghosts, derivatives)", left or "none", flush=True)

        # 2. the classes on the image of the lists, highest weights by differences
        images = {}
        for total in range(2, args.last+1):
            tasks = [("lists", total-w, w, r, b) for w in range(1, total//2+1) for b in range(w+1) for r in range(2*w-b+1)
                     if (r+b) % 2 == 0]
            got = table("localized", tasks, lambda t: (t[2], -abs(2*t[4]-t[2])))
            images.update({t[1:]: v[1] for t, v in got.items()})
            page = {t[1:]: d-rk-got.get(("lists", *t[1:3], t[3]-1, t[4]+1), [0, 0, 0])[2] for t, (_, d, rk) in got.items()}
            left = {}
            for (w1, w2, r, b), h in page.items():
                h -= page.get((w1+1, w2-1, r, b), 0)
                if h:
                    left[w1, w2, r, b] = h
            if left != {(total//2, total//2, *c): 1 for c in CLASSES.get(total, [])}:
                raise SystemExit(f"FAIL classes at N={total}: {left}")
            signed = sum((-1)**k[2] for k in left)
            if signed != any(k*(k+1) == total for k in range(1, total)):
                raise SystemExit(f"FAIL index at N={total}")
            print(f"N = {total}: (ghosts, b)", CLASSES.get(total, "none"), flush=True)

        # 3. the substitution loses nothing: tree cohomology with all colours against the span of the lists
        weights = [(total-w, w) for total in range(2, min(args.compare, args.last)+1) for w in range(1, total//2+1)]
        tasks = sorted(((*w, h) for w in weights for h in range(w[1]+1)), key=lambda t: t[0]-t[1]-t[0]-2*t[1])
        full = {tuple(row[:4]): row[4:] for rows in pool.map(lambda t: run("highest", *t), tasks) for row in rows}
        multiplets = 0
        for w1, w2 in weights:
            for r in range(w1+w2+1):
                for h in range(w2+1):
                    dim, into = full.get((w1, w2, r, h), [0, 0])[:2]
                    cohomology = dim-into-full.get((w1, w2, r+1, h), [0, 0])[1]
                    if cohomology != images.get((w1, w2, r, h), 0)-images.get((w1+1, w2-1, r, h), 0):
                        raise SystemExit(f"FAIL comparison at {(w1, w2, r, h)}")
                    multiplets += cohomology
        print(f"injective for N <= {min(args.compare, args.last)}, {multiplets} multiplets")
    print(f"PASS {time.time()-begin:.0f}s")


if __name__ == "__main__":
    main()
