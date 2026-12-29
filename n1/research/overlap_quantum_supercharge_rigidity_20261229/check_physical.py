"""Exact ranks behind physical.md: products of the closed bilinears S, J_1, J_2, B and their first variation.

    python3 -I -B -W error check_physical.py --jobs 9               # w_1+w_2 <= 9 and the smaller checks
    python3 -I -B -W error check_physical.py --jobs 60 --cxx --first 10 --last 12
    python3 -I -B -W error check_physical.py --jobs 60 --cxx --first 13 --last 14

A list is a monomial in derivatives of S = c_1.c_2, J_i = c_i.b, B = b.b, before any relation is used.  E evaluates it as a
word.  D is the odd derivation D S = 0, D J_i = p_i S, D B = 2(p_2 J_1 - p_1 J_2) of lists.  In each bidegree and ghost
number r the script computes, modulo the prime P = 2^31 - 19 and with H_r the cohomology of the tree charge delta,

    a_r = number of invariant words,  h_r = dim H_r,  g_r = dim span [E F],  i_r = dim span [E D F'],  F' of length r-1.

The rank on invariants is the rank on colour weight 0 minus the rank on colour weight 1.  Ranks modulo P are lower bounds
for rational ranks.  This is the direction that physical.md needs, see section 3 there.
"""
import argparse
import heapq
import shutil
import subprocess
import sys
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from check_cohomology import CHARGE, DUAL, P, canon, charge, loops, words  # noqa: E402

TREE = (0, 1, 0)
DEGREE = {"S": (1, 1), "J1": (2, 1), "J2": (1, 2), "B": (2, 2)}
GHOSTS = {"S": 2, "J1": 1, "J2": 1, "B": 0}
SURVIVE = {(1, 1): (2,), (3, 3): (2,), (5, 5): (2, 5), (6, 6): (4,), (7, 7): (2, 5)}
SOLVER = None


def clean(p):
    return {w: c % P for w, c in p.items() if c % P}


def add(p, q, k=1):
    out = dict(p)
    for w, c in q.items():
        out[w] = out.get(w, 0) + k*c
    return clean(out)


def mul(p, q):
    out = {}
    for u, a in p.items():
        for v, b in q.items():
            w, s = canon(u+v)
            if s:
                out[w] = out.get(w, 0) + a*b*s
    return clean(out)


def dot(x, y):
    out = {}
    for t in range(3):
        w, s = canon(((x[0], t)+x[1:], (y[0], DUAL[t])+y[1:]))
        if s:
            out[w] = out.get(w, 0) + s
    return clean(out)


@cache
def jet(name, a1, a2):
    """Derivative of a bilinear, as a word polynomial."""
    b, c1, c2 = (0, 0, 0), (1, 1, 0), (1, 0, 1)
    if a1 == a2 == 0:
        return {"S": dot(c1, c2), "J1": dot(c1, b), "J2": dot(c2, b), "B": dot(b, b)}[name]
    i = 0 if a1 else 1
    out = {}
    for w, c in jet(name, a1-(i == 0), a2-(i == 1)).items():
        for k, x in enumerate(w):
            u, s = canon(w[:k] + ((x[0], x[1], x[2]+(i == 0), x[3]+(i == 1)),) + w[k+1:])
            if s:
                out[u] = out.get(u, 0) + c*s
    return clean(out)


def vary(g):
    name, a, b = g
    if name == "S":
        return {}
    if name == "B":
        return add(add({}, jet("J1", a, b+1), 2), jet("J2", a+1, b), -2)
    return jet("S", a+(name == "J1"), b+(name == "J2"))


def lists(w1, w2, r):
    gens = [(g, a, b) for g in DEGREE for a in range(w1) for b in range(w2) if DEGREE[g][0]+a <= w1 and DEGREE[g][1]+b <= w2]
    out = []

    def grow(i, r1, r2, k, cur):
        if k < 0:
            return
        if r1 == r2 == 0:
            if k == 0:
                out.append(tuple(cur))
            return
        for j in range(i, len(gens)):
            g = gens[j]
            d1, d2 = DEGREE[g[0]][0]+g[1], DEGREE[g[0]][1]+g[2]
            if d1 <= r1 and d2 <= r2:
                grow(j+GHOSTS[g[0]] % 2, r1-d1, r2-d2, k-GHOSTS[g[0]], cur+[g])
    if r >= 0:
        grow(0, w1, w2, r, [])
    return out


def evaluate(F):
    p = {(): 1}
    for g in F:
        p = mul(p, jet(*g))
    return p


def variation(F):
    """E D F."""
    total, sign = {}, 1
    for i, g in enumerate(F):
        d = vary(g)
        if d:
            p = {(): sign}
            for j, h in enumerate(F):
                p = mul(p, d if i == j else jet(*h))
            total = add(total, p)
        if GHOSTS[g[0]] % 2:
            sign = -sign
    return total


class Span:
    """Row space modulo P, with integer columns."""

    def __init__(self):
        self.pivot = {}

    def put(self, row):
        d = dict(row)
        heap = list(d)
        heapq.heapify(heap)
        while heap:
            k = heapq.heappop(heap)
            c = d.pop(k, 0)
            if not c:
                continue
            if k not in self.pivot:
                inv = pow(c, -1, P)
                self.pivot[k] = [(j, x*inv % P) for j, x in d.items() if x]
                return True
            for j, x in self.pivot[k]:
                if j not in d:
                    heapq.heappush(heap, j)
                    d[j] = 0
                d[j] = (d[j] - c*x) % P
        return False


def ranks(stages, columns):
    """Cumulative ranks after each stage of rows."""
    index = {w: i for i, w in enumerate(sorted(columns))}
    coded = [[{index[w]: c for w, c in row.items()} for row in rows if row] for rows in stages]
    if SOLVER:
        text = []
        for rows in coded:
            text += [f"{len(r)} " + " ".join(f"{k} {v}" for k, v in r.items()) for r in rows] + ["E"]
        done = subprocess.run([SOLVER, str(len(index))], input="\n".join(text)+"\n", capture_output=True, text=True, check=True)
        return [int(x) for x in done.stdout.split()]
    span, out, n = Span(), [], 0
    for rows in coded:
        n += sum(span.put(r) for r in sorted(rows, key=len))
        out.append(n)
    return out


def start(path):
    global SOLVER
    SOLVER = path


def words_at(w1, w2, r, m, h):
    """Words of check_cohomology.words with r letters c, h letters b and colour weight m, without listing the others."""
    letters = [(p, t, a, b) for a in range(w1+1) for b in range(w2+1) for t in range(3) for p in (0, 1)
               if (a+b if p else a < w1 and b < w2)]
    size = [(x[2]+1-x[0], x[3]+1-x[0]) for x in letters]

    @cache
    def possible(i, r1, r2, r, m, h):
        if r == h == 0:
            return r1 == r2 == m == 0
        return i < len(letters) and abs(m) <= r+h and (possible(i+1, r1, r2, r, m, h) or takes(i, r1, r2, r, m, h))

    def takes(i, r1, r2, r, m, h):
        p, t = letters[i][:2]
        a, b = size[i]
        return a <= r1 and b <= r2 and (r if p else h) > 0 and possible(i+p, r1-a, r2-b, r-p, m-CHARGE[t], h-1+p)

    out = []

    def grow(i, r1, r2, r, m, h, word):
        if r == h == 0:
            out.append(canon(word)[0])
            return
        while possible(i, r1, r2, r, m, h):
            if takes(i, r1, r2, r, m, h):
                p, t = letters[i][:2]
                grow(i+p, r1-size[i][0], r2-size[i][1], r-p, m-CHARGE[t], h-1+p, word+(letters[i],))
            i += 1
    if r >= 0 and possible(0, w1, w2, r, m, h):
        grow(0, w1, w2, r, m, h, ())
    return out


def most_ghosts(total):
    """Largest number of letters c with total derivative order at most `total`: three colours for each jet."""
    r, order = 0, 1
    while True:
        for _ in range(3*(order+1)):
            if total < order:
                return r
            total, r = total-order, r+1
        order += 1


def list_bs(F):
    return sum({"S": 0, "J1": 1, "J2": 1, "B": 2}[g[0]] for g in F)


def job(task):
    """Rank of delta into ghost number r at colour weight m on words with h letters b, which delta preserves.

    For m = 0 also with the variations (their lists have one more b) and with the products added."""
    w1, w2, r, m, h = task
    target = words_at(w1, w2, r, m, h)
    if not target:
        return 0, [0, 0, 0]
    stages = [[charge(w, TREE) for w in words_at(w1, w2, r-1, m, h)]]
    if m == 0:
        stages += [[variation(F) for F in lists(w1, w2, r-1) if list_bs(F) == h+1],
                   [evaluate(F) for F in lists(w1, w2, r) if list_bs(F) == h]]
    return len(target), (ranks(stages, target)*3)[:3]


def table(pool, degrees, top):
    # biggest matrices first
    tasks = sorted(((*w, r, m, h) for w in degrees for r in range(top+2) for m in (0, 1) for h in range(min(w)+1)),
                   key=lambda t: (-min(t[:2]), abs(t[2]-5), abs(t[4]-1)))
    res = {}
    for (*place, _), (n, rk) in zip(tasks, pool.map(job, tasks, chunksize=1)):
        old = res.get(tuple(place), (0, [0, 0, 0]))
        res[tuple(place)] = (old[0]+n, [x+y for x, y in zip(old[1], rk)])
    for w in degrees:
        dim = [res[(*w, r, 0)][0]-res[(*w, r, 1)][0] for r in range(top+2)]
        into = [res[(*w, r, 0)][1][0]-res[(*w, r, 1)][1][0] for r in range(top+2)]
        i, g = ([res[(*w, r, 0)][1][k]-res[(*w, r, 0)][1][0] for r in range(top+2)] for k in (1, 2))
        assert dim[top+1] == 0
        h = [dim[r]-into[r]-into[r+1] for r in range(top+1)]
        left = [h[r]-i[r]-i[r+1] for r in range(top+1)]
        if g[:top+1] != h:
            raise SystemExit(f"FAIL products do not generate at {w}: {g} {h}")
        if left != [int(r in SURVIVE.get(w, ())) for r in range(top+1)]:
            raise SystemExit(f"FAIL remaining classes at {w}: {left}")
        print(w, "words", dim[:top+1], "tree", h, "variations", i[:top+1], "left", left, flush=True)


def triangle_on_lists(degree):
    """d_1 E F + E D F is tree-exact for every list F."""
    w1, w2, r = degree
    ws = words(w1, w2)
    index = {w: i for i, w in enumerate(ws.get((r+1, 0), []))}
    span, seen = Span(), 0
    for w in ws.get((r, 0), []):
        span.put({index[u]: c for u, c in charge(w, TREE).items()})
    todo = lists(w1, w2, r)
    for F in todo:
        diff = {}
        for w, c in evaluate(F).items():
            for u, x in loops(w, (1,)).items():
                diff[u] = diff.get(u, 0) + c*x
        diff = add(diff, variation(F))
        seen += bool(diff)
        if diff and span.put({index[u]: c for u, c in diff.items()}):
            raise SystemExit(f"FAIL triangle on {F}")
    return len(todo), seen


def cubic_relation():
    """Cubic lists of jets of S of bidegree (5,5), modulo the ideal of the jets of S^2: one direction is left."""
    jets = [(a, b) for a in range(3) for b in range(3)]
    cubic = [m for m in combinations_with_replacement(jets, 3) if tuple(map(sum, zip(*m))) == (2, 2)]
    index, span = {m: i for i, m in enumerate(cubic)}, Span()
    for c in jets:
        a = (2-c[0], 2-c[1])
        row = {}
        for x in jets:                                   # Taylor coefficients: (S^2)_a = sum S_x S_{a-x}
            y = (a[0]-x[0], a[1]-x[1])
            if min(y) >= 0:
                k = index[tuple(sorted((x, y, c)))]
                row[k] = row.get(k, 0) + 1
        span.put(row)
    return len(cubic), len(span.pivot)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=9)
    ap.add_argument("--first", type=int, default=2, help="smallest w_1+w_2")
    ap.add_argument("--last", type=int, default=9, help="largest w_1+w_2")
    ap.add_argument("--cxx", action="store_true", help="compile ranks.cpp and use it, for the larger bidegrees")
    args = ap.parse_args()
    begin = time.time()
    n, k = cubic_relation()
    assert n-k == 1
    print(f"cubic jets of S at (5,5): {n}, ideal of S^2: {k}, one new relation")
    with tempfile.TemporaryDirectory() as tmp:
        solver = None
        if args.cxx:
            solver = str(Path(tmp)/"ranks")
            subprocess.run([shutil.which("c++") or "g++", "-O3", "-o", solver, str(HERE/"ranks.cpp")], check=True)
        with ProcessPoolExecutor(args.jobs, initializer=start, initargs=(solver,)) as pool:
            small = [(a, b, r) for a in range(1, 7) for b in range(1, a+1) if a+b <= 8 for r in range(7)]
            done = list(pool.map(triangle_on_lists, small))
            print(f"triangle = -D on {sum(x for x, _ in done)} lists up to tree-exact words, "
                  f"{sum(y for _, y in done)} of them with a nonzero exact difference")
            for total in range(args.first, args.last+1):
                degrees = [(total-b, b) for b in range(total//2+1)]           # the others follow by symmetry
                table(pool, degrees, most_ghosts(total))
    print(f"PASS {time.time()-begin:.0f}s")


if __name__ == "__main__":
    main()
