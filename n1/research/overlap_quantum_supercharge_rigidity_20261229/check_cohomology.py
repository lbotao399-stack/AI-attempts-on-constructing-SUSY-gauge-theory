"""Cohomology of the tree charge and of the complete charge on SU(2) gauge-invariant words, bidegree by bidegree.

    python3 -I -B check_cohomology.py --jobs 9            # bidegrees up to (4,4) and (5,3)
    python3 -I -B check_cohomology.py --jobs 18 --large   # adds (6,3), (5,4), (6,4), (5,5), about ten minutes

Arithmetic is exact modulo the prime P = 2^31 - 19.  Letters are l_t = kappa(t, C) for the weight basis t = t_+, t_0, t_- with
[t_0,t_+-] = +-t_+-, [t_+,t_-] = t_0.  Every charge is SU(2) equivariant, so its rank on the invariants is its rank on the
words of charge 0 minus its rank on the words of charge 1.  The same holds for dimensions.
"""
import argparse
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan_moment, fan_word  # noqa: E402
from pure_bf import Jet  # noqa: E402

P = 2147483629
CHARGE = (1, 0, -1)
DUAL = (2, 1, 0)                       # kappa(t_i, t_DUAL[i]) = 1
BRACKET = {(1, 0): (0, 1), (0, 1): (0, -1), (1, 2): (2, -1), (2, 1): (2, 1), (0, 2): (1, 1), (2, 0): (1, -1)}
SMALL = [(1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 2), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3), (5, 3), (4, 4)]
LARGE = [(6, 3), (5, 4), (6, 4), (5, 5)]


@cache
def chain(colours):
    """(D, E, kappa(D*, ad ... ad E*)) for the product of ad over the colours."""
    out = []
    for e in range(3):
        v = {DUAL[e]: 1}
        for t in reversed(colours):
            new = {}
            for k, c in v.items():
                if (t, k) in BRACKET:
                    j, d = BRACKET[t, k]
                    new[j] = new.get(j, 0) + c*d
            v = new
        out += [(k, e, c) for k, c in v.items() if c]
    return tuple(out)


@cache
def weight(a, b):
    m = fan_moment(a, b)
    return m.numerator*pow(m.denominator, -1, P) % P


def splits(a):
    return [((i, j), comb(a[0], i)*comb(a[1], j)) for i in range(a[0]+1) for j in range(a[1]+1)]


def canon(letters):
    """Letters (parity, colour, a1, a2): even ones sorted, then odd ones sorted, and the sign."""
    odd = [x for x in letters if x[0]]
    if len(set(odd)) < len(odd):
        return None, 0
    inv = sum(odd[i] > odd[j] for i in range(len(odd)) for j in range(i+1, len(odd)))
    return tuple(sorted(x for x in letters if not x[0])) + tuple(sorted(odd)), (-1)**inv


@cache
def spokes(letters, relative):
    """Formula (1) of action.md for the active letters, the ghost (if any) first."""
    n, ghosts, out = len(letters)-1, sum(x[0] for x in letters), {}
    if ghosts > 1:
        return ()
    for order in permutations(letters):
        colour = chain(tuple(x[1] for x in order))
        total = (sum(x[2] for x in order), sum(x[3] for x in order))
        for choice in product(*(splits(x[2:]) for x in order)) if colour else ():
            w, x, y = 1, 0, 0
            for (i, j), c in choice:
                w, x, y = w*c, x+i, y+j
            w = w*weight(tuple(i+j for (i, j), _ in choice),
                         tuple(a[2]+a[3]-i-j for ((i, j), _), a in zip(choice, order))) % P
            for d, e, v in colour:
                for k in range(n+1):
                    p, q = (x+n-k, y+k), (total[0]-x+k, total[1]-y+n-k)
                    if relative and (p == (0, 0) or (ghosts and q == (0, 0))):
                        continue
                    key = ((1, d)+p, (ghosts, e)+q)
                    out[key] = (out.get(key, 0) - v*w*comb(n, k)*(-1)**k) % P
    half = pow(2, -1, P) if ghosts else 1
    return tuple((k, v*half % P) for k, v in out.items() if v)


def loops(word, orders, relative=True):
    even, odd, out = [x for x in word if not x[0]], [x for x in word if x[0]], {}
    for n in orders:
        active = [((), odd, 1, n+1)] + [((g,), odd[:i]+odd[i+1:], (-1)**i, n) for i, g in enumerate(odd)]
        for ghost, ghosts, sign, size in active:
            for sub in combinations(range(len(even)), size):
                rest = tuple(x for i, x in enumerate(even) if i not in sub) + tuple(ghosts)
                for pair, c in spokes(ghost + tuple(even[i] for i in sub), relative):
                    w, s = canon(pair+rest)
                    if s:
                        out[w] = (out.get(w, 0) + c*s*sign) % P
    return {w: c for w, c in out.items() if c}


def twist(word):
    """X' = eps^{ij} H_i T_j."""
    out = {}
    for i, j, e in ((0, 1, 1), (1, 0, -1)):
        for a, x in enumerate(word):
            moved = word[:a] + ((x[0], x[1], x[2]+(j == 0), x[3]+(j == 1)),) + word[a+1:]
            for b, y in enumerate(moved):
                if not y[0]:
                    new = ((1, y[1], y[2]+(i == 0), y[3]+(i == 1)),)
                    w, s = canon(new+moved[:b]+moved[b+1:])
                    if s:
                        out[w] = (out.get(w, 0) + e*s) % P
    return {w: c for w, c in out.items() if c}


def charge(word, kind):
    """kind = (highest loop order, alpha, beta)."""
    top, alpha, beta = kind
    out = {}
    for n in range(top+1 if alpha else 1):
        for w, c in loops(word, (n,)).items():
            out[w] = (out.get(w, 0) + pow(alpha, n, P)*c) % P
    if beta:
        for w, c in twist(word).items():
            out[w] = (out.get(w, 0) + beta*c) % P
    return {w: c for w, c in out.items() if c}


@cache
def words(w1, w2):
    """Words without undifferentiated ghosts. b_a has bidegree (1+a1, 1+a2) and c_a has (a1, a2)."""
    letters = [x for a, b, t in product(range(w1+1), range(w2+1), range(3)) for x in
               ([((1, t, a, b), (a, b))] if a+b else []) + ([((0, t, a-1, b-1), (a, b))] if a and b else [])]
    out = {}

    def grow(i, r1, r2, word):
        if r1 == r2 == 0:
            w, _ = canon(word)
            out.setdefault((sum(x[0] for x in w), sum(CHARGE[x[1]] for x in w)), []).append(w)
            return
        for j in range(i, len(letters)):
            x, (a, b) = letters[j]
            if a <= r1 and b <= r2:
                grow(j+x[0], r1-a, r2-b, word+[x])
    grow(0, w1, w2, [])
    return out


def rank(rows):
    pivots = {}
    for row in sorted(rows, key=len):
        row = dict(row)
        while row:
            p = min(row)
            if p not in pivots:
                inv = pow(row[p], -1, P)
                pivots[p] = {k: v*inv % P for k, v in row.items()}
                break
            c = row[p]
            for k, v in pivots[p].items():
                t = (row.get(k, 0) - c*v) % P
                if t:
                    row[k] = t
                else:
                    row.pop(k, None)
    return len(pivots)


def job(task):
    """Rank of the charge (power 1) or of its square (power 2) from ghost number r at weight m."""
    w1, w2, r, m, kind, power = task
    rows = []
    for w in words(w1, w2).get((r, m), []):
        image = {w: 1}
        for _ in range(power):
            new = {}
            for u, c in image.items():
                for v, d in charge(u, kind).items():
                    new[v] = (new.get(v, 0) + c*d) % P
            image = {v: c for v, c in new.items() if c}
        rows.append(image)
    return rank(rows)


def same_as_fans(samples):
    """Compare with the independent code of #1437 after t_+ = e_1 + i e_2, t_- = (e_1 - i e_2)/2, t_0 = e_3."""
    root = next(r for r in (pow(a, (P-1)//4, P) for a in range(2, 50)) if r*r % P == P-1)
    half = pow(2, -1, P)
    basis = (((0, 1), (1, root)), ((2, 1),), ((0, half), (1, -root*half)))
    rng, done = random.Random(5), 0

    def expand(poly):
        out = {}
        for w, c in poly.items():
            for choice in product(*(basis[x[1]] for x in w)):
                value = c
                for _, d in choice:
                    value = value*d % P
                u, s = canon(tuple((x[0], t[0])+x[2:] for x, t in zip(w, choice)))
                if s:
                    out[u] = (out.get(u, 0) + s*value) % P
        return {u: c for u, c in out.items() if c}
    for n, even, odd in samples:
        w, s = canon([(0, rng.randrange(3), rng.randrange(2), rng.randrange(2)) for _ in range(even)]
                     + [(1, rng.randrange(3), rng.randrange(2), rng.randrange(2)) for _ in range(odd)])
        if not s:
            continue
        right = {}
        for u, c in expand({w: 1}).items():
            for v, d in fan_word(n, tuple(Jet(x[0], x[1], x[2:]) for x in u), False).items():
                k, s = canon(tuple((x.parity, x.color)+tuple(x.index) for x in v))
                value = d if isinstance(d, int) else d.numerator*pow(d.denominator, -1, P)
                right[k] = (right.get(k, 0) + s*c*value) % P
        # [e_a, e_b] = i eps_{abc} e_c here and eps_{abc} e_c there, and Q_n has n+1 structure constants
        right = {k: c*pow(root, n+1, P) % P for k, c in right.items() if c}
        if expand(loops(w, (n,), False)) != right:
            raise SystemExit(f"FAIL comparison with fans.py {n} {w}")
        done += bool(right)
    return done


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=9)
    ap.add_argument("--large", action="store_true")
    args = ap.parse_args()
    start = time.time()
    nonzero = same_as_fans([(n, e, o) for n in range(4) for e, o in ((n+1, 0), (n, 1), (n+1, 1), (n, 2)) for _ in range(4)])
    assert nonzero > 20
    print(f"formula (1) equals fans.py on {nonzero} nonzero samples")

    degrees = SMALL + (LARGE if args.large else [])
    square = [(w, n) for w in ((2, 2), (3, 2), (4, 2), (5, 2), (3, 3), (4, 3)) for n in range(1, min(w)+1)]
    kinds = {}
    for w in degrees:
        kinds[w] = [(0, 1, 0), (min(w), 1, 0)]
        if w in ((2, 2), (3, 2), (4, 2), (3, 3), (4, 3)):       # generic beta, X' alone, and alpha*C_A/2 + beta = 0 (C_A = -2)
            kinds[w] += [(min(w), 1, 5), (0, 0, 1), (min(w), 1, 1)]
    tasks = [(*w, r, m, k, 1) for w in degrees for k in kinds[w] for r, m in words(*w) if m in (0, 1)]
    tasks += [(*w, r, m, (n, 1, 0), 2) for w, n in square for r, m in words(*w) if m in (0, 1)]
    tasks.sort(key=lambda t: -len(words(t[0], t[1])[t[2], t[3]]) * (1+t[4][0]) * t[5])
    with ProcessPoolExecutor(args.jobs) as pool:
        ranks = dict(zip(tasks, pool.map(job, tasks, chunksize=1)))

    def invariant(w, r, kind, power):
        return ranks.get((*w, r, 0, kind, power), 0) - ranks.get((*w, r, 1, kind, power), 0)

    for w, n in square:
        value = [invariant(w, r, (n, 1, 0), 2) for r in range(max(r for r, _ in words(*w))+1)]
        if n == min(w) and any(value):
            raise SystemExit(f"FAIL Q^2 on invariants {w}")
        if any(value):
            print(f"{w}: (d_0+...+d_{n})^2 has rank {sum(value)} on invariants, more loops are needed")
    print("Q^2 = 0 on invariants for the complete charge")

    names = ["tree", "complete", "complete+5X'", "d_0+X'", "alpha*C_A/2+beta=0"]
    for w in degrees:
        ws = words(*w)
        top = max(r for r, _ in ws)
        dim = [len(ws.get((r, 0), [])) - len(ws.get((r, 1), [])) for r in range(top+1)]
        index = sum((-1)**r*d for r, d in enumerate(dim))
        if index != (w in ((1, 1), (3, 3), (6, 6))):
            raise SystemExit(f"FAIL index {w}")
        line = []
        for name, kind in zip(names, kinds[w]):
            rk = [invariant(w, r, kind, 1) for r in range(top+1)]
            h = [dim[r] - rk[r] - (rk[r-1] if r else 0) for r in range(top+1)]
            if min(h) < 0 or sum((-1)**r*x for r, x in enumerate(h)) != index:
                raise SystemExit(f"FAIL Euler characteristic {w}")
            if name == "complete" and h != ([0, 0, 1, 0, 0, 1, 0, 0, 0] if w == (5, 5) else [int(r == 2 and index) for r in range(top+1)]):
                raise SystemExit(f"FAIL surviving classes {w} {h}")
            line.append(f"{name} {h}")
        print(w, "dim", dim, "|", " | ".join(line), flush=True)
    print(f"PASS {time.time()-start:.0f}s")


if __name__ == "__main__":
    main()
