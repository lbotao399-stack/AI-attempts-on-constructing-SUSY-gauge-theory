"""Finite checks of relative.md: the equations are imposed only on gauge-invariant words without the undifferentiated ghost.

    python3 -I -B check_relative.py [--jobs 8]
"""
import argparse
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent/"overlap_bf_quadratic_jets_20261229")]

import check_rigidity  # noqa: E402,F401  (checks the hashes of the imported files)
from fans import fan, fan_word  # noqa: E402
from pure_bf import B, C, Jet, accumulate, combine, f  # noqa: E402
from solve import P, SU2, Echelon, apply, d0, kernel, merge, mod, value  # noqa: E402

Z = (0, 0)


def tree(letter):
    """The tree differential without the undifferentiated ghost."""
    return [(w, c) for w, c in d0(SU2, letter).items() if all(x != (C, x.color, Z) for x in w)]


def commutator(n, poly):
    """d X + X d on a polynomial, with unknown X on n+1 letters."""
    out = {}
    for word, k in poly.items():
        for w, vec in apply(SU2, n, word).items():
            s = 1
            for i, x in enumerate(w):
                for v, c in tree(x):
                    merge(out, w[:i]+v+w[i+1:], vec, s*c*k)
                s = -s if x.parity else s
        s = 1
        for i, x in enumerate(word):
            for v, c in tree(x):
                for w, vec in apply(SU2, n, word[:i]+v+word[i+1:]).items():
                    merge(out, w, vec, s*c*k)
            s = -s if x.parity else s
    return {w: r for w, r in out.items() if r}


def singlets(size, order):
    """The kinds (parity, jet) of the letters of one pair (size 2) or one triple (size 3) of total order."""
    def kinds(k, total):
        if not k:
            if not total:
                yield ()
            return
        for t in range(total+1):
            for i in range(t+1):
                for parity in ((B, C) if t else (B,)):
                    for rest in kinds(k-1, total-t):
                        yield ((parity, (t-i, i)),) + rest
    return sorted({tuple(sorted(x)) for x in kinds(size, order)})


def expand(parts):
    """The polynomial of a product of pairs k(u,v) and triples f(u,v,w)."""
    out = {}
    for cols in product(*(((a, a) for a in range(3)) if len(p) == 2 else
                          (c for c in product(range(3), repeat=3) if f(*c)) for p in parts)):
        sign = 1
        letters = []
        for p, c in zip(parts, cols):
            sign *= f(*c) if len(p) == 3 else 1
            letters += [Jet(q, a, i) for (q, i), a in zip(p, c)]
        accumulate(out, tuple(letters), sign)
    return out


def inputs(shape, order):
    """All products of singlets with the given sizes and total order."""
    def go(shape, order):
        if not shape:
            if not order:
                yield ()
            return
        for t in range(order+1):
            for s in singlets(shape[0], t):
                for rest in go(shape[1:], order-t):
                    yield (s,) + rest
    seen = set()
    for parts in go(shape, order):
        key = tuple(sorted(parts))
        if key not in seen:
            seen.add(key)
            poly = expand(parts)
            if poly:
                yield poly


def solve(n, shapes, top, source=None):
    e = Echelon()
    count = 0
    for order in range(top+1):
        for shape in shapes:
            for poly in inputs(shape, order):
                lhs = commutator(n, poly)
                rhs = source(poly) if source else {}
                count += 1
                for w in lhs.keys() | rhs.keys():
                    row = dict(lhs.get(w, {}))
                    if w in rhs:
                        row[None] = mod(rhs[w])
                    e.add(row)
    return e, count


def active(n, order):
    """All inputs of the kernel without undifferentiated ghost, with at most one ghost."""
    for kinds in combinations_with_replacement(sorted({k for t in range(order+1) for s in singlets(1, t) for k in s}), n+1):
        if sum(i[0]+i[1] for _, i in kinds) == order and sum(p for p, _ in kinds) <= 1:
            for cols in product(range(3), repeat=n+1):
                yield tuple(sorted(Jet(p, a, i) for (p, i), a in zip(kinds, cols)))


def homogeneous(n, shapes, top):
    """Dimension of the space of restrictions to inputs of order <= k, for each k <= top."""
    e, _ = solve(n, shapes, top)
    dims, seen = [], Echelon()
    for order in range(top+1):
        for word in set(active(n, order)):
            for vec in kernel(SU2, word).values():
                seen.add(e.reduce(vec))
        dims.append(len(seen.rows))
    return dims


def forced(n, shapes, top):
    """Q_n from the lower fans, with Q^2 = 0 imposed on invariants only.

    Every coefficient on inputs of order <= max(top-1, 0) has to be determined, and all determined ones equal the fan."""
    def source(poly):
        return combine(*((-k, fan(j, fan_word(n-j, w, False), False)) for w, k in poly.items() for j in range(1, n)))
    e, _ = solve(n, shapes, top, source)
    assert not e.bad, "inconsistent"
    good = 0
    for order in range(top+1):
        for w in set(active(n, order)):
            mine, graph = kernel(SU2, w), fan_word(n, w, False)
            for out in mine.keys() | graph.keys():
                v = value(mine.get(out, {}), e)
                assert v is not None or order == top > 0, "coefficient not determined"
                if v is not None:
                    assert v == mod(graph.get(out, 0)), "coefficient differs from the fan"
                    good += 1
    return good


def free(poly):
    return {w: c for w, c in poly.items() if all(x.parity == B or x.index != Z for x in w)}


def rotation(a, poly):
    """T_a, read from the part of d_0 with one undifferentiated ghost of color a in front."""
    out = {}
    for word, k in poly.items():
        for i, x in enumerate(word):
            for b in range(3):
                if (a, b, x.color) in ROT:
                    accumulate(out, word[:i]+(x._replace(color=b),)+word[i+1:], k*ROT[a, b, x.color])
    return out


ROT = {}
for _x in range(3):
    for _w, _c in d0(SU2, Jet(B, _x, Z)).items():
        g, b = (_w[0], _w[1]) if _w[0].parity else (_w[1], _w[0])
        ROT[g.color, b.color, _x] = _c if _c < P//2 else _c-P


def hidden(n, a, poly):
    """D_n^a: the part of the n-loop fan that uses one undifferentiated ghost of color a as an input."""
    out = {}
    for w, k in poly.items():
        for v, c in free(fan_word(n, (Jet(C, a, Z),)+w, False)).items():
            accumulate(out, v, c*k)
    return out


def square(n, count, seed):
    """sum_{i+j=n} d'_i d'_j = - sum_a D_n^a T_a on arbitrary words, invariant or not."""
    rng = random.Random(seed)
    nonzero = 0
    for _ in range(count):
        word = []
        for _ in range(rng.randint(2, 5)):
            jet = (rng.randint(0, 2), rng.randint(0, 1))
            word.append(Jet(C if rng.random() < .35 and jet != Z else B, rng.randrange(3), jet))
        w = {}
        accumulate(w, tuple(word), 1)
        left = combine(*((1, fan(i, fan(n-i, w))) for i in range(n+1)))
        right = combine(*((-1, hidden(n, a, rotation(a, w))) for a in range(3)))
        assert left == right, word
        nonzero += bool(left)
    return nonzero


def rank(rows):
    piv = {}
    for row in rows:
        while row:
            p = min(row)
            if p not in piv:
                inv = pow(row[p], -1, P)
                piv[p] = {u: v*inv % P for u, v in row.items()}
                break
            c = row[p]
            for u, v in piv[p].items():
                t = (row.get(u, 0)-c*v) % P
                if t:
                    row[u] = t
                else:
                    row.pop(u, None)
    return len(piv)


def koszul(copies, i, j):
    """Dimension of P/(mu) in bidegree (i,j) for SU(2) acting on copies of the adjoint, and the value for a regular sequence."""
    letters = range(3*copies)

    def monomials(k):
        return list(combinations_with_replacement(letters, k))

    def size(k):
        return comb(3*copies+k-1, k) if k >= 0 else 0
    rows = []
    for x, y, a in product(monomials(i-1), monomials(j-1), range(3)):
        row = {}
        for m in range(copies):
            for b, c in product(range(3), repeat=2):
                if f(a, b, c):
                    key = (tuple(sorted(x+(3*m+b,))), tuple(sorted(y+(3*m+c,))))
                    row[key] = row.get(key, 0)+f(a, b, c)
        rows.append({u: v % P for u, v in row.items() if v})
    regular = sum((-1)**k*comb(3, k)*size(i-k)*size(j-k) for k in range(4))
    return size(i)*size(j)-rank(rows), regular


PAIRS, MIXED, SIX = (2, 2), (2, 3), (2, 2, 2)
CASES = [
    ("n = 1, invariants of order <= 3, free parameters", homogeneous, (1, [(2,), (3,), PAIRS], 3), [2, 2, 2, 12]),
    ("n = 2, order <= 2", homogeneous, (2, [PAIRS, MIXED], 2), [0, 0, 17]),
    ("n = 3, order <= 1", homogeneous, (3, [PAIRS, MIXED, SIX], 1), [0, 6]),
    ("Q_2 from Q_1 on invariants, order <= 2", forced, (2, [PAIRS], 2), 1344),
    ("Q_3 from Q_1, Q_2 on invariants, order <= 1", forced, (3, [PAIRS, SIX], 1), 504),
    ("Q_4 from Q_1, Q_2, Q_3 on invariants, order 0", forced, (4, [PAIRS, MIXED, SIX], 0), 180),
    ("square of the reduced fans, n = 1, words with nonzero square", square, (1, 120, 1), None),
    ("square of the reduced fans, n = 2", square, (2, 60, 2), None),
    ("square of the reduced fans, n = 3", square, (3, 20, 3), None),
    ("three copies, bidegree (2,2)", koszul, (3, 2, 2), None),
    ("three copies, bidegree (3,2)", koszul, (3, 3, 2), None),
    ("one copy, bidegree (2,2), not regular", koszul, (1, 2, 2), None),
]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jobs", type=int, default=8)
    jobs = ap.parse_args().jobs
    with ProcessPoolExecutor(jobs) as pool:
        runs = [pool.submit(fn, *args) for _, fn, args, _ in CASES]
        for (name, fn, args, want), run in zip(CASES, runs):
            got = run.result()
            if fn is square and not got:
                raise SystemExit(f"FAIL {name}: the square was never nonzero")
            if fn is koszul and (got[0] == got[1]) != (args[0] > 1):
                raise SystemExit(f"FAIL {name}: {got}")
            if want is not None and got != want:
                raise SystemExit(f"FAIL {name}: {got}, expected {want}")
            print(name, got, flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
