"""Exact rectangular contraction, CAR reductions and region tests over F_1009.

Run with python3 -I -B -W error. The neighboring author check supplies
the paired frames, the direct source substitution and the CAR action.
All matrix adjoints used in this file are taken BEFORE specialization.
"""
import runpy
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

lib = runpy.run_path(str(Path(__file__).with_name("check_overlap_occupied_words_dec24.py")))
P, I, sign, mat, mul, tr, inv, car, add, wedge, push, row, frame, equal = (
    lib[k] for k in ("P", "I", "sign", "mat", "mul", "transpose", "inv",
                     "car", "add", "wedge", "push", "row", "frame", "equal"))


def vector_check(name, actual, expected, n):
    for s in range(1 << n):
        equal(name, actual.get(s, 0), expected.get(s, 0))


def adj(a):
    # For a quaternionic matrix, entrywise bar = -J a J.
    return mat(len(a[0]), len(a), lambda i, j: sign(i+j)*a[j ^ 1][i ^ 1])


def unit(n):
    return mat(n, n, lambda i, j: int(i == j))


def plus(a, b, w=1):
    return mat(len(a), len(a[0]), lambda i, j: a[i][j]+w*b[i][j])


def diag_cols(a, lo, hi):
    return [r[lo:hi] for r in a]


def invert(a):
    n = len(a)
    b = [x+y for x, y in zip(a, unit(n))]
    d = 1
    for j in range(n):
        k = next(i for i in range(j, n) if b[i][j])
        if j != k:
            b[j], b[k] = b[k], b[j]
            d = -d
        z = b[j][j]
        d = d*z % P
        b[j] = [q*inv(z) % P for q in b[j]]
        for i in range(n):
            if i != j:
                b[i] = [(x-b[i][j]*y) % P for x, y in zip(b[i], b[j])]
    return [r[n:] for r in b], d


def linear(v, a, create):
    return add((q, car(v, i, create)) for i, q in enumerate(a) if q)


def rotate(v, w, direction):
    # Exact exponential of pi/2 times the pair generator. Its cube
    # equals its negative, so the exponential is 1 +/- generator + square.
    for i in range(0, len(w[0]), 2):
        def generator(u):
            creators, removals = tr(w), adj(w)
            x = linear(linear(u, creators[i+1], True), creators[i], True)
            y = linear(linear(u, removals[i], False), removals[i+1], False)
            return add([(1, x), (-1, y)])
        z = generator(v)
        v = add([(1, v), (direction, z), (1, generator(z))])
    return v


def changes():
    for initial in (0, 2, 4, 6, 8):
        base = diag_cols(frame(8, 3, I), 0, initial)
        state = wedge(tr(base))
        for rank in range(0, 9, 2):
            target = diag_cols(frame(8, 7, I), 0, rank)
            z = rotate(rotate(state, base, -1), target, 1)
            correct = wedge(tr(target))
            vector_check("changed ranks", z, correct, 8)
            phases = [pow(I, k, P) for k in range(4)]
            projected = add((inv(4), {s: q*pow(p, (s.bit_count()-initial) % 4, P)
                                       for s, q in z.items()}) for p in phases)
            vector_check("four charge classes", projected,
                         correct if (rank-initial) % 4 == 0 else {}, 8)

    v = {0: 1}
    w = [[] for _ in range(8)]
    for j, r in enumerate((4, 8, 4, 0, 8, 0)):
        target = diag_cols(frame(8, j+1, I), 0, r)
        v = rotate(rotate(v, w, -1), target, 1)
        v = {s: q for s, q in v.items() if s.bit_count() % 4 == 0}
        vector_check("six changes", v, wedge(tr(target)), 8)
        w = target


def symbol(word):
    # Each signed coordinate is 2*i+1 for creation, 2*i for removal.
    # Group equal coordinates. Keep the antisymmetric order at each pair.
    indices = [q//2 for q in word]
    swaps = sum(i > j for l, i in enumerate(indices) for j in indices[l+1:])
    terms = {(): sign(swaps)}
    for i in sorted(set(indices)):
        block = tuple(q for q in word if q//2 == i)
        if any(x == y for x, y in zip(block, block[1:])):
            return {}
        n = 1 if len(block) % 2 else 2
        nxt = {}
        for a, c in terms.items():
            nxt[a+block[:n]] = c
            if n == 2:
                nxt[a] = c*inv(2) % P
        terms = nxt
    return terms


def apply_raw(word, v):
    for s in reversed(word):
        v = car(v, s//2, bool(s % 2))
    return v


def run_transfer(seed):
    # Nonorthogonal occupied graph in an actual paired frame, with two
    # distinct projections on the incoming and compatible sides.
    f = frame(8, seed, I)
    u, w = diag_cols(f, 0, 4), diag_cols(f, 4, 8)
    graph = mul(w, frame(4, 2, I))
    displaced = plus(u, graph, 3)
    coarse = frame(4, seed+1, I)
    h, hbar = diag_cols(coarse, 0, 2), diag_cols(coarse, 2, 4)
    hf = mul(h, adj(h))
    af = unit(8)[:4]+mat(2, 8, lambda i, j: row(3, i+2).get(j, 0))
    ag = mat(4, 4, lambda i, j: row(3, j).get(i, 0) if j < 2 else 0)+unit(4)[2:]
    a = [x+y for x, y in zip(mul(af, displaced), mul(ag, hbar))]
    back, coeff = invert(a)
    bk, t = mul(displaced, back[:4]), mul(hbar, back[4:])
    internal, eparticle = mul(bk, af), mul(t, af)
    ehole = mul(mul(bk, ag), hf)
    new = plus(h, mul(mul(t, ag), h), -1)
    old_ket, new_ket = wedge(tr(displaced)), add([(coeff, wedge(tr(new)))])
    vector_check("rectangular determinant", push(8, old_ket), new_ket, 4)
    f1 = diag_cols(frame(8, seed+2, I), 0, 6)
    proj = mul(f1, adj(f1))
    args = {}
    opens = {}
    for layer in (0, 1):
        for q in range(16):
            i = q//2
            if q % 2:
                x = tr(plus(unit(8), proj, -1) if not layer else unit(8))[i]
                opens[layer, q] = tr(mul(eparticle, tr([x])))[0]
            else:
                x = (proj if not layer else unit(8))[i]
                opens[layer, q] = mul([x], ehole)[0]
            args[layer, q] = x

    @lru_cache(None)
    def contract(l, r):
        if (l[1]-r[1]) % 2 == 0:
            return 0
        creator, remover = (l, r) if l[1] % 2 else (r, l)
        m = internal if l[1] % 2 else plus(unit(8), internal, -1)
        if l[0] and r[0]:
            m = plus(m, unit(8), -inv(2))
        return mul(mul([args[remover]], m), tr([args[creator]]))[0][0]

    @lru_cache(maxsize=4096)
    def wick(word):
        if not word:
            return new_ket
        first = word[0]
        choices = [(1, linear(wick(word[1:]), opens[first], bool(first[1] % 2)))]
        for j in range(1, len(word)):
            c = contract(first, word[j])
            if c:
                choices.append((sign(j-1)*c, wick(word[1:j]+word[j+1:])))
        return add(choices)

    # Include coincident signed coordinates in the two lists and CAR words
    # reducing to a scalar, to zero, or to a sum of antisymmetric symbols.
    prefixes = [(), (1,), (0, 1), (8, 11, 1), (7, 0, 2, 15)]
    for n in range(7):
        for raw in product((0, 1, 6, 7), repeat=n):
            prefix = prefixes[(seed+sum((j+1)*q for j, q in enumerate(raw))) % len(prefixes)]
            v = apply_raw(raw, old_ket)
            for q in reversed(prefix):
                v = linear(v, args[0, q], bool(q % 2))
            expected = push(8, v)
            before = tuple((0, q) for q in prefix)
            out = add((a, wick(before+tuple((1, q) for q in t)))
                      for t, a in symbol(raw).items())
            vector_check("two lists and repeated letters", out, expected, 4)


def encodings():
    # Compare independent send/accept/open tuples with the full recurrence
    # of signed matchings on two lists, including forbidden targets.
    for n in range(9):
        labels = tuple((i % 2, i//2) for i in range(n))

        def all_matchings(rest):
            if not rest:
                yield ()
                return
            for x in all_matchings(rest[1:]):
                yield x
            for j in range(1, len(rest)):
                for x in all_matchings(rest[1:j]+rest[j+1:]):
                    yield ((rest[0], rest[j]),)+x

        marked = Counter()
        for v in product(*[(-2, -1)+tuple(range(i+1, n)) for i in range(n)]):
            accepted = [i for i, a in enumerate(v) if a == -1]
            if sorted(a for a in v if a >= 0) == accepted:
                marked[tuple((labels[i], labels[j])
                             for i, j in enumerate(v) if j >= 0)] += 1
        expected = Counter(all_matchings(labels))
        if marked != expected or max(marked.values()) != 1:
            raise ValueError(n)
        lib["checks"]["unique decorated matching"] += len(marked)


if __name__ == "__main__":
    changes()
    for depth in (1, 5):
        run_transfer(depth)
    encodings()
    print(dict(lib["checks"]))
    print("PASS", sum(lib["checks"].values()), "exact checks, field modulus", P)
