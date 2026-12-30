"""Commutativity of the first-order product up to an explicit homotopy (descent.md, section 4), exact, for SU(2).

    python3 -I -B check_center.py             # 136, 72, 72 and 144 cases in four processes, 16 seconds

The closed formula J is transcribed from the text of the note "universal finite-jet leading relative center homotopy" on the
comparison branch of #305 (commit 5ef25883d). The products P_1, P_2 and the charges are the programs of #1437.
"""
import itertools
import random
import sys
from fractions import Fraction as Q
from math import comb, factorial
from multiprocessing import Pool
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan  # noqa: E402
from marked import marked  # noqa: E402
from marked_two import marked_two  # noqa: E402
from pure_bf import B, C, E1, E2, Jet, Z, accumulate, axis, combine, derivative, times, trace, tree  # noqa: E402


def splits(n, k):
    if k == 0:
        if n == 0:
            yield ()
        return
    for i in range(n+1):
        for rest in splits(n-i, k-1):
            yield (i,)+rest


def segment(a, b, start, end):
    """Integral of x^a (x-1)^b from start to end."""
    return sum(Q(comb(b, j)*(-1)**(b-j), a+j+1)*(end**(a+j+1)-start**(a+j+1)) for j in range(b+1))


def center(p, q, start=Q(0), end=Q(1)):
    """J: contract one c with one b of the other factor. The rest is Taylor expanded about the point x of the segment."""
    out = {}
    for (u, x), (v, y) in itertools.product(p.items(), q.items()):
        for (i, a), (j, b) in itertools.product(enumerate(u), enumerate(v)):
            if a.color != b.color or a.parity == b.parity:
                continue
            sign = sum(a.index)+sum(l.parity for l in u[:i])
            if b.parity:
                sign = sum(a.index)+sum(l.parity for l in u)+sum(l.parity for l in v[:j])
            n = sum(a.index)+sum(b.index)+1
            left, right = u[:i]+u[i+1:], v[:j]+v[j+1:]
            letters, m = left+right, len(left)
            for outer, inner, eps in ((E1, E2, 1), (E2, E1, -1)):
                total = [a.index[k]+b.index[k]+inner[k] for k in (0, 1)]
                part = {}
                for r in splits(total[0], len(letters)):
                    for s in splits(total[1], len(letters)):
                        weight = Q(factorial(total[0])*factorial(total[1]), n+1)
                        for z in r+s:
                            weight /= factorial(z)
                        first = sum(r[:m])+sum(s[:m])
                        word = tuple(Jet(l.parity, l.color, (l.index[0]+k1, l.index[1]+k2)) for l, k1, k2 in zip(letters, r, s))
                        accumulate(part, word, weight*segment(first, n-first, start, end))
                out = combine((1, out), (x*y*eps*(-1)**sign, axis(part, outer)))
    return out


def parity(p):
    return sum(l.parity for l in next(iter(p))) % 2 if p else 0


def variation(charge, h, a, b):
    """charge(h(a,b)) + h(charge a, b) +- h(a, charge b) for an odd bilinear h."""
    def on(p, q):
        return h(p, q) if p and q else {}
    return combine((1, charge(h(a, b))), (1, on(charge(a), b)), ((-1)**parity(a), on(a, charge(b))))


def commutator(product, a, b):
    return combine((1, product(a, b)), (-(-1)**(parity(a)*parity(b)), product(b, a)))


def absolute(p):
    return tree(p, False)


rng = random.Random(8)


def word(evens, odds, top):
    places = [(m, n) for m in range(top+1) for n in range(top+1-m)]
    while True:
        out = {}
        accumulate(out, tuple(Jet(kind, rng.randrange(3), rng.choice(places)) for kind in [B]*evens+[C]*odds), Q(1))
        if out:
            return out


SHAPES = [((1, 1), (1, 0)), ((2, 0), (0, 1)), ((2, 0), (1, 1)), ((1, 1), (1, 1)), ((2, 1), (1, 0)), ((0, 2), (1, 0)),
          ((0, 2), (2, 0)), ((0, 1), (1, 1))]
HALF = Q(1, 2)


def pairs(tops):
    count = nonzero = 0
    for left, right in SHAPES:
        for top in tops:
            a, b = word(*left, top), word(*right, top)
            got = commutator(marked, a, b)
            assert not combine((1, got), (-1, variation(absolute, center, a, b))), (a, b)
            count += 1
            nonzero += bool(got)
    return f"{count} pairs of words, closed or not: the commutator of P_1 is the variation of J; {nonzero} not zero"


def midpoint(times_each):
    def middle(p, q):
        return combine((1, marked(p, q)), (-1, variation(absolute, lambda x, y: center(x, y, HALF, Q(1)), p, q)))

    count = nonzero = 0
    for left, right in SHAPES:
        for _ in range(times_each):
            a, b = word(*left, 1), word(*right, 1)
            assert not commutator(middle, a, b), (a, b)
            count += 1
            nonzero += bool(middle(a, b))
    return f"{count} pairs of words: the product about the midpoint is graded commutative; {nonzero} not zero"


def triples(times_each):
    def triple(x, y, z):
        return times(center(x, y), z) if x and y and z else {}

    count = nonzero = 0
    for left, right in SHAPES[:6]:
        for third in ((1, 0), (0, 1))*times_each:
            a, d, b = word(*left, 1), word(*right, 1), word(*third, 1)
            ab, db, s, t = times(a, b), times(d, b), (-1)**parity(a), (-1)**parity(d)
            got = combine((1, marked(a, db)), (1, times(a, marked(d, b))), (-(-1)**(parity(a)*parity(d)), marked(d, ab)),
                          (-(-1)**(parity(a)*parity(d)), times(d, marked(a, b))))
            want = combine((1, absolute(triple(a, d, b))), (1, triple(absolute(a), d, b)), (s, triple(a, absolute(d), b)),
                           (s*t, triple(a, d, absolute(b))))
            assert not combine((1, got), (-1, want)), (a, d, b)
            count += 1
            nonzero += bool(got)
    return f"{count} triples: a*(d*b) -+ d*(a*b) is the variation of J(a,d) b at first order; {nonzero} not zero"


def bilinears(jets):
    closed = [derivative(p, k) for p in (trace(B, B), trace(C, B, E1, Z), trace(C, B, E2, Z), trace(C, C, E1, E2)) for k in jets]
    count = nonzero = 0
    for a, b in itertools.product(closed, repeat=2):
        want = variation(lambda p: fan(1, p) if p else {}, center, a, b)
        assert not combine((1, commutator(marked_two, a, b)), (-1, want)), (a, b)
        count += 1
        nonzero += bool(want)
    return f"{count} pairs of closed bilinears: the commutator of P_2 is the variation of J under d_1; {nonzero} not zero"


def main():
    tasks = [(pairs, (1,)*12+(2,)*5), (midpoint, 9), (triples, 6), (bilinears, (Z, E1, E2))]
    with Pool(len(tasks)) as pool:
        for answer in [pool.apply_async(f, (x,)) for f, x in tasks]:
            print("PASS", answer.get(), flush=True)


if __name__ == "__main__":
    main()
