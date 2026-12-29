"""Exact finite checks of partial spectral assignments, signs and budgets."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

counts = Counter()


def check(name, result):
    if not result:
        raise AssertionError((name, counts[name]))
    counts[name] += 1


def subsets(xs):
    for n in range(1, len(xs)+1):
        yield from combinations(xs, n)


def skip(xs, a, b):
    return tuple(i for i in xs if i not in (a, b))


def example(n, heights, repeated):
    # Three orthogonal blocks of unequal size, one of them possibly null.
    rng = Random(7712 + 39*n + heights + 11*repeated)
    components = [[tuple(rng.randrange(-3, 4) for _ in range(2*(h+1)))
                   for h in range(heights)] for _ in range(n)]
    if repeated:
        components[-1] = components[0]
    entry = {}
    for i, j in product(range(n), repeat=2):
        for h, (v, w) in enumerate(zip(components[i], components[j])):
            entry[i, j, h] = (0 if repeated and h == 1 else (-1)**h) * sum(
                v[l]*w[l+1] - v[l+1]*w[l] for l in range(0, len(v), 2))
        entry[i, j, None] = sum(entry[i, j, h] for h in range(heights))
    return entry


def exercise(n, heights, repeated):
    slots = tuple(range(n))
    blocks = tuple(range(heights))
    a = example(n, heights, repeated)

    @cache
    def direct(xs, tags):
        # Always expand the LEFTMOST row. A doubly marked pair vanishes
        # off the block diagonal, including when rows agree before marking.
        if not xs:
            return 1
        i, *rest = xs
        z = 0
        for p, j in enumerate(rest):
            s, t = tags[i], tags[j]
            if s is not None and t is not None and s != t:
                continue
            z += (-1)**p*a[i, j, t if s is None else s]*direct(skip(xs, i, j), tags)
        return z

    @cache
    def stop(xs, marked):
        # Expand the LAST remaining assigned row. Skip all untouched pairs.
        if not marked:
            return ((1, (), xs),)
        i = marked[-1]
        result = []
        for j in xs:
            if j == i:
                continue
            phase = (-1)**(xs.index(i) + tuple(v for v in xs if v != i).index(j))
            for sign, pairs, left in stop(skip(xs, i, j), skip(marked, i, j)):
                result.append((phase*sign, ((i, j),) + pairs, left))
        return tuple(result)

    def patterns(marked):
        atoms = defaultdict(int)
        envelope = 0
        seen = set()
        for sign, pairs, left in stop(slots, marked):
            key = tuple(sorted(tuple(sorted(e)) for e in pairs))
            check("once", key not in seen)
            seen.add(key)
            check("stopped", all(i not in marked for i in left))
            check("touched", all(i in marked or j in marked for i, j in pairs))
            residual = direct(left, (None,)*n)
            envelope += abs(residual) * prod(sum(abs(a[i, j, c]) for c in blocks)
                                            for i, j in pairs)
            for cs in product(blocks, repeat=len(pairs)):
                v = sign*residual
                tag = [None]*n
                for (i, j), c in zip(pairs, cs):
                    v *= a[i, j, c]
                    if i in marked:
                        tag[i] = c
                    if j in marked:
                        tag[j] = c
                atoms[tuple(tag)] += v
        return atoms, envelope

    # Include subsets missing every other position, and take any split
    # into measured rows and trailing output spectators that covers the marks.
    for marked in subsets(slots):
        calc, envelope = patterns(marked)
        merged = defaultdict(int)
        for cs in product(blocks, repeat=len(marked)):
            d = dict(zip(marked, cs))
            tags = tuple(d.get(i) for i in slots)
            check("Pfaffian", calc[tags] == direct(slots, tags))
            key = (sum(cs) % 2, min(cs), max(cs))
            merged[key] += calc[tags]
        check("recovery", sum(calc.values()) == direct(slots, (None,)*n))
        check("variation", sum(map(abs, merged.values())) <= sum(map(abs, calc.values())) <= envelope)
        for b in range(marked[-1]+1, n+1):
            k = len(marked)
            for _, pairs, left in stop(slots, marked):
                p = len(pairs)
                i = sum(x < b for x in left)
                check("counts", p <= k and b-2*k <= i <= b-k and 2*p+i <= n)
                check("empty", i != 0 or b <= 2*k)
                check("large", b < 3*k or i >= k)
    return direct(slots, (None,)*n)


def budgets():
    check("slack", F(1, 2000)-F(1, 6000) == F(1, 3000))
    check("threshold", F(1, 3000)-F(3, 12000) == F(1, 12000) > F(1, 2*10**9))
    for b in range(1, 52):
        for q in range(31):
            n = b+q
            check("dimension", (1+n)**n <= 2**n*(1+b)**b*(1+q)**q)
            for p in range(n//2+1):
                i = min(b, n-2*p)
                check("partial", (1+n)**(2*p)*(1+b)**i <= 2**n*(1+b)**b*(1+q)**q)
                check("multiplicity", comb(n, 2*p)*factorial(2*p) <=
                      2**(n+p)*factorial(p)*(1+n)**p)
    for s in (1, 5, 11, 30):
        weights = [F(1+j, s*(s+1)) for j in range(s)]
        coef = [F(1)] + [F(0)]*s
        for w in weights:
            for b in range(s, 0, -1):
                coef[b] += w*coef[b-1]
        for b in range(s+1):
            check("radius", coef[b]*factorial(b) <= sum(weights)**b)


def main():
    for n, h in ((2, 3), (4, 3), (6, 3), (8, 2)):
        for repeated in (True, False):
            z = exercise(n, h, repeated)
            if repeated:
                check("coincidence", z == 0)
    budgets()
    print("PASS", sum(counts.values()), "exact assertions", dict(counts))


if __name__ == "__main__":
    main()
