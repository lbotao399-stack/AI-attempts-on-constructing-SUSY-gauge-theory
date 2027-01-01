#!/usr/bin/env python3
"""Finite checks of the marked coefficient algebra, overlap-adjoint-20261205 (#305).

Each positive bit is a raw label. A negative mask records one merger and
its entire subset, even at full occupancy. Coefficients use canonical order
of the *physical* labels followed by their odd companion letters. No RG
estimate or physical nonvanishing is tested.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from typing import NamedTuple


A, B = 0b000111, 0b011000
ODD = 0b011101
UNIT = {(): Q(1)}


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def raw(mask):
    return tuple(1 << i for i in range(mask.bit_length()) if mask & (1 << i))


def labels(word):
    return sum(map(abs, word))


def multiply(left, right):
    """A nonzero product has no repeated label or repeated merger."""
    x, y = labels(left), labels(right)
    if x & y:
        return None
    for c in (A, B):
        if any(t < 0 and -t & c for t in left) and any(t < 0 and -t & c for t in right):
            return None
    # The two within-list permutations (labels and companions) cancel.
    # The left companions still cross all odd labels on the right.
    sign = (-1) ** ((x & ODD).bit_count() * (y & ODD).bit_count())
    return tuple(sorted(left + right)), sign


def add(*polys):
    out = {}
    for p in polys:
        for word, a in p.items():
            out[word] = out.get(word, 0) + a
    return {w: a for w, a in out.items() if a}


def times(p, q):
    out = {}
    for x, a in p.items():
        for y, b in q.items():
            term = multiply(x, y)
            if term is not None:
                w, sign = term
                out[w] = out.get(w, 0) + sign * a * b
    return {w: a for w, a in out.items() if a}


def scale(p, a):
    return {w: a * b for w, b in p.items() if a * b}


def series(p, logarithm=False):
    """Return exp(p) or log(1+p) in the six-label algebra."""
    require(() not in p, "non-nilpotent series input")
    out, power, coefficient = ({} if logarithm else UNIT), UNIT, Q(1)
    for n in range(1, 7):
        power = times(power, p)
        coefficient = Q((-1) ** (n + 1), n) if logarithm else coefficient / n
        out = add(out, scale(power, coefficient))
    require(not times(power, p), "series did not terminate")
    return out


def collapse(p, keep_tau=False):
    # With keep_tau=False this is a linear coefficient read, never a
    # substitution in an exponent or a connected coefficient.
    out = {}
    for word, a in p.items():
        partial = tuple(c for c in (A, B) if any(t < 0 and -t & c and -t != c for t in word))
        key = (labels(word), partial if keep_tau else ())
        out[key] = out.get(key, 0) + a
    return {w: a for w, a in out.items() if a}


def check_aliases():
    # Use log_3 radii in units 1/200: theta=3-1/100, epsilon=1/100,
    # M_{0,q}=3^5, M_{l0,q}=3^2, rho=3^-1, lambda=3^-30.
    def cost(word, terminal=False):
        # The common exterior label (32) cancels from the comparisons.
        return sum((-6000 if terminal else 0) - 200 * abs(t).bit_count()
                   + (5 * 598 if t > 0 else 2 * 597 if t == -A else 0)
                   for t in word if t != 32)

    full, bare = (-A, 32), raw(A | 32)
    small, large = (-1, 2, 32), (-3, 32)
    for x, y in ((full, bare), (small, large)):
        require(collapse({x: 1, y: -1}, True) == {}, "missing physical alias")
        for terminal in (False, True):
            require(cost(x, terminal) != cost(y, terminal), "aliased weights must differ")
    require(multiply((-1,), (-2,)) is None, "two partial mergers")
    require(multiply((-3,), (2,)) is None, "overlapping labels")
    require(multiply((-A,), (4,)) is None, "full and raw overlap")
    require(multiply((-1,), (4,)) == ((-1, 4), -1), "odd companion sign")
    require(multiply((-A,), (-B,)) is not None, "distinct mergers")
    require(collapse(series({(-1,): 1, (-2,): 1})) != collapse(series({(1,): 1, (2,): 1})),
            "removing tau before exponentiation must change the answer")
    # Enumerate all allowed decompositions of the same physical input.
    words = [raw(m) for m in range(A + 1)]
    words += [(-s,) + raw(m) for s in range(1, A + 1)
              for m in range(A + 1) if not s & m]
    complete = [w for w in words if labels(w) == A]
    require(len(complete) == 8, "three-label completion count")
    require(min(cost(w, True) for w in complete) >= 3 * (-6000 - 200) + 2 * 597,
            "terminal floor")
    for x, y in product(words, repeat=2):
        pair = multiply(x, y)
        if pair is not None:
            require(cost(pair[0]) == cost(x) + cost(y), "tagged weight")
    return len(words)


class Entry(NamedTuple):
    support: int
    flags: int
    guard: int
    word: tuple
    value: Q


def subsets(items):
    for n in range(len(items) + 1):
        yield from combinations(items, n)


def combine(entries):
    """Pairwise disjoint exceptional supports, with original guards."""
    support = flags = guard = 0
    word, value = (), Q(1)
    for e in entries:
        pair = multiply(word, e.word)
        if pair is None or support & e.support:
            return None
        word, sign = pair
        value *= sign * e.value
        support |= e.support
        flags |= e.flags
        guard |= e.guard
    if flags & guard:
        return None
    return Entry(support, flags, guard, word, value)


def packing(entries, flags):
    # Each admissible collection has exactly one member covering the
    # least remaining flag. The other flags need disjoint supports.
    def cover(remaining, used):
        if not remaining:
            return UNIT
        out = {}
        for e in entries:
            if not e.flags & (remaining & -remaining) or e.flags & ~remaining:
                continue
            if used & e.support or flags & e.guard:
                continue
            tail = cover(remaining ^ e.flags, used | e.support)
            out = add(out, times({e.word: e.value}, tail))
        return out
    return cover(flags, 0)


def merge(exponent, entries, c, root, join=True):
    """Regular entries in this model are numbers with empty support."""
    def internal(w):
        return w and not labels(w) & ~c

    inner = {w: a for w, a in exponent.items() if internal(w)}
    moments = series(inner)
    updated = {w: a for w, a in exponent.items() if not internal(w)}
    updated.update({(-labels(w),): a for w, a in moments.items() if w})
    outer = [e for e in entries if not internal(e.word)]
    new = list(outer)
    # Gather all inner exceptional terms into one object. Every older
    # entry incident on the added root must be in the same component.
    for selected in subsets([e for e in entries if internal(e.word)]):
        if not selected:
            continue
        block = combine(selected)
        if block is None:
            continue
        others = [e for e in outer if e.support & root] if join else []
        for w, a in times({block.word: block.value}, moments).items():
            tagged = block._replace(word=(-labels(w),), value=a)
            for extra in subsets(others):
                e = combine((tagged,) + extra)
                if e is not None:
                    new.append(e._replace(support=e.support | root))
    return updated, new


def check_flow():
    # Merge A on the fine level, integrate a fair sign, take the log
    # on the regular unit series, and merge B at a coarser level.
    # Label 32 is external. All flagged A entries contain label 1, so
    # the sign-dependent A terms cannot modify the exceptional packing.
    entries = [
        Entry(1, 1, 0, (1,), Q(2)),
        Entry(2, 2, 0, (8,), Q(-3)),
        Entry(4, 4, 0, (), Q(5)),
        Entry(8, 8, 0, (4, 32), Q(7)),
        Entry(10, 2, 8, (16,), Q(-1)),
    ]
    stages = []
    direct = []
    for sign in (-1, 1):
        e = {raw(m): Q(a) for m, a in (
            (1, sign), (2, -2), (4, 3), (6, 1), (7, 2), (8, 4), (16, sign),
            (24, 7), (32, 1), (10, -1), (36, sign), (41, -3))}
        direct.append(series(e))
        stages.append(merge(e, entries, A, 4))
    require(stages[0][1] == stages[1][1], "the two flag laws must agree here")
    avg = scale(add(*(series(e) for e, _ in stages)), Q(1, 2))
    connected = series(add(avg, {(): -1}), logarithm=True)
    require(series(connected) == avg, "connected inversion")
    naive = scale(add(*(e for e, _ in stages)), Q(1, 2))
    require(any(-A in w and 16 in w and a != naive.get(w, 0)
                for w, a in connected.items()), "missing full-tag nonlinear term")
    require(any(-1 in w and 16 in w and a != naive.get(w, 0)
                for w, a in connected.items()), "missing partial-tag nonlinear term")
    good, pack = merge(connected, stages[0][1], B, 1)
    _, wrong = merge(connected, stages[0][1], B, 1, join=False)
    require(all(e.flags for e in pack), "empty exceptional flag")
    require(any(e.flags == 7 and -A in e.word for e in pack), "missing earlier clump")
    before, after = scale(add(*direct), Q(1, 2)), series(good)
    failures = 0
    for flags in range(16):
        want = collapse(times(before, packing(entries, flags)))
        require(collapse(times(after, packing(pack, flags))) == want, f"flag set {flags}")
        failures += collapse(times(after, packing(wrong, flags))) != want
    require(failures > 0, "discarding incident clumps was undetected")
    return failures


if __name__ == "__main__":
    print(f"PASS {check_aliases()} tagged words, 16 flag sets, "
          f"{check_flow()} failures when the second merge drops incident entries")
