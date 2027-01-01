"""Exact all-prefix, all-suffix tests at a four-spin site."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

SLOTS = range(4)
BITS = range(16)
REF = 3


def update(out, key, value):
    if value:
        out[key] = out.get(key, 0) + value
        if not out[key]:
            del out[key]


def flip(s, j, create):
    if bool(s & (1 << j)) == create:
        return s, 0
    return s ^ (1 << j), (-1) ** ((s % (1 << j)).bit_count())


def K(d, i, j):
    if j != (i ^ 1):
        return 0
    return d if i in (0, 3) else -d


@lru_cache(None)
def ket(s, word, d, full):
    if not word:
        return {s: 1}
    i = word[0]
    out = {}
    for b, coeff in ket(s, word[1:], d, full).items():
        # X=P+ J a^dagger + P- a. The second term of Y supplies
        # the missing removal on plus and the J creator on minus.
        for create in (False, True):
            factor = 1 if create == (i < 2) else (d if full else 0)
            t, sign = flip(b, i ^ int(create), create)
            update(out, t, coeff * sign * factor * (-1 if create and i % 2 else 1))
    return out


def slots(b):
    return tuple(i for i in SLOTS if b & (1 << i))


def complete(v, d):
    return {m: val for m in BITS if (val := sum(
        coeff * ket(b, slots(m), d, True).get(REF, 0)
        for b, coeff in v.items()))}


def insert(F, i, d, mixed=True):
    out = {}
    for mask, c in F.items():
        j = i ^ 1
        if (mask >> i) & 1:
            update(out, mask ^ (1 << i), c * (-1) ** (mask >> (i+1)).bit_count())
        if mixed and not ((mask >> j) & 1):
            update(out, mask | (1 << j),
                   c * K(d, i, j) * (-1) ** (mask >> (j+1)).bit_count())
    return out


@lru_cache(None)
def stripped(s, a, b, d):
    # Expand the incident inverse exponential as a signed matching.
    if not b:
        return ket(s, a, d, True).get(REF, 0)
    all_slots = a + b
    total = ket(s, all_slots, d, True).get(REF, 0)
    # For a nonempty matching distinguish the last endpoint of its
    # last pair. The slots to its right must remain unpaired.
    for j in range(len(a), len(all_slots)):
        for i in range(j):
            edge = K(d, all_slots[i], all_slots[j])
            if not edge:
                continue
            before = all_slots[:i] + all_slots[i+1:j]
            n = len(a) - (i < len(a))
            for t, value in ket(s, all_slots[j+1:], d, True).items():
                total -= ((-1) ** (j-i-1) * edge * value
                          * stripped(t, before[:n], before[n:], d))
    return total


def check():
    count = 0
    for width in (1, 3, 9):
        d = Q(width+1, 2*width)
        for s in BITS:
            F = complete({s: 1}, d)
            for length in range(1, 4):
                for word in product(SLOTS, repeat=length):
                    actual = F
                    for i in reversed(word):
                        actual = insert(actual, i, d)
                    expected = complete(ket(s, word, d, False), d)
                    assert actual == expected, (s, word, width)
                    for m in BITS:
                        assert stripped(s, slots(m), word, d) == expected.get(m, 0)
                        count += 1
        F = complete({REF: 1}, d)
        assert insert(F, 1, d, mixed=False)[1] == d
        assert not insert(F, 1, d)
        # Internal deletion missing between two separately ordered blocks.
        assert ket(REF, (0, 1), d, True)[REF] == d
        assert not ket(REF, (0, 1), d, False)
        ket.cache_clear()
        stripped.cache_clear()
    print(f"Passed {count} complete insertion entries and both omitted-contact tests")


if __name__ == "__main__":
    check()
