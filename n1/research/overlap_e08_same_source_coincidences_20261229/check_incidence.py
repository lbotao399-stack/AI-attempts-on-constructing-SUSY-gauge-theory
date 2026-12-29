"""Signed mixed products, profile order and the two clover expansions."""
from collections import Counter
from functools import lru_cache
from math import prod


def check(value):
    if not value:
        raise ValueError("incidence test failed")


def subsets(mask):
    t = mask
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & mask


@lru_cache(None)
def indices(t):
    return tuple(i for i in range(t.bit_length()) if t >> i & 1)


@lru_cache(None)
def parity(x, y):
    return sum((y & ((1 << i) - 1)).bit_count() for i in indices(x)) % 2


def crossing(a, b, odd):
    # Source positions precede field letters. Even sources are square zero.
    x, z = a
    y, w = b
    return (-1)**(parity(x & odd, y & odd) + parity(z, w) +
                  z.bit_count() * (y & odd).bit_count())


def pick(x, odd, k):
    """An inhomogeneous exterior polynomial with the parity of its labels."""
    even = (x & odd).bit_count() % 2 == 0
    return {(x, z): (x * 11 + z * 3 + k) % 9 - 4 for z in range(16)
            if (z.bit_count() % 2 == 0) == even}


def times(a, b, odd, sign=1):
    c = Counter()
    for p, u in a.items():
        for q, v in b.items():
            if p[0] & q[0] or p[1] & q[1]:
                continue
            c[p[0] | q[0], p[1] | q[1]] += sign * u * v * crossing(p, q, odd)
    return {p: v for p, v in c.items() if v}


def incident(seed, blocks, odd, sign=1):
    values = Counter(seed)
    for b in blocks:
        values.update(times(values, b, odd, sign))
    return {p: v for p, v in values.items() if v}


def profile(p):
    return 3 + sum((i + 3) * n * n for i, n in enumerate(p)) + prod(k + 1 for k in p)


def gate(p, d):
    return prod(5 - (p[i] - 3*j) % 7 for i in range(len(p)) for j in indices(d))


def shift(p, i, j):
    return tuple(v + j * (k == i) for k, v in enumerate(p))


def stencil(f, p, derivatives):
    if derivatives:
        i = derivatives[0]
        return sum(j * stencil(f, shift(p, i, j), derivatives[1:]) for j in (-1, 1))
    return f(p)


def mixed():
    all_tests = restored = signed = shift_control = scalar_control = 0
    for odd, k in ((0b111111, 7), (0b001111, 3), (0b111011, 11)):
        full = (1 << 6) - 1
        blocks = [pick(i, odd, 1) for i in subsets(full) if i & k and i.bit_count() >= 2]
        seed = {}
        for mask in subsets(full ^ k):
            seed.update(pick(mask, odd, 5) if mask else {(0, 0): 1})
        seed = incident(seed, [pick(1 << i, odd, 3) for i in indices(k)], odd)
        value = incident(seed, blocks, odd)
        check(value == incident(seed, reversed(blocks), odd))
        check(seed == incident(value, blocks, odd, -1))
        for mask in subsets(full):
            active = [b for b in blocks if (next(iter(b))[0] & ~mask) == 0]
            raw = {p: w for p, w in seed.items() if not p[0] & ~mask}
            sub = {p: w for p, w in value.items() if not p[0] & ~mask}
            check(sub == incident(raw, active, odd))
            # Independently enumerate disjoint corrections, multiplying into
            # the restricted FULL product on the complementary positions.
            def expand(start, left, acc):
                result = Counter()
                for pos in range(start, len(active)):
                    b = active[pos]
                    hit = next(iter(b))[0]
                    if hit & ~left:
                        continue
                    new = times(acc, b, odd, -1)
                    if new:
                        result.update(expand(pos + 1, left ^ hit, new))
                residual = {p: w for p, w in sub.items() if p[0] == left}
                result.update(times(acc, residual, odd))
                return result

            top = {p: w for p, w in raw.items() if p[0] == mask}
            got = expand(0, mask, {(0, 0): 1})
            check(got == Counter(top))
            restored += 1
            signed += sum(1 for p, w in got.items() if w < 0)
            p = tuple((i * i + k) % 4 for i in indices(mask))
            for d in range(8):
                for derivatives in ((), (0,), (len(p)-1,), (0, len(p)-1), (0, 0)):
                    if not p and derivatives:
                        continue
                    jet = stencil(lambda x: gate(x, d) * profile(x), p, derivatives)
                    read = lambda a: sum((z**2 + 1 - 2*d) * v * jet
                                         for (_, z), v in a.items())
                    check(read(top) == read(got))
                    all_tests += 1
                    if read(top) and jet != gate(p, d) * stencil(profile, p, derivatives):
                        shift_control += 1
                    if (got[mask, 0] and not derivatives and p and d and
                            gate(p, d) != gate(p[1:], d)):
                        scalar_control += 1
    check(signed and shift_control and scalar_control)
    return restored, all_tests, signed, shift_control, scalar_control


@lru_cache(None)
def matches(mask):
    if not mask:
        return (((), 0),)
    i = indices(mask)[0]
    left = mask ^ (1 << i)
    options = [(q, b | (1 << i)) for q, b in matches(left)]
    for j in indices(left):
        options.extend((q + ((i, j),), b) for q, b in matches(left ^ (1 << j)))
    return tuple(options)


def pairs():
    assignments = matchings = centered = changes = 0
    for rep in range(7):
        sites = [(i*i + rep*i) % (1 + rep % 4) for i in range(8)]
        C = {(i, j): ((11*i + 7*j + rep) % 13 - 6) * (sites[i] == sites[j])
             for i in range(8) for j in range(i+1, 8)}
        G = [((i * 5 + rep * 2) % 7 - 3) if rep else 1 for i in range(8)]
        Y = [((i + 1) * (rep + 1)) % 17 - 8 for i in range(8)]

        @lru_cache(None)
        def gaussian(b):
            if not b:
                return 1
            i = indices(b)[0]
            return sum(C[i, j] * gaussian(b ^ (1 << i) ^ (1 << j))
                       for j in indices(b)[1:])

        @lru_cache(None)
        def W(b):
            return sum(prod(-C[e] for e in q) * prod(Y[i] for i in indices(r))
                       for q, r in matches(b))

        for mask in range(256):
            a = b = c = 0
            for q, r in matches(mask):
                coeff = prod(C[e] for e in q)
                g = prod(G[i] for i in indices(r))
                a += coeff * g * W(r)
                b += (prod((1 - G[i] * G[j]) * C[i, j] for i, j in q) *
                      prod(G[i] * Y[i] for i in indices(r)))
                c += (-1)**len(q) * coeff * gaussian(r)
                matchings += 1
            check(a == b)
            check(c == int(not mask))
            centered += bool(mask)
            raw = prod(Y[i] for i in indices(mask))
            if rep == 0:
                check(a == raw)
            changes += (a != raw)
            assignments += 1
    check(changes > 0)
    return assignments, matchings, centered, changes


if __name__ == "__main__":
    print("PASS restrictions, readings, negative coefficients, shift and scalar controls",
          *mixed(), "clover assignments, matchings, centerings, changes", *pairs())
