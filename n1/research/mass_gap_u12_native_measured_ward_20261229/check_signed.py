"""Exact comparisons in a four-mode exterior algebra with literal positions."""
from functools import lru_cache
from itertools import product, permutations
from random import Random


def require(ok, name):
    if not ok:
        raise ArithmeticError(name)


def plus(*terms):
    return tuple(map(sum, zip(*terms, strict=True)))


def scale(c, x):
    return tuple(c * a for a in x)


def unit(j, d=4):
    return tuple(int(i == j) for i in range(d))


def charge(v):
    return (-v[1], v[0], -v[3], v[2])


def pair(u, v):
    return sum(x * y for x, y in zip(u, charge(v), strict=True))


def odd(create, erase, x):
    """Left wedge and contraction on all monomials, including the unit."""
    out = [0] * 16
    for mask, coefficient in enumerate(x):
        if not coefficient:
            continue
        sign = 1
        for j in range(4):
            bit = 1 << j
            c = erase[j] if mask & bit else create[j]
            out[mask ^ bit] += sign * c * coefficient
            if mask & bit:
                sign = -sign
    return tuple(out)


Z4, Z = (0,) * 4, (0,) * 16


def entry(f, r, x):
    return odd(scale(-1, r), charge(plus(f, r)), x)


def skew(rng, d):
    m = [[0] * d for _ in range(d)]
    for j in range(d):
        for k in range(j):
            m[j][k] = rng.randrange(-3, 4)
            m[k][j] = -m[j][k]
    return tuple(map(tuple, m))


def fixture(seed):
    rng = Random(seed)
    rows = [tuple(rng.randrange(-2, 3) for _ in range(4)) for _ in range(8)]
    # Slots 1 and 4 use identical rows but different noise. Slots 0
    # and 3 isolate a pure multiplication/deletion contribution.
    f = [Z4, rows[1], rows[2], rows[3], rows[1], rows[2]]
    r = [rows[4], rows[5], rows[6], Z4, rows[5], rows[7]]
    noise = skew(rng, 6)
    x = tuple(rng.randrange(-3, 4) for _ in range(16))
    return f, r, noise, x


def incidences(word):
    for j, label in enumerate(word):
        yield (-1) ** j, label, word[:j] + word[j+1:]


def packet(operator, contact):
    @lru_cache(maxsize=16384)
    def read(word, x):
        if not word:
            return x
        i, rest = word[0], word[1:]
        y = operator(i, read(rest, x))
        return plus(y, *(scale(sign * contact(i, j), read(shorter, x))
                         for sign, j, shorter in incidences(rest)))
    return read


def pfaff(word, contact):
    if not word:
        return 1
    return sum(s * contact(word[0], j) * pfaff(shorter, contact)
               for s, j, shorter in incidences(word[1:]))


def orientation(colors):
    return (-1) ** sum(a > b for j, a in enumerate(colors) for b in colors[j+1:])


@lru_cache(maxsize=None)
def partitions(word, count):
    out = []
    for colors in product(range(count), repeat=len(word)):
        groups = tuple(tuple(i for i, c in zip(word, colors, strict=True) if c == k)
                       for k in range(count))
        out.append((orientation(colors), groups))
    return out


def shuffle(a, b, word, x):
    return plus(*(scale(sign, a(left, b(right, x)))
                  for sign, (left, right) in partitions(word, 2)))


def factored(f, r, noise, word, x):
    # Explicit three-way assignments. No packet recursion or sorting of
    # the operators through one another is used by this side.
    def bare(i, j):
        return pair(f[i], r[j]) - pair(f[j], r[i]) + pair(r[i], r[j]) + noise[i][j]

    out = Z
    for sign, (scalar, wedge, erase) in partitions(word, 3):
        if len(scalar) % 2:
            continue
        c = sign * pfaff(scalar, bare)
        if not c:
            continue
        y = x
        for j in reversed(erase):
            y = odd(Z4, charge(plus(f[j], r[j])), y)
        for j in reversed(wedge):
            y = odd(scale(-1, r[j]), Z4, y)
        out = plus(out, scale(c, y))
    return out


def words():
    for d in range(5):
        yield from product(range(3), repeat=d)
        if d:
            yield from permutations(range(5), d)
    yield from [(1, 4, 2, 5, 0), (3, 0, 1, 5, 2, 4), (1, 2, 4, 1, 4, 3)]


def main():
    count = dict(factor=0, inverse=0, equation=0, coincidence=0, reject=0, skew=0)
    for seed in [7, 29, 121, 947]:
        f, r, noise, x = fixture(seed)
        op = lambda i, y: entry(f[i], r[i], y)
        b = lambda i, j: pair(r[i], f[j]) + noise[i][j]
        read = packet(op, b)
        undo = packet(lambda i, y: scale(-1, op(i, y)), lambda i, j: b(j, i))
        wrong = packet(lambda i, y: scale(-1, op(i, y)), lambda i, j: -b(i, j))
        g, h = plus(f[2], r[5]), plus(r[1], f[3])
        eq = lambda y: odd(h, charge(plus(g, scale(-1, h))), y)
        hit = lambda i: pair(h, f[i]) + pair(g, r[i])
        for word in dict.fromkeys(words()):
            u = read(word, x)
            require(u == factored(f, r, noise, word, x), ("factor", seed, word))
            count["factor"] += 1
            target = Z if word else x
            for a, c in [(read, undo), (undo, read)]:
                require(shuffle(a, c, word, x) == target, ("undo", seed, word))
                count["inverse"] += 1
            if len(word) == 2:
                count["reject"] += shuffle(read, wrong, word, x) != target
            passage = plus(scale((-1) ** len(word), read(word, eq(x))),
                           *(scale(s * hit(i), read(sub, x)) for s, i, sub in incidences(word)))
            require(eq(u) == passage, ("equation", seed, word))
            count["equation"] += 1
            if len(set(word)) < len(word):
                require(u == Z, "repeated literal label")
                count["coincidence"] += 1
            for j in range(len(word)-1):
                swap = word[:j] + word[j:j+2][::-1] + word[j+2:]
                require(u == scale(-1, read(swap, x)), "adjacent transposition")
                count["skew"] += 1
        for j in range(16):
            for word in [(1, 4), (1, 2, 4), (3, 2, 0, 1), (0, 2, 5, 1, 4)]:
                y = unit(j, 16)
                require(read(word, y) == factored(f, r, noise, word, y), "basis action")
                count["factor"] += 1
    require(all(v > 0 for v in count.values()), count)
    print("PASS signed", count)


if __name__ == "__main__":
    main()
