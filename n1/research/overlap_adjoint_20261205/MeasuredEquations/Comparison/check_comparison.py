"""Exact finite checks of the marked-run argument and endpoint counts."""
from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod


counts = Counter()


def check(name, test):
    if not test:
        raise AssertionError(name)
    counts[name] += 1


# Binary tetrahedral subgroup of SU(2), in units of one half.
O = (0, 0, 0, 0)
axes = tuple(tuple(2 * int(i == j) for j in range(4)) for i in range(4))
one, i, j, k = axes


def neg(a):
    return tuple(-x for x in a)


G = axes + tuple(map(neg, axes)) + tuple(product((-1, 1), repeat=4))


@lru_cache(None)
def mul(a, b):
    w, x, y, z = a
    t, u, v, r = b
    raw = (w*t-x*u-y*v-z*r, w*u+x*t+y*r-z*v,
           w*v-x*r+y*t+z*u, w*r+x*v-y*u+z*t)
    if any(x % 2 for x in raw):
        raise ArithmeticError(raw)
    return tuple(x // 2 for x in raw)


@lru_cache(None)
def inv(a):
    # Quaternion conjugation is linear on a tangent to a unit quaternion.
    return (a[0], -a[1], -a[2], -a[3])


def ad(a, v):
    return mul(mul(a, v), inv(a))


def word(*xs):
    q = one
    for x in xs:
        q = mul(q, x)
    return q


def checks_runs():
    for a, b in product(G, repeat=2):
        check("closed unit products", mul(a, b) in G and mul(a, inv(a)) == one)
    # Four independent, usually noncentral, products including a nontrivial
    # prefix and suffix of the central window. Iterate all A, B, C and axes.
    left, prefix, middle, suffix, right = G[8], G[11], G[17], G[22], G[13]
    noncommuting = repeated = negative = 0
    for t, b in product((i, j, k), G):
        sums = Counter()
        one_sided = Counter()
        T0 = ad(middle, t)
        g = next(g for g in G if ad(g, T0) == neg(T0))
        for a, c in product(G, repeat=2):
            # B = middle * U_e * suffix. The weak mark moves to "left".
            ue = word(inv(middle), b, inv(suffix))
            p = word(prefix, a, middle)
            direct = word(left, p, t, ue, suffix, c, right)
            moved = word(left, ad(p, t), p, ue, suffix, c, right)
            noncommuting += direct != word(left, t, p, ue, suffix, c, right)
            check("transport to preceding bond", direct == moved)
            z = word(a, b, c)
            dz = word(ad(a, T0), z)
            check("forward hit", direct == word(left, prefix, dz, right))
            check("inverse hit", inv(dz) == neg(word(inv(z), dz, inv(z))))
            ap, cp = mul(a, g), word(inv(b), inv(g), b, c)
            check("same through product", word(ap, b, cp) == z)
            check("reversed generator", word(ad(ap, T0), z) == neg(dz))
            # Differentiate separate positions of Z R Z^{-1} S Z. Also
            # retain an arbitrary value table on the common product.
            hits = (word(dz, right, inv(z), left, z),
                    word(z, right, inv(dz), left, z),
                    word(z, right, inv(z), left, dz))
            repeated += len(set(hits)) > 1
            for h, hit in enumerate(hits):
                for q, x in enumerate(hit):
                    sums[z, h, q] += x
                    if c == one:
                        one_sided[z, h, q] += x
        # Each entry at each retained Z vanishes. Any table on Z is allowed.
        check("conditional sum at each Z", not any(sums.values()))
        negative += any(one_sided.values())
    check("one stretch alone fails", negative == len(G)*3)
    check("untwisted transfer fails", noncommuting > 0)
    check("repeated hits differ", repeated > 0)


def checks_circle():
    # On a circle test every interval, every mark and all placements of
    # other reads. D=1, distances through 7, and a guard of 8 bonds.
    n, guard = 37, 8
    for start, length in product(range(n), range(1, n+1)):
        ends = (start, (start+length) % n)
        read = {(start+u) % n for u in range(length)}
        exc = {e for e in range(n)
               if any(min((e-v) % n, (v-e) % n) <= guard for v in ends)}
        check("exception count", len(exc) <= (2*guard+1)*2)
        for e in set(range(n)) - exc:
            window = {(e+q) % n for q in range(-7, 4)}
            check("unbroken run on circle", window <= read or read.isdisjoint(window))


def checks_sites():
    # Test the convolution step for all small cyclic position sums. Powers
    # here are rational integer kernels with a sharp peak at the origin.
    for n in range(2, 8):
        w = [max(1, 9 // (1+min(i, n-i))**2) for i in range(n)]
        for b in range(2, 6):
            direct = sum(prod(w[(v[i-1]-v[i]) % n] for i in range(b))
                         for v in product(range(n), repeat=b))
            u = w
            for _ in range(b-1):
                u = [sum(u[j]*w[(i-j) % n] for j in range(n)) for i in range(n)]
            check("cycle convolution", direct == n*u[0])
            check("cycle bound", direct <= n*sum(x*x for x in w)*sum(w)**(b-2))
    for h, m in product(range(1, 75), range(1, 131)):
        check("deleted path", min(h**4, m)**2 <= h**4*m)
    # Five labels with arbitrary equal, unequal and repeated roots.
    for v in product(range(4), repeat=5):
        cap = 5
        K = lambda x: (5-abs(x))**2
        costs = [[K(x-y) for j, y in enumerate(v) if j != i] +
                 [K(x-3), cap] for i, x in enumerate(v)]
        check("witness majorant", prod(map(max, costs)) <= prod(map(sum, costs)))


if __name__ == "__main__":
    checks_runs()
    checks_circle()
    checks_sites()
    for name, n in counts.items():
        print(f"{name}: {n}")
    print("PASS", sum(counts.values()), "exact comparisons")
