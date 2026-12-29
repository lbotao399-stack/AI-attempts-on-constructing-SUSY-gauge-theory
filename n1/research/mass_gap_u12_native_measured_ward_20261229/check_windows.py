"""Rational tests for full-height tensors, grouped complements and mass costs."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import prod, factorial, isqrt
from pathlib import Path
from random import Random
import runpy


HERE = Path(__file__).parent
signed = runpy.run_path(str(HERE / "check_signed.py"))
gauge = runpy.run_path(str(HERE / "check_gauge.py"))
entry, pair, plus, scale, charge, packet, pfaff, fixture, require, unit = (
    signed[k] for k in ("entry", "pair", "plus", "scale", "charge", "packet", "pfaff",
                         "fixture", "require", "unit"))
wedge, density = gauge["wedge"], gauge["density"]


def norm(x):
    return sum(map(abs, x))


def price(m, n):
    return factorial(n) * (m+1)**n


def rate(m, n):
    return n * m**max(0, n-1)


def tensor(seed, r, count):
    rng = Random(seed)
    fine, coarse = Q(), {}
    for a in range(4):
        size = [rng.randrange(1, 5) for _ in range(r)]
        x = [[Q(rng.randrange(-7, 8), 10) for _ in range(length)] for length in size]
        y = [[Q(rng.randrange(-4, 5), 100) for _ in range(length)] for length in size]
        e = max([Q()] + [norm(plus(u, scale(-1, v))) for u, v in zip(x, y, strict=True)])
        m = max([Q(1)] + [norm(u) for u in x + y])
        delta = max([Q()] + [norm(u) for u in y])
        total, tx, ty = Q(), Q(), Q()
        for c in product(*(range(length) for length in size)):
            first = prod(x[j][k] for j, k in enumerate(c))
            second = prod(y[j][k] for j, k in enumerate(c))
            total += abs(first - second)
            tx += abs(first)
            ty += abs(second)
            # Both the multiplier and the bin see the full height tuple.
            joint = prod(1 + i for i in c) + sum(c)
            mask = Q((-1)**(a + sum(c)) * (joint % 7), 6)
            value = mask * (first - second)
            target = (joint % 5, (sum(c)+a) % 3)
            coarse[target] = coarse.get(target, Q()) + value
            count["tuples"] += 1
        require(tx == prod(map(norm, x)) and ty == prod(map(norm, y)), "factorization")
        require(total <= rate(m, r) * e, "variation cost")
        require(tx <= rate(m, r) * e + delta**r, "marked cost")
        fine += total
        count["tensors"] += 1
    require(norm(coarse.values()) <= fine, "joint cells")
    count["bins"] += len(coarse)


def matching(seed, count):
    f, r, noise, _ = fixture(seed)
    # Direct four-generator integral, vacuum 2 times 3, in physical order.
    a = ((0, 2, 0, 0), (-2, 0, 0, 0), (0, 0, 0, 3), (0, 0, -3, 0))
    ds = density(a)
    vacuum = ds[15]
    require(vacuum == 6, "orientation")
    x = unit(0, 16)
    read = lambda y: Q(wedge(y, ds)[15], vacuum)
    op = lambda i, y: entry(f[i], r[i], y)
    b = lambda i, j: pair(r[i], f[j]) + noise[i][j]
    actual = packet(op, b)

    def spectral(i, j):
        return tuple(Q(r[i][u] * r[j][u+1] - r[i][u+1] * r[j][u], mass)
                     for u, mass in [(0, 2), (2, 3)])

    def cov(i, j):
        return sum(spectral(i, j)) - pair(r[j], plus(f[i], r[i])) + b(i, j)

    def marked(i, j):
        h = (i + j + seed) % 4
        # A hard decision on the first whole block, a smooth one on the second.
        c, d = spectral(i, j)
        return (c if h < 2 else Q(), d * Q(h, 3))

    sub = lambda i, j: sum(marked(i, j))
    low = packet(op, lambda i, j: b(i, j) - sub(i, j))
    bad = packet(op, lambda i, j: -sub(i, j))
    pairs = list(product(range(6), repeat=2))
    m = max([Q(1)] + [norm(marked(*ij)) for ij in pairs])
    delta = Q(1, 20)
    tiny = lambda i, j: scale(delta / m, marked(i, j))
    e = max(norm(plus(marked(*ij), scale(-1, tiny(*ij)))) for ij in pairs)
    for n in range(7):
        for word in combinations(range(6), n):
            uncut = read(actual(word, x))
            trimmed = read(low(word, x))
            require(uncut == pfaff(word, cov), ("Wick", seed, word))
            require(trimmed == pfaff(word, lambda i, j: cov(i, j)-sub(i, j)), "same contacts")
            count["Wick"] += 2
            if trimmed != read(bad(word, x)):
                count["lost contact rejected"] += 1
            w = max(abs(read(actual(subword, x))) for k in range(n+1)
                    for subword in combinations(word, k))
            k = 2*w + 1
            expense, small = 2**n * price(m, n) * k, 2**n * price(1, n) * delta
            require(abs(trimmed - uncut) <= expense * e + small * w, "low cost")
            for d in range(1, (6-n)//2 + 1):
                free = [j for j in range(6) if j not in word]
                seq = [(free[2*i], free[2*i+1]) for i in range(d)]
                mass = sum(abs(trimmed * prod(marked(*ij)[h] for ij, h in zip(seq, c, strict=True)))
                           for c in product(range(2), repeat=d))
                p = rate(m, d) * (expense * m + k) + delta**d * expense
                q = delta**d * (small+1)
                require(mass <= p*e + q*w, "grouped high cost")
                count["grouped"] += 1


def heights(count):
    rng = Random(737)
    for _ in range(665):
        m, a, b = Q(1, 1024), Q(1, 8), Q(1, 4)
        d = (m, Q(1, 64), Q(1, 32), Q(2, 3), Q(1))
        x, y = [[Q(rng.randrange(8), 3) for _ in d] for _ in range(2)]
        z = [u*v/t for u, v, t in zip(x, y, d, strict=True)]
        w = [min(1, t/(a*b)) * Q(rng.randrange(-7, 8), 7) for t in d]
        cutoff = norm([u*v for u, v in zip(z, w, strict=True)])
        rhs = sum(u*u for u in x) * sum(v*v for v in y)
        require((a*b*cutoff)**2 <= rhs and (m*norm(z))**2 <= rhs, "two height costs")
        count["heights"] += 1
    # Both upward roundings, theta = 1/2. Check the actual integer
    # thresholds and the sign of the large scale damping exponent.
    for n in range(1, 50000):
        u = isqrt(n-1) + 1
        v = isqrt(u-1) + 1
        require((u-1)**2 < n <= u*u and (v-1)**2 < u <= v*v, "rounding")
        if u >= 81:
            require(3*v - u <= -isqrt(u), "exponent loss")
        count["depth"] += 1


def main():
    count = dict.fromkeys(["tuples", "tensors", "bins", "Wick", "lost contact rejected",
                           "grouped", "heights", "depth"], 0)
    for seed in range(30):
        for r in range(5):
            tensor(seed*31+r, r, count)
    for seed in range(12):
        matching(seed+61, count)
    heights(count)
    require(all(n > 0 for n in count.values()), count)
    print("PASS windows", count)


if __name__ == "__main__":
    main()
