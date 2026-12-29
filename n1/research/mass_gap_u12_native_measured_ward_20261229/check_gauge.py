"""Independent polynomial differentiation and top-degree exterior extraction."""
from fractions import Fraction
from itertools import product, permutations
from math import comb
from pathlib import Path
from random import Random
import runpy


common = runpy.run_path(str(Path(__file__).with_name("check_signed.py")))
plus, scale, unit, charge, pair, odd, entry, skew, fixture, packet, shuffle, orientation, require = (
    common[k] for k in ("plus", "scale", "unit", "charge", "pair", "odd", "entry",
                        "skew", "fixture", "packet", "shuffle", "orientation", "require"))
Z, Z4 = (0,) * 16, (0,) * 4


def derivative(points):
    # Lagrange weights on consecutive integers. Exact for degree at
    # most len(points)-1. No derivative of the contact is used here.
    d = len(points) - 1
    return plus(*(scale(Fraction((-1) ** (j-1) * comb(d, j), j),
                        plus(points[j], scale(-1, points[0]))) for j in range(1, d+1)))


def vec_mul(v, matrix):
    return tuple(sum(c * a for c, a in zip(v, col, strict=True)) for col in zip(*matrix))


def spin(s, x):
    # C b = 2 S. Use the entire ordered sum including its scalar part.
    def z(i, y):
        return entry(Z4, unit(i), y)

    return plus(*(scale(-s[i][j], z(i, z(j, x))) for i, j in product(range(4), repeat=2)))


def gauge(seed, count):
    f, r, noise, x = fixture(seed)
    df, dr, dn, dx = fixture(seed + 137)
    s = skew(Random(seed + 19), 4)
    w = [scale(-2, vec_mul(charge(row), s)) for row in f]
    force = 5 - seed % 8

    def family(t):
        tf = [plus(a, scale(t, b)) for a, b in zip(f, df, strict=True)]
        tr = [plus(a, scale(t, b)) for a, b in zip(r, dr, strict=True)]
        return packet(lambda i, y: entry(tf[i], tr[i], y),
                      lambda i, j: pair(tr[i], tf[j]) + noise[i][j] + t * dn[i][j])

    reads = [family(t) for t in range(8)]
    read = reads[0]

    def variation(word, y, omit=False):
        if len(word) == 1:
            i, = word
            return entry(df[i], plus(dr[i], w[i]), y)
        if len(word) == 2:
            i, j = word
            k = pair(df[i], r[j]) - pair(df[j], r[i]) + dn[i][j]
            return scale(k if omit else k - pair(w[i], f[j]), y)
        return Z

    words = [()] + list(permutations(range(5), 2)) + list(product(range(3), repeat=3))
    words += list(permutations([1, 3, 4, 5])) + [(1, 4, 0, 2, 5), (3, 5, 2, 4, 1, 0)]
    for word in words:
        vals = [reads[t](word, plus(x, scale(t, dx))) for t in range(len(word)+2)]
        lhs = plus(derivative(vals), scale(force, vals[0]), spin(s, vals[0]))
        core = read(word, plus(dx, scale(force, x), spin(s, x)))
        rhs = plus(core, shuffle(read, variation, word, x))
        require(lhs == rhs, ("gauge", seed, word))
        count["gauge"] += 1
        if len(word) == 2:
            wrong = plus(core, shuffle(read, lambda k, y: variation(k, y, True), word, x))
            count["missing response rejected"] += lhs != wrong
    for j in range(16):
        y = unit(j, 16)
        for i in range(6):
            a = spin(s, entry(f[i], r[i], y))
            b = entry(f[i], r[i], spin(s, y))
            require(plus(a, scale(-1, b)) == entry(Z4, w[i], y), "commutator")
            count["commutator"] += 1


def wedge(a, b):
    out = [0] * 16
    for i, u in enumerate(a):
        if not u:
            continue
        for j, v in enumerate(b):
            if i & j or not v:
                continue
            inversions = sum((j & ((1 << k) - 1)).bit_count() for k in range(4) if i & (1 << k))
            out[i | j] += (-1) ** inversions * u * v
    return tuple(out)


def density(a):
    # Direct product of the six exterior factors in a fresh order.
    x = unit(0, 16)
    for i, j in [(0, 3), (1, 3), (0, 1), (2, 3), (0, 2), (1, 2)]:
        x = wedge(x, plus(unit(0, 16), scale(a[i][j], unit((1 << i) | (1 << j), 16))))
    return x


def exterior(seed, count):
    rng = Random(seed)
    a = skew(rng, 4)
    if seed % 3 == 0:
        a = (Z4,) * 4
    elif seed % 3 == 1:
        a = (unit(1), scale(-1, unit(0)), Z4, Z4)
    b = skew(rng, 4)
    ds = [density([plus(u, scale(t, v)) for u, v in zip(a, b, strict=True)]) for t in range(3)]
    for m in range(16):
        x = unit(m, 16)
        val = [wedge(x, d)[15] for d in ds]
        restore = change = 0
        for i, j in product(range(4), repeat=2):
            u = wedge(x, wedge(unit(1 << i, 16), unit(1 << j, 16)))
            v = wedge(u, ds[0])[15]
            restore += a[i][j] * v
            change += b[i][j] * v
        require(restore == (4 - m.bit_count()) * val[0], "counted law")
        require(2 * derivative([(v,) for v in val])[0] == change, "undivided derivative")
        count["degree"] += 1
        if not ds[0][15] and change:
            count["zero vacuum nonzero derivative"] += 1
        for j in range(4):
            # At the left of a word, multiplication by z A acts as
            # MINUS the deletion by z. This includes singular A.
            q = wedge(odd(a[j], Z4, x), ds[0])[15]
            t = wedge(odd(Z4, unit(j), x), ds[0])[15]
            require(q == -t, "left deletion")
            count["left deletion"] += 1


def main():
    count = dict.fromkeys(["gauge", "missing response rejected", "commutator", "degree",
                           "zero vacuum nonzero derivative", "left deletion"], 0)
    for seed in range(8):
        gauge(seed, count)
    for seed in range(27):
        exterior(seed, count)
    require(all(n > 0 for n in count.values()), count)
    print("PASS gauge", count)


if __name__ == "__main__":
    main()
