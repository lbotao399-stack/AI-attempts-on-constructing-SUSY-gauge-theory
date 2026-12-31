"""Finite controls for the actual spin and contact conventions.

Use integer sparse rows, with denominator 50 for a centered difference.
The order recursion is evaluated in the exterior algebra on one site.
These checks do not test any asymptotic correlation estimate.
"""

from collections import Counter
from functools import lru_cache
from itertools import product
from math import prod


def require(test, label):
    if not test:
        raise ArithmeticError(f"contact regression in {label}")


colors = range(3)
directions = range(4)
den = 50


def shifted(n, x, mu, step):
    return x[:mu] + ((x[mu] + step) % n,) + x[mu + 1:]


@lru_cache(maxsize=None)
def link(x, mu):
    # A rotation of a coordinate plane, with cos = -7/25, sin = ±24/25.
    # Vary the plane and the orientation across the torus.
    a = (mu + sum((j + 1)*v for j, v in enumerate(x))) % 3
    b, c = (a+1) % 3, (a+2) % 3
    sign = 1 if (x[mu] + x[(mu+1) % 4]) % 2 else -1
    g = [[0]*3 for _ in colors]
    g[a][a] = 25
    g[b][b] = g[c][c] = -7
    g[b][c], g[c][b] = 24*sign, -24*sign
    return g


@lru_cache(maxsize=None)
def row(n, x, a, mu):
    y, z = (shifted(n, x, mu, j) for j in (1, -1))
    # The seam belongs to the start of the directed link. At n = 2
    # forward and backward entries must be added at the same site.
    out = Counter()
    for b in colors:
        out[y, b] += (-1 if x[mu] == n-1 else 1) * link(x, mu)[a][b]
        out[z, b] -= (-1 if z[mu] == n-1 else 1) * link(z, mu)[b][a]
    return out


def transport():
    checks = 0
    for n in (3, 4, 7):
        for x in product((0, 1, n-1), repeat=4):
            for mu, nu, a, b in product(directions, directions, colors, colors):
                r, s = row(n, x, a, mu), row(n, x, b, nu)
                require(r[x, b] == 0, "one difference")
                left = sum(v * row(n, y, c, nu)[x, b] for (y, c), v in r.items())
                right = sum(v * row(n, y, c, mu)[x, a] for (y, c), v in s.items())
                split = sum(v * s[i] for i, v in r.items())
                target = den**2//2 if mu == nu and a == b else 0
                require(left == right == -target and split == target, "placement of differences")
                checks += 1
            for mu, a in product(directions, colors):
                for (y, b), v in row(n, x, a, mu).items():
                    require(row(n, y, b, mu)[x, a] == -v, "transpose including seam")
    # At n = 2 the identity connection gives split coefficient 1.
    # A varying connection also gives entries different from one half.
    x = (0, 0, 0, 0)
    require(any(sum(v*v for v in row(2, x, a, mu).values()) != den**2//2
                for a, mu in product(colors, directions)), "two-step winding control")
    return checks


def spin(i, j):
    # Slot 3*alpha + a. The two blocks of -spinJ * gradingSpin have
    # opposite signs. A contraction at different colors is zero.
    if i % 3 != j % 3:
        return 0
    return {(0, 1): -1, (1, 0): 1, (2, 3): 1, (3, 2): -1}.get((i//3, j//3), 0)


def collect(p, scale, q):
    for w, v in q.items():
        p[w] += scale*v
        if not p[w]:
            del p[w]


def exterior(w):
    if len(set(w)) != len(w):
        return Counter()
    sign = (-1)**sum(a > b for j, a in enumerate(w) for b in w[j+1:])
    return Counter({tuple(sorted(w)): sign})


@lru_cache(maxsize=None)
def ordered(w):
    if not w:
        return exterior(())
    a, t = w[0], w[1:]
    out = Counter()
    for u, v in ordered(t).items():
        collect(out, v, exterior((a,) + u))
    for j, b in enumerate(t):
        collect(out, -(-1)**j*spin(a, b), ordered(t[:j] + t[j+1:]))
    return out


def algebra():
    cubic = 0
    for cols in product(colors, repeat=3):
        value = 1 + sum(prod(1 if x == a else -1 for x in cols) for a in colors)
        require(value == 4*(len(set(cols)) == 3), "invariant cubic projection")
        for spins in product(directions, repeat=3):
            w = tuple(3*i+a for i, a in zip(spins, cols))
            require(not value or ordered(w) == exterior(w), "cubic self-contraction")
            cubic += 1
    require(ordered((0, 3, 1)) != exterior((0, 3, 1)), "noninvariant control")
    for i, j in product(range(12), repeat=2):
        plain = exterior((i, j))
        collect(plain, -spin(i, j), exterior(()))
        require(ordered((i, j)) == plain, "pair subtraction")
    for s, t in ((0, 1), (1, 0), (2, 3), (3, 2)):
        c = spin(3*s, 3*t)
        pairs = [(3*s+a, 3*t+a) for a in colors]
        delta, prediction = Counter(), Counter()
        for p, q in product(pairs, repeat=2):
            collect(delta, 1, ordered(p+q))
            collect(delta, -1, exterior(p+q))
        collect(prediction, 6*c*c, exterior(()))
        for p in pairs:
            collect(prediction, -4*c, exterior(p))
        require(delta == prediction and any(len(w) == 2 for w in delta),
                "singlet square has a surviving bilinear")
    return cubic


def trace(w):
    # The counterterm takes values in the free algebra. Do not
    # anticommute the surviving slots before checking equivariance.
    out = Counter()
    if len(w) == 4:
        for i in range(4):
            for j in range(i+1, 4):
                pair = w[:i] + w[i+1:j] + w[j+1:]
                s = (-1)**(j-i-1) * spin(w[i], w[j])
                if s:
                    collect(out, s, {pair: 1})
    return out


def turn(w, g):
    for indices in product(colors, repeat=len(w)):
        weight = prod(g[i % 3][a] for i, a in zip(w, indices))
        if weight:
            yield tuple(i-i % 3+a for i, a in zip(w, indices)), weight


def quartic():
    # A dense adjoint rotation from the quaternion (1,2,3,4).
    # The common denominator is 30. Four fields and two fields
    # acquire different denominator powers.
    g = ((-20, 4, 22), (20, -10, 20), (10, 28, 4))
    for i, j in product(colors, repeat=2):
        require(sum(a*b for a, b in zip(g[i], g[j])) == 900*(i == j), "rotation")
    checked = active = rotated = 0
    for w in product(range(12), repeat=4):
        p, q, r, s = w
        pf = spin(p, q)*spin(r, s) - spin(p, r)*spin(q, s) + spin(p, s)*spin(q, r)
        mix = trace(w)
        fixed = ordered(w).copy()
        raw = Counter({w: 1})
        # At spacing 1/3 the coefficient of the bilinear is 27.
        collect(raw, 27, mix)
        inverse = raw.copy()
        for word, c in raw.items():
            collect(inverse, -27*c, trace(word))
        require(inverse == {w: 1}, "inverse on free words")
        for pair, c in mix.items():
            collect(fixed, c, ordered(pair))
        expected = exterior(w)
        collect(expected, -pf, {(): 1})
        require(fixed == expected, "corrected product including double contractions")
        active += bool(mix)
        checked += 1
        # Include vanishing contractions, repeated generators and
        # genuine cancellations. Exercise every spin quadruple.
        if (p % 3, q % 3, r % 3, s % 3) in ((0, 0, 1, 2), (0, 1, 0, 1), (2, 2, 2, 2)):
            left, right = Counter(), Counter()
            for word, c in turn(w, g):
                collect(left, c, trace(word))
            for pair, c in mix.items():
                collect(right, 900*c, dict(turn(pair, g)))
            require(left == right, "adjoint rotation on free words")
            rotated += 1
    require(any(trace(w) for w in ((0, 3, 2, 2), (0, 1, 2, 4))), "free word control")
    require(checked == 12**4 and rotated == 3*4**4 and active > 0, "coverage")
    for n in range(2, 24):
        for length in range(1, n, 2):
            require(all((2*k-length) % n for k in range(length+1)), "short odd path")
        if n % 2:
            require((2*n-n) % n == 0, "odd winding at length n")
    return checked, active, rotated


if __name__ == "__main__":
    total = transport()
    count = algebra()
    print(f"PASS {total} two-step rows, {count} cubic projections, 144 pairs, "
          "four singlet squares and winding and color controls")
    four, changed, turns = quartic()
    print(f"PASS {four} ordered quartic words and inverse transforms, "
          f"{changed} nonzero free corrections, {turns} adjoint rotations")
