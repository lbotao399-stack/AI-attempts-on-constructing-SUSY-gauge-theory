"""Finite controls for the actual spin and contact conventions.

Use integer sparse rows, with denominator 50 for a centered difference.
The order recursion is evaluated in the exterior algebra on one site.
These checks do not test any asymptotic correlation estimate.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import comb, prod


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
def row(n, x, a, mu, flat=False):
    y, z = (shifted(n, x, mu, j) for j in (1, -1))
    # The seam belongs to the start of the directed link. At n = 2
    # forward and backward entries must be added at the same site.
    out = Counter()
    for b in colors:
        front = (den//2)*(a == b) if flat else link(x, mu)[a][b]
        back = (den//2)*(a == b) if flat else link(z, mu)[b][a]
        out[y, b] += (-1 if x[mu] == n-1 else 1) * front
        out[z, b] -= (-1 if z[mu] == n-1 else 1) * back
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


def chain(n, x, a, steps, flat=False):
    # Integers with common denominator den ** len(steps).
    values = {(x, a): 1}
    for mu in steps:
        following = Counter()
        for (site, color), coeff in values.items():
            if coeff:
                collect(following, coeff, row(n, site, color, mu, flat))
        values = following
    return values


def block_price(left, right):
    # In the returning paths the number of forward steps equals
    # the number of backward ones. Transposition supplies the extra sign.
    price = 1
    for a, b in zip(left, right):
        m = a+b
        if m % 2:
            return 0
        price *= (-1)**(m//2+b) * comb(m, m//2) * (den//2)**m
    return price


def contract(left, right):
    return sum(c * right.get(j, 0) for j, c in left.items())


def long_transport():
    x = (0, 0, 0, 0)
    count = active = 0
    for order in permutations(directions):
        for left, right in (
                ((1, 0, 2, 1), (1, 2, 0, 1)),
                ((3, 1, 0, 0), (1, 3, 0, 0)),
                ((0, 1, 1, 1), (2, 1, 1, 1)),
                ((1, 0, 1, 2), (1, 2, 3, 0)),
                ((2, 2, 0, 2), (0, 0, 2, 0)),
                ((3, 2, 1, 0), (1, 1, 1, 1)),
                ((1, 1, 1, 2), (1, 1, 1, 2))):
            # Each coordinate has fewer than five total steps.
            # Many combined lengths exceed the side of the torus.
            price = block_price(left, right)

            def matrix(lengths):
                ds = tuple(mu for mu in order for _ in range(lengths[mu]))
                return [chain(5, x, a, ds) for a in colors]

            f, g = matrix(left), matrix(right)
            for a, b in product(colors, repeat=2):
                v = contract(f[a], g[b])
                require(v == price*(a == b), "blocks and seams")
                count += 1
                active += int(v != 0)
    for k in range(11):
        for l in range(11-k):
            f = chain(11, x, 0, (3,)*k)
            g = chain(11, x, 0, (3,)*l)
            require(contract(f, g) == block_price([k], [l]), "long axial return")
            count += 1
    # Reversing one of two different directions brings back a loop.
    # Summing colors keeps that dependence in the gauge singlet.
    f = [chain(5, x, a, (0, 1)) for a in colors]
    g = [chain(5, x, a, (1, 0)) for a in colors]
    contrast = sum(contract(f[a], f[a])-contract(f[a], g[a]) for a in colors)
    require(contrast == 3842688, "plaquette in the reversed pair")
    for a in colors:
        require(chain(5, x, a, (0, 1), flat=True) == chain(5, x, a, (1, 0), flat=True),
                "commuting flat transport")
    # A three-step return around one cycle is outside the strict bound.
    require(any(chain(3, x, a, (0,)*3).get((x, b), 0) for a, b in product(colors, repeat=2)),
            "axial winding at equality")
    return count, active, contrast


def graded_insert(w, scale):
    # The free-algebra recursion, with None for a scalar curvature
    # factor. No division, sorting or exterior cancellation is used.
    terms = Counter({(): 1})
    for a in reversed(w):
        new = Counter()
        for u, c in terms.items():
            collect(new, c, {(a,)+u: 1})
            if a is not None:
                sign = 1
                for j, b in enumerate(u):
                    if b is not None:
                        pair = sign * spin(a, b)
                        if pair:
                            collect(new, c*scale*pair, {u[:j]+u[j+1:]: 1})
                        sign *= -1
        terms = new
    return terms


@lru_cache(maxsize=None)
def recursive_order(w, scale):
    if not w:
        return Counter({(): 1})
    a, tail = w[0], w[1:]
    out = Counter({(a,)+q: c for q, c in recursive_order(tail, scale).items()})
    if a is not None:
        for j, b in enumerate(tail):
            if b is not None and spin(a, b):
                m = sum(x is not None for x in tail[:j])
                collect(out, -scale*(-1)**m*spin(a, b),
                        recursive_order(tail[:j]+tail[j+1:], scale))
    return out


def higher_words():
    words = list(product((0, 3, 6, 9), repeat=5))
    words.extend([(0, None, 3, 6, 9, 0, None, 3), (0, 3)*6,
                  (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11),
                  (None, 0, None, 3, 9, None, 6, 10, 7, 9, 6, None)])
    for w in words:
        for scale in (1, 27):
            result = Counter()
            for u, coeff in graded_insert(w, scale).items():
                collect(result, coeff, recursive_order(u, scale))
            require(result == Counter({w: 1}), "higher free-algebra comparison")
    return 2*len(words)


if __name__ == "__main__":
    total = transport()
    count = algebra()
    print(f"PASS {total} two-step rows, {count} cubic projections, 144 pairs, "
          "four singlet squares and winding and color controls")
    four, changed, turns = quartic()
    print(f"PASS {four} ordered quartic words and inverse transforms, "
          f"{changed} nonzero free corrections, {turns} adjoint rotations")
    paths, live, contrast = long_transport()
    print(f"PASS {paths} block products, {live} nonzero entries across the 24 axis orders, "
          f"singlet contrast {contrast}/{den**4}, {higher_words()} higher words")
