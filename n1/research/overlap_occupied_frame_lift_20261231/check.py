"""Rational SU(2) clipping on a four-torus and a noncommuting column check."""

from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product


def require(ok, name):
    if not ok:
        raise ValueError(name)


def axes(u, v, mu):
    return tuple([u] + [v if i == mu else 0 for i in range(3)])


@cache
def rotation(n, mu):
    return axes(Q(n*n-1, n*n+1), Q(2*n, n*n+1), mu)


one = (1, 0, 0, 0)
radius = Q(1, 240)
cut = radius**2
eta = Q(1, 16)


@cache
def inv(q):
    a, b, c, d = q
    return a, -b, -c, -d


@cache
def mul(p, q):
    a, b, c, d = p
    w, x, y, z = q
    return (a*w - b*x - c*y - d*z, a*x + b*w + c*z - d*y,
            a*y - b*z + c*w + d*x, a*z + b*y - c*x + d*w)


def path(*qs):
    value = one
    for q in qs:
        value = mul(value, q)
    return value


def d2(p, q=one):
    return 2 - 2*mul(p, inv(q))[0]


def clip(v, u, g, h):
    z = path(g, v, inv(h), inv(u))
    t = d2(z)
    if t <= cut:
        result, region = z, "identity"
    elif t >= 4*cut:
        result, region = one, "exterior"
    else:
        # The only interior chord sampled here is the square of q below.
        # Choose an admissible smooth cutoff through value 1/2 there.
        q = rotation(640, 0)
        require(t == d2(mul(q, q)), "unexpected intermediate chord")
        result = tuple(Q(a+b, 2*q[0]) for a, b in zip(one, z))
        require(mul(result, result) == z and result[0] > 0, "principal half-angle")
        region = "transition"
    require(d2(result) <= 4*cut, "clip cap")
    return path(inv(g), result, u, h), region


@cache
def step(x, mu, l=1):
    v = list(x)
    v[mu] = (v[mu] + l) % 6
    return tuple(v)


def at_root(x):
    return tuple(3*((u+1)//3) % 6 for u in x)


def serial(x):
    return sum(u * (6**i) for i, u in enumerate(x))


def frame(x):
    if x == at_root(x):
        return one
    return axes(0, 1, (sum(x) + serial(x)) % 3)


def gauge(x):
    return rotation(2 + serial(x) % 5, (sum(x) + 1) % 3)


def replica(x, mu):
    if x[mu] % 3 != 1:
        return one
    return rotation(151 + sum(at_root(x)) % 5, mu % 3)


def raw_defect(x, mu):
    if x[mu] % 3 != 1 and all(v % 3 == 0 for v in x[mu+1:]):
        return one
    axis = (mu + sum(x)) % 3
    q = rotation(640, axis)
    return (rotation(960, axis), mul(q, q), axes(0, 1, axis))[(serial(x) + mu) % 3]


def recover(links, x):
    y = at_root(x)
    g = one
    for mu in range(4):
        if x[mu] % 3 == 1:
            g = mul(g, links[y, mu])
            y = step(y, mu)
        elif x[mu] % 3 == 2:
            y = step(y, mu, -1)
            g = mul(g, inv(links[y, mu]))
    return g


def plaquette(links, x, mu, nu):
    return path(links[x, mu], links[step(x, mu), nu],
                inv(links[step(x, nu), mu]), inv(links[x, nu]))


def frames():
    sites = list(product(range(6), repeat=4))
    raw, coarse, moved, new = {}, {}, {}, {}
    for x, mu in product(sites, range(4)):
        y = step(x, mu)
        u = coarse[x, mu] = replica(x, mu)
        v = raw[x, mu] = path(inv(frame(x)), raw_defect(x, mu), u, frame(y))
        moved[x, mu] = path(gauge(x), v, inv(gauge(y)))
    g = {x: recover(raw, x) for x in sites}
    h = {x: recover(moved, x) for x in sites}
    for x in sites:
        require(g[x] == frame(x), "raw tree")
        require(h[x] == path(gauge(at_root(x)), g[x], inv(gauge(x))), "moved tree")
    counts = Counter()
    for x, mu in raw:
        y = step(x, mu)
        v, u = raw[x, mu], coarse[x, mu]
        z, region = clip(v, u, g[x], g[y])
        new[x, mu] = z
        require(mul(z, inv(z)) == one, "unitarity")
        require(clip(inv(v), inv(u), g[y], g[x]) == (inv(z), region), "reversal")
        kt = path(gauge(at_root(x)), u, inv(gauge(at_root(y))))
        target = path(gauge(x), z, inv(gauge(y)))
        require(clip(moved[x, mu], kt, h[x], h[y]) == (target, region), "covariance")
        if region == "identity":
            require(z == v, "plateau")
        counts[region] += 1
    require(len(counts) == 3, "cutoff regimes")
    squares = rough = roots = winding = 0
    for x in sites:
        for mu, nu in combinations(range(4), 2):
            p = plaquette(new, x, mu, nu)
            u = plaquette(coarse, x, mu, nu)
            require(d2(u) < eta**2, "coarse cap")
            require(d2(path(g[x], p, inv(g[x])), u) <= (8*radius)**2, "plaquette telescope")
            require(d2(p) <= (eta + 8*radius)**2, "new cap")
            rough += d2(plaquette(raw, x, mu, nu)) > 1
            squares += 1
        if x == at_root(x):
            for mu in range(4):
                p = path(*(new[step(x, mu, j), mu] for j in range(3)))
                u = coarse[step(x, mu, 1), mu]
                require(d2(p, u) <= (6*radius)**2, "straight root cap")
                sign = (-1)**sum(step(x, mu, j)[mu] == 5 for j in range(3))
                require(sign == (-1)**(x[mu]//3), "signed lift")
                winding += sign < 0
                roots += 1
    require(rough > 0 and winding == 32, "exercise rough edges and seams")
    print("PASS", len(raw), "links", dict(counts), "with reversal and gauge change")
    print("PASS", squares, "plaquettes,", rough, "raw beyond 1,", roots,
          "root paths,", winding, "with a minus sign")

    # Two pure gauges can have identical plaquette and root products
    # while a single transported adjoint vector differs by the diameter.
    i, j = axes(0, 1, 0), axes(0, 1, 1)
    require(path(i, inv(i)) == one and d2(path(i, j, inv(i)), j) == 4, "frame error")
    print("PASS adjoint mismatch 2 at zero curvature")


def columns():
    # Test (2) and the two opposite running directions of the collision.
    # Two field coordinates and one remainder. Work on a translation-
    # invariant tree of L^4 children with equal offset weights.
    count, depth = 3**4, 9

    def mat(a, b):
        return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]

    def plus(a, b, sign=1):
        return [[x + sign*y for x, y in zip(r, s)] for r, s in zip(a, b)]

    def div(a, k):
        return [[Q(x, k) for x in r] for r in a]

    def inverse(a):
        (b, c), (d, e) = a
        return div([[e, -c], [-d, b]], b*e-c*d)

    unit = [[1, 0], [0, 1]]
    d = {depth: unit + [[0, 0]]}
    m, z = {}, {}
    q = {depth: [[0], [0], [0]]}
    forcing = {s: [[s-2], [2*s-1], [1]] for s in range(depth)}
    op = {s: div([[150, s+1, 2], [-1, 151-s, 5], [3, -s, 1]], 4096)
          for s in range(depth)}
    for s in reversed(range(depth)):
        b = mat(op[s], d[s+1])
        m[s] = inverse(b[:2])
        d[s] = mat(b, m[s])
        require(d[s][:2] == unit, "normalized reading")
        a = plus(div(mat(op[s], q[s+1]), Q(1, count)), forcing[s])
        z[s] = a[:2]
        q[s] = plus(a, mat(d[s], z[s]), -1)
        require(q[s][:2] == [[0], [0]], "projected reading")
    c = {0: unit}
    v = {0: [[0], [0]]}
    for s in range(depth):
        c[s+1] = mat(m[s], c[s])
        v[s+1] = div(mat(m[s], plus(v[s], z[s], -1)), count)
        require(mat(op[s], mat(d[s+1], c[s+1])) == mat(d[s], c[s]), "physical inputs")
        u = [[0], [0]]
        for t in range(s+1):
            term = z[t]
            for j in range(t, s+1):
                term = div(mat(m[j], term), count)
            u = plus(u, term, -1)
        require(v[s+1] == u, "ancestor order")
    require(c[2] != mat(m[0], m[1]), "must see order")
    full = mat(d[depth], v[depth])
    for s in reversed(range(depth)):
        full = plus(div(mat(op[s], full), Q(1, count)), forcing[s])
        require(full == plus(q[s], mat(d[s], v[s])), "collision restoration")
    print("PASS", depth, "levels, ordered inverse, ancestor sum and restored recurrence")


if __name__ == "__main__":
    frames()
    columns()
