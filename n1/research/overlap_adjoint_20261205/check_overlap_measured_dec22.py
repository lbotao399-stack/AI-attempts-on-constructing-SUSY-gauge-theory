"""Issue #305. Exact finite checks of the measured thermal tree argument.

Human operator Li Botao. OpenAI Codex GPT-6. These calculations do not
test a limiting probability, a constant in a contour estimate or C14.
Run with Python 3 and SymPy.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

from sympy import I, Matrix, Rational, Symbol, cancel, diag, diff, eye, expand

hits = Counter()


def check(name, truth):
    if not truth:
        raise AssertionError(name)
    hits[name] += 1


def probe_law():
    v = Symbol("v", real=True)
    # Noncommuting positive / negative spectral subspaces and one zero
    # at v = 0.  Differentiate at fixed g, not at fixed Gaussian noise.
    h = Matrix([[v, 2 * v, v**2], [2 * v, 1 - v, 0], [v**2, 0, -2]])
    g = Matrix([1 + I, -2 + 3 * I, 2])
    b = diag(1, Rational(1, 2), Rational(1, 3))
    for den in (2, 5, 13):
        k = h + I * eye(3) / den
        inv = k.inv()
        cov = (inv * inv.H).applyfunc(cancel)
        check(
            "probe covariance",
            ((h**2 + eye(3) / den**2) * cov - eye(3)).applyfunc(cancel).is_zero_matrix,
        )
        check("normalizing Jacobian", cancel(k.det() * k.H.det() * cov.det()) == 1)
        for val in (0, 1, -1):
            sl = {v: val}
            check(
                "endpoint trace",
                cancel(
                    (b**2 * cov).trace().subs(sl)
                    - (b * inv * inv.H * b).trace().subs(sl)
                )
                == 0,
            )
            check(
                "log determinant derivative",
                cancel(
                    diff(k.det(), v).subs(sl) / k.det().subs(sl)
                    - (inv.subs(sl) * k.diff(v).subs(sl)).trace()
                )
                == 0,
            )
        q = expand(((k * g).H * (k * g))[0])
        for order in range(1, 6):
            rhs = sum(
                comb(order, j)
                * (((k * g).diff(v, j)).H * (k * g).diff(v, order - j))[0]
                for j in range(order + 1)
            )
            check("fixed sample derivative", expand(diff(q, v, order) - rhs) == 0)
    # Gaussian exponential moment via its exact rational generating function.
    for n in range(1, 9):
        weights = [F(2 * j + 1, n * n) for j in range(n)]
        check("normalized trace", sum(weights) == 1)
        for t in (F(1, 2), F(-1), F(1, 4), F(-2)):
            check(
                "exponential comparison",
                prod(1 / (1 - t * w) for w in weights) <= 1 / (1 - t),
            )


def path(site, side):
    """Return the head of each positive bond in the hierarchical path."""
    now = [0] * 4
    answer = []
    scale = side // 3
    while scale:
        for axis in range(4):
            for _ in range(scale * ((site[axis] // scale) % 3)):
                now[axis] += 1
                answer.append(tuple(now))
        scale //= 3
    check("path endpoint", tuple(now) == site)
    return answer


def suffixes(left, right):
    k = 0
    for i, j in zip(left, right):
        if i != j:
            break
        k += 1
    return left[k:] + right[k:]


def tree_test(side):
    root = (0,) * 4
    vertices = sorted(product(range(side), repeat=4), key=sum)
    paths = {x: path(x, side) for x in vertices}
    children = defaultdict(list)
    parent = {}
    for x in vertices[1:]:
        p = paths[x][-2] if len(paths[x]) >= 2 else root
        parent[x] = p
        children[p].append(x)
        check("fine tree", paths[x][:-1] == paths[p])
    size = {}
    heavy = {}
    for x in reversed(vertices):
        size[x] = 1 + sum(size[y] for y in children[x])
        if children[x]:
            heavy[x] = max(children[x], key=lambda y: (size[y], y))
    check("all sites", size[root] == side**4)
    levels = {root: 0}
    head = {root: root}
    for x in vertices[1:]:
        p = parent[x]
        light = x != heavy[p]
        levels[x] = levels[p] + int(light)
        head[x] = x if light else head[p]
        check("light-edge size", not light or 2 * size[x] <= size[p])
        check("logarithmic depth", (1 << levels[x]) * size[x] <= side**4)
    rng = Random(522 + side)
    # Each frozen edge length is given in ticks of 1/12.
    for kind in range(3):
        length = {
            x: [12, rng.randrange(1, 13), 1 if x[0] % 3 == 0 else 12][kind]
            for x in vertices[1:]
        }
        pos = {root: 0}
        for x in vertices[1:]:
            pos[x] = 0 if x == head[x] else pos[parent[x]] + length[x]
        for radius in (13, 24, 43):

            def hat(k, v):
                return max(0, radius - abs(v - radius * k))

            groups = defaultdict(list)
            row_of = {}
            for x in vertices:
                chain_ends = {levels[y]: y for y in [root] + paths[x]}
                choices = [y for y in chain_ends.values() if pos[y] >= radius]
                if not choices:
                    label = (root, 0)
                else:
                    y = choices[-1]
                    k = (2 * pos[y] + radius - 1) // (2 * radius)
                    label = (head[y], k)
                    check("active amplitude", 2 * hat(k, pos[y]) >= radius)
                groups[label].append(x)
                row_of[x] = label
            # Use an actual tree diameter, including all members, without
            # enumerating every pair along a long chain.
            for label, group in groups.items():

                def distance(x, y):
                    return sum(length[e] for e in suffixes(paths[x], paths[y]))

                far = max(group, key=lambda y: distance(group[0], y))
                diameter = max(distance(far, y) for y in group)
                check(
                    "group diameter",
                    diameter <= (4 * max(levels.values()) + 5) * radius,
                )
            delta = defaultdict(dict)
            for x in vertices[1:]:
                if head[x] == x:
                    continue
                p = parent[x]
                for k in range(1, pos[x] // radius + 2):
                    pair = (head[x], k)
                    dv = hat(k, pos[x]) - hat(k, pos[p])
                    if dv and pair in groups:
                        delta[pair][x] = dv
                        check("edge Lipschitz", abs(dv) <= length[x])
            used = {}
            for (start, k), steps in delta.items():
                level = levels[start]
                cost = sum(
                    F(12 * dv * dv, length[x] * radius**2) for x, dv in steps.items()
                )
                check("weighted cost", cost <= F(12 * (2 * radius + 24), radius**2))
                for x in steps:
                    key = (level, k % 3, x)
                    check("disjoint supports", key not in used)
                    used[key] = ((start, k), steps[x])
            for x in vertices:
                phases = defaultdict(int)
                for e in paths[x]:
                    for residue in range(3):
                        entry = used.get((levels[e], residue, e))
                        if entry:
                            phases[entry[0]] += entry[1]
                active = {pair: dv for pair, dv in phases.items() if dv}
                labels = [(levels[h], k % 3) for h, k in active]
                check("one active angle", len(set(labels)) == len(labels))
                check("bounded phases", all(0 < dv <= radius for dv in active.values()))
                pair = row_of[x]
                check("singleton frequency", pair[1] == 0 or 2 * active[pair] >= radius)
                for (start, k), dv in active.items():
                    last = max(pos[y] for y in paths[x] if head[y] == start)
                    check("partial path telescoping", dv == hat(k, last))

        if side == 9:
            # The two subcell ends may cancel a partial run. Every
            # intervening length-three run must survive unchanged.
            cell = {x: tuple(i // 3 for i in x) for x in vertices}
            roots = {c: tuple(3 * i for i in c) for c in set(cell.values())}
            coarse = {c: path(c, 3) for c in roots}
            runs = {c: paths[roots[c]][-3:] for c in roots if c != root}
            for _ in range(4000):
                x, y = rng.choices(vertices, k=2)
                a, b = cell[x], cell[y]
                left, right = coarse[a], coarse[b]
                common = len(left) + len(right) - len(suffixes(left, right))
                k = common // 2
                route = left[k:][::-1] + right[k:]
                fine = set(suffixes(paths[x], paths[y]))
                for c in route[1:-1]:
                    check("no interior cancellation", set(runs[c]) <= fine)
                    check(
                        "cost of interior run",
                        sum(length[e] for e in runs[c]) <= sum(length[e] for e in fine),
                    )
            check("partition", set().union(*map(set, groups.values())) == set(vertices))


def orbit_test():
    # Rational unitary noncommuting links. All substitutions use the
    # strict old prefix, including when changes of both signs occur.
    def rot(k):
        c = Rational(1 - k * k, 1 + k * k)
        s = Rational(2 * k, 1 + k * k)
        return Matrix([[c, s], [-s, c]])

    phases = diag((3 + 4 * I) / 5, (3 - 4 * I) / 5)
    links = [(rot(i + 1) * phases ** (i % 3 + 1)).applyfunc(expand) for i in range(9)]

    def act(data, amounts):
        old = eye(2)
        new = eye(2)
        result = []
        n = 0
        for link, amount in zip(data, amounts, strict=True):
            w = (old.H * (phases**amount) * old * link).applyfunc(expand)
            result.append(w)
            old = (old * link).applyfunc(expand)
            new = (new * w).applyfunc(expand)
            n += amount
            check(
                "transported prefix",
                (new - phases**n * old).applyfunc(expand).is_zero_matrix,
            )
        return result

    a = [1, 2, 1, -1, -2, -1, 0, 0, 0]
    b = [0, 0, 0, 0, 0, 0, 2, 1, -1]
    ab = [x + y for x, y in zip(a, b, strict=True)]
    check(
        "commuting rotations",
        act(act(links, a), b) == act(act(links, b), a) == act(links, ab),
    )


def terminal():
    # A gapless and an invertible fixture with noncommuting transported
    # projection. The real blocks are points on the half-overlap circle.
    def circle(z):
        return Matrix([[1, -z], [z, 1]]) / (1 + z * z)

    q = Matrix([[3, 0, 4, 0], [0, 4, 0, 3]]) / 5
    check("coisometry", q * q.T == eye(2))
    for z in (None, 0, 1, 2, 19):
        d = diag(circle(z) if z is not None else Matrix.zeros(2), circle(5))
        check("circle", d.T * d == (d + d.T) / 2)
        for b in (3, 9, 27):
            t = Rational(2, b - 1)
            a = d + t * q.T * q
            m = a.inv()
            x = t * q * m * q.T
            check("noncommuting", d * q.T * q != q.T * q * d)
            check("shifted identity", d * m * q.T == q.T * (eye(2) - x))
            check("real part", (m + m.T) / 2 == m.T * (d.T * d + t * q.T * q) * m)
            check("contraction", (eye(2) - x.T * x).is_positive_semidefinite)
            check("saturated sector", (eye(2) - x).det() == d.det() / a.det())
            # A rational lower test floor using the Frobenius norm squared.
            mu = 1 / (16 * (1 + (m.T * m).trace()))
            r = (d.T * d + mu**2 * eye(4)).inv()
            check(
                "operator factor",
                (5 * eye(2) - q * m.T * r.inv() * m * q.T).is_positive_semidefinite,
            )
            for vec in (Matrix([1, 0]), Matrix([0, 1]), Matrix([3, 4]) / 5):
                v = q.T * vec
                for j in (1, 2, 3, 4):
                    check(
                        "spectral Jensen",
                        (v.T * r * v)[0] ** j <= (v.T * (r**j) * v)[0],
                    )
                    check(
                        "trace domination",
                        (v.T * (r**j) * v)[0] <= (q * (r**j) * q.T).trace(),
                    )
    for exp in range(-5, 22):
        for u in range(1, 19):
            norm = F(u) * F(2) ** exp
            first = 1 / (16 * (1 + norm))
            s = F(1)
            while s / 2 >= first:
                s /= 2
            check("adaptive floor", first <= s < 2 * first and 8 * s * norm <= 1)
            for j in (1, 2, 4):
                check(
                    "fixed floor trace", s ** (-2 * j) <= (16 * (1 + norm)) ** (2 * j)
                )


def powers():
    for k, width, g in product(range(26), range(1, 80), range(50)):
        tau = F(k, 25)
        lam = F(width, 80)
        gamma = F(g, 50)
        geom = tau + 4 * lam
        for j, rate, gap in (
            (1, 2 + gamma, 2 - 2 * gamma - 4 * lam - tau),
            (2, 1 + gamma, 4 - 4 * gamma - 4 * lam - tau),
        ):
            check("terminal power", -4 - 2 * j + geom + 2 * j * rate == -gap)
    check("first example", (2 - 2 * F(1, 10) - 4 * F(2, 5)) / 2 == F(1, 10))
    check("old threshold", 2 * F(1, 10) + 3 * F(2, 5) > 1)
    check("second example", (4 - 4 * F(1, 20) - 4 * F(4, 5) - F(1, 5)) / 4 == F(1, 10))


if __name__ == "__main__":
    probe_law()
    tree_test(3)
    tree_test(9)
    orbit_test()
    terminal()
    powers()
    for label, number in hits.items():
        print(label, number)
    print("PASS", sum(hits.values()), "checks")
