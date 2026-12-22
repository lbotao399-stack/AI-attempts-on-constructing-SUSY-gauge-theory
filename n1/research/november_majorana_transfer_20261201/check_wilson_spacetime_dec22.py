"""Exact finite checks for the signed Wilson spacetime-tree readings.

OpenAI Codex GPT-6 under Li Botao. The checks address finite signs,
powers, trees and insertion algebra, not convergence of interacting QFT.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import isqrt
from random import Random


checks = Counter()
random = Random(270122207)


def verify(name, test):
    if not test:
        raise AssertionError((name, checks[name]))
    checks[name] += 1


def branches(side, endpoint):
    # Return the actual fine sites along the descending ternary tree.
    here = [0] * 4
    yield tuple(here)
    power = side
    while power > 1:
        power //= 3
        for axis, stop in enumerate(endpoint):
            for _ in range((stop // power % 3) * power):
                here[axis] += 1
                yield tuple(here)


def tree_checks():
    for side in (3, 9, 27, 81):
        parents = {}
        cases = (
            product(range(side), repeat=4)
            if side <= 9
            else [tuple(random.randrange(side) for _ in range(4)) for _ in range(200)]
        )
        for endpoint in cases:
            path = list(branches(side, endpoint))
            verify("endpoint", path[-1] == endpoint)
            for a, b in zip(path, path[1:]):
                verify("prefix", parents.setdefault(b, a) == a)
            if len(path) == 1:
                continue
            for _ in range(3):
                i, j = sorted(random.sample(range(len(path)), 2))
                dirs = [
                    next(k for k, (u, v) in enumerate(zip(x, y, strict=True)) if u != v)
                    for x, y in zip(path[i:j], path[i + 1 : j + 1], strict=True)
                ]
                run = longest = 1
                for u, v in zip(dirs, dirs[1:]):
                    run = run + 1 if u == v else 1
                    longest = max(longest, run)
                verify("subarm", 14 * longest >= j - i)

    # Four-dimensional length-two terminal periods. Distinct directed
    # last bonds to a common root must remain distinct after gluing.
    side = 3
    length = 2 * side
    roots = set(product((0, side), repeat=4))
    edges = set()
    for root in roots:
        for endpoint in product(range(side), repeat=4):
            path = [
                tuple((u + v) % length for u, v in zip(root, x, strict=True))
                for x in branches(side, endpoint)
            ]
            edges.update(zip(path, path[1:]))
        for i in range(4):
            other = tuple((v + side * (k == i)) % length for k, v in enumerate(root))
            z = tuple((v + (side - 1) * (k == i)) % length for k, v in enumerate(root))
            verify("last", (z, other) not in edges)
            edges.add((z, other))
    verify("edges", len(edges) == len(roots) * (side**4 - 1 + 4))
    graph = {}
    for x, y in edges:
        graph.setdefault(x, set()).add(y)
        graph.setdefault(y, set()).add(x)
    # Removing all but one root must give a forest, even including all
    # unselected branches. A cycle would violate the short count.
    for keep in roots:
        unseen = set(graph) - (roots - {keep})
        while unseen:
            stack = [(unseen.pop(), None)]
            while stack:
                x, parent = stack.pop()
                for y in graph[x]:
                    if y == parent or (y in roots and y != keep):
                        continue
                    verify("acyclic", y in unseen)
                    unseen.remove(y)
                    stack.append((y, x))


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        yield p + ((n - 1,),)
        for i, block in enumerate(p):
            yield p[:i] + (block + (n - 1,),) + p[i + 1 :]


def components():
    # Positions 0..q-1 belong to the moving anchor, followed by h fixed
    # occurrences. Join the anchor blocks before counting free centers.
    for d in range(9):
        for blocks in partitions(d):
            if any(len(block) < 2 for block in blocks):
                continue
            for q in range(min(3, d) + 1):
                for h in range(d - q + 1):
                    p = d - h - q
                    mobile = sum(min(b) >= q + h for b in blocks)
                    owns_anchor = [b for b in blocks if min(b) < q]
                    if q and all(
                        not any(q <= x < q + h for x in b) for b in owns_anchor
                    ):
                        mobile += 1
                    bound = (p + q - int(h == 1)) // 2 if q <= 1 else 1 + p // 2
                    verify("components", mobile <= bound)
    for p, h, q in product(range(41), range(31), range(4)):
        d = p + h + q
        if d == 1:
            continue
        mobile = (p + q - int(h == 1)) // 2 if q <= 1 else 1 + p // 2
        cost = 5 * p + 3 * (q + h) - 8 * mobile  # twice the power before the front
        if q == 0 and d % 2 == 0 and d:
            verify("ordinary", cost >= 2)
        if d % 2 == 0:
            continue
        if q == 0:
            verify("odd", cost >= 7)
            verify("tied-current", cost + 1 - 6 >= 2)
            verify("free-current", cost + 1 - 2 - 3 >= 3)
            verify("variation", cost - 1 >= 6)
        else:
            exceptional = (q, h, p) in ((2, 1, 0), (3, 0, 0))
            verify("contacts", cost - 1 == 0 if exceptional else cost - 1 >= 2)
            if q == 1:
                verify("current-contact", cost + 1 >= 4)


def sgn(seq):
    return (-1) ** sum(x > y for i, x in enumerate(seq) for y in seq[i + 1 :])


def contacts():
    # Ordered recursive Grassmann contraction against all nonequation
    # columns, compared with the interlacing sign and determinant.
    for d, ordinary, z in product((0, 1, 3), range(5), range(4)):
        n = d + ordinary + z
        for k in range(min(4, n) + 1):
            for selected in combinations(range(n), k):
                for assignment in permutations(selected):
                    word = (
                        list(range(d)) + [-1 - i for i in range(k)] + list(range(d, n))
                    )
                    sign = 1
                    for i, y in enumerate(assignment):
                        pos = word.index(-1 - i)
                        sign *= (-1) ** pos
                        word.pop(pos)
                        pos = word.index(y)
                        sign *= (-1) ** pos
                        word.pop(pos)
                    det = (-1) ** (
                        d * k
                        + k * (k - 1) // 2
                        + sum(y - i for i, y in enumerate(selected))
                    )
                    verify("Berezin", sign == det * sgn(assignment))
                    verify(
                        "remaining", word == [x for x in range(n) if x not in selected]
                    )


def mul(u, v):
    a, b, c, d = u
    e, f, g, h = v
    return (
        a * e - b * f - c * g - d * h,
        a * f + b * e + c * h - d * g,
        a * g - b * h + c * e + d * f,
        a * h + b * g - c * f + d * e,
    )


def conj(x):
    return (x[0], -x[1], -x[2], -x[3])


def add(x, y):
    return tuple(i + j for i, j in zip(x, y, strict=True))


def scale(c, x):
    return tuple(c * j for j in x)


def adj(u, x):
    return mul(mul(u, x), conj(u))


def derivative(u, w, x):
    return add(mul(mul(w, x), conj(u)), mul(mul(u, x), conj(w)))


def frame_checks():
    # Unit quaternions, including noncommuting halves and their inverses.
    units = {
        tuple(F(j, 2) for j in x)
        for x in product((-2, -1, 0, 1, 2), repeat=4)
        if sum(j * j for j in x) == 4
    }
    vec = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]
    zero = (0, 0, 0, 0)
    for u, x in product(sorted(units), vec):
        gen = scale(F(1, 2), x)
        w = mul(gen, u)
        verify("inverse", add(mul(w, conj(u)), mul(u, conj(w))) == zero)
        for y in vec:
            right = mul(u, y)
            verify("right-generator", right == mul(adj(u, y), u))
            for z in vec:
                verify(
                    "right-action",
                    derivative(u, right, z)
                    == adj(u, add(mul(y, z), scale(-1, mul(z, y)))),
                )
                a, b = adj(u, y), adj(u, z)
                da, db = derivative(u, w, y), derivative(u, w, z)
                verify("inactive-pair", add(mul(da, conj(b)), mul(a, conj(db)))[0] == 0)
        for v in sorted(units):
            # q0(V U^{-1}) differentiated on either side with matched frame.
            dv = mul(gen, v)
            rel = mul(v, conj(u))
            verify("temporal-sign", 2 * mul(v, conj(w))[0] == rel[1 + vec.index(x)])
            verify("skew", mul(v, conj(w))[0] + mul(dv, conj(u))[0] == 0)
    for s in range(1, 35):
        for j in range(35):
            verify(
                "fusion",
                sum(i + 1 for i in range(abs(j - s), j + s + 1, 2))
                == (s + 1) * (j + 1),
            )
    for beta in range(4, 500):
        r = isqrt(beta - 1) + 1
        verify("scale", 2 * r * r >= beta + r)
        for s in range(1, 35):
            # log(1+x)>=x/(1+x), applied to d(sr).
            verify("multiples", 2 * (s * r) ** 2 >= s * (beta + s * r))


def angular_rows():
    # On separate bonds the angular generators commute. A common tensor
    # factor for two centers uses commuting left and right generators.
    for width in range(2, 7):
        for _ in range(8):
            coeff = [random.randint(-5, 5) for _ in range(width)]

            def row(j, creation):
                for x, c in enumerate(coeff):
                    if bool(j & (1 << x)) != creation:
                        yield j ^ (1 << x), c * (-1) ** ((j % (1 << x)).bit_count())

            for j in range(1 << width):
                total = Counter()
                for create in (False, True):
                    for k, w in row(j, create):
                        for i, v in row(k, not create):
                            total[i] += v * w
                verify("CAR", all(v == 0 for i, v in total.items() if i != j))
                verify("CAR-square", total[j] == sum(c * c for c in coeff))
    # Noncommuting angular actions within each endpoint, commuting
    # left/right actions on a common quaternionic link. Compare the
    # anticommutator on the whole link-Fock basis with its onsite sum.
    generators = ((0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    basis = ((1, 0, 0, 0),) + generators
    zero = (0, 0, 0, 0)

    def action(ket, creation, sites):
        result = {}
        for occupation, link in ket.items():
            for x in sites:
                for k, axis in enumerate(generators):
                    index = 3 * x + k
                    bit = 1 << index
                    if bool(occupation & bit) == creation:
                        continue
                    w = (-1) ** (occupation % bit).bit_count()
                    if creation:
                        w = -w
                    v = mul(axis, link) if x == 0 else mul(link, axis)
                    i = occupation ^ bit
                    result[i] = add(result.get(i, zero), scale(w, v))
        return result

    def square(ket, sites):
        result = {}
        for c in (True, False):
            for i, v in action(action(ket, c, sites), not c, sites).items():
                result[i] = add(result.get(i, zero), v)
        return {i: v for i, v in result.items() if v != zero}

    for u, v, x in product(generators, generators, basis):
        verify("left-right", mul(u, mul(x, v)) == mul(mul(u, x), v))
        if u != v:
            verify("same-end", mul(u, mul(v, x)) != mul(v, mul(u, x)))
    for n, x in product(range(64), basis):
        ket = {n: x}
        combined = square(ket, (0, 1))
        first, second = square(ket, (0,)), square(ket, (1,))
        expected = {
            i: add(first.get(i, zero), second.get(i, zero))
            for i in first.keys() | second.keys()
        }
        verify(
            "angular-CAR", combined == {i: v for i, v in expected.items() if v != zero}
        )
        verify("diagonal", combined[n] == scale(6, x))


if __name__ == "__main__":
    tree_checks()
    components()
    contacts()
    frame_checks()
    angular_rows()
    print(dict(checks))
    print("PASS", sum(checks.values()))
