"""Issue #305. Finite exact checks of the aligned thermal source argument.

Li Botao, human operator. OpenAI Codex GPT-6. The group-law and matrix
fixtures do not test any uniform gauge-event probability.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import factorial, prod

from sympy import (
    Matrix,
    Rational as Q,
    Symbol,
    diff,
    expand,
    eye,
    kronecker_product,
)

hits = Counter()


def verify(name, truth):
    if not truth:
        raise AssertionError(name)
    hits[name] += 1


def subsets(size):
    for count in range(size + 1):
        yield from combinations(range(size), count)


def sparse_means():
    # An exact discrete positive inner product tests the signed reproducer
    # and tensor calculation. Its nodes avoid the evaluation point.
    for order in range(1, 10):
        nodes = [i for i in range(-order - 1, order + 2) if i]
        masses = [Q(1 + abs(i), sum(1 + abs(j) for j in nodes)) for i in nodes]

        def moment(k):
            return sum(p * i**k for p, i in zip(masses, nodes, strict=True))

        gram = Matrix(order + 1, order + 1, lambda i, j: moment(i + j))
        coeffs = gram.inv()[:, 0]
        weights = [
            p * sum(a * i**j for j, a in enumerate(coeffs))
            for p, i in zip(masses, nodes, strict=True)
        ]
        for degree in range(order + 1):
            verify(
                "reproduce",
                sum(w * i**degree for w, i in zip(weights, nodes, strict=True))
                == int(degree == 0),
            )
        if order >= 2:
            verify("signed reproducer", min(weights) < 0 < max(weights))
            # Squared norm of n^{-1/2} sum y_i^2, with and without zero moments.
            for n in (1, 3, 10, 100, 1000):
                second = sum(w * i**2 for w, i in zip(weights, nodes, strict=True))
                centered = moment(4) - 2 * second * moment(2) + second**2
                verify("dimension-free diagonal", centered + n * second**2 == moment(4))
                verify(
                    "ordinary diagonal",
                    (moment(4) + (n - 1) * moment(2) ** 2 > moment(4)) == (n > 1),
                )

    # Check anchoring and cancellation under repeated indices and partial phases.
    n = 6
    terms = list(subsets(n))
    values = [Q(j + 2, j + 3) for j in range(n)]
    for active in [(), (0,), (1, 3)]:
        for positions in combinations_with_replacement(range(n), 3):

            def evaluate(chosen):
                return prod(values[i] if i in chosen else 0 for i in positions) * prod(
                    2 - values[i] if i in chosen else 2 for i in active
                )

            total = 0
            for s in terms:
                v = sum(
                    (-1) ** (len(s) - len(t)) * evaluate(tuple(s[j] for j in t))
                    for t in subsets(len(s))
                )
                total += v
                verify(
                    "anchor support",
                    not v or set(positions) <= set(s) <= set(positions).union(active),
                )
            verify("restore at anchors", total == evaluate(tuple(range(n))))
            verify(
                "unused position", sum((-1) ** len(s) * evaluate(s) for s in terms) == 0
            )


def remainder():
    x, h, y = map(Symbol, "xhy")
    for order in range(1, 7):
        coeff = (1 + 2 * x + x**3) ** 3
        poly = sum(diff(coeff, x, k) * y**k / factorial(k) for k in range(order + 1))
        # The phase is omitted on both sides, since its two derivatives cancel.
        expected = diff(coeff, x, order + 1) * y**order / factorial(order)
        verify(
            "translate derivative",
            expand(diff(poly, x) - diff(poly, y) - expected) == 0,
        )
        shifted = poly.subs(x, x + h) - poly.subs(y, y + h)
        verify("rebase at zero", expand(shifted.subs(h, 0)) == 0)
        verify("rebase derivative", expand(diff(shifted, h).subs(h, 0) - expected) == 0)


def path(site, side):
    # Descend digits as in the actual block isometry.
    now = [0] * 4
    steps = []
    scale = side // 3
    while scale:
        for i in range(4):
            for _ in range(scale * ((site[i] // scale) % 3)):
                steps.append((tuple(now), i))
                now[i] += 1
        scale //= 3
    if tuple(now) != site:
        raise AssertionError("wrong endpoint")
    return steps


def depth_classes():
    for side, length in ((3, 1), (9, 1), (9, 3), (27, 3), (27, 9)):
        count = side // length
        runs = {}
        entering = {}
        for root in product(range(count), repeat=4):
            coarse = path(root, count)
            if not coarse:
                continue
            last, direction = coarse[-1]
            entering[root] = (sum(root), root)
            for j in range(length):
                start = [i * length for i in last]
                start[direction] += j
                key = tuple(start), direction
                verify("disjoint incoming runs", key not in runs)
                runs[key] = (sum(root), root, j)
        # Entire four-dimensional side-nine tree, plus all roots at
        # side 27 with axial, mixed and maximal internal offsets.
        if side <= 9:
            offsets = list(product(range(length), repeat=4))
        else:
            offsets = [(0,) * 4, (length - 1,) * 4, (1, 1, 0, 0)] + [
                tuple((length - 1) * int(k == i) for k in range(4)) for i in range(4)
            ]
        for root in product(range(count), repeat=4):
            for offset in offsets:
                target = tuple(
                    x * length + y for x, y in zip(root, offset, strict=True)
                )
                used = {}
                for link in path(target, side):
                    if link in runs:
                        depth, endpoint, j = runs[link]
                        key, positions = used.setdefault(depth, (endpoint, []))
                        if key != endpoint:
                            raise AssertionError("two different runs at same depth")
                        positions.append(j)
                verify(
                    "prefixes",
                    all(
                        p == list(range(len(p))) and len(p) <= length
                        for _, p in used.values()
                    ),
                )
                verify(
                    "depth range",
                    all(1 <= j <= min(4 * (count - 1), sum(root) + 1) for j in used),
                )
                if any(root):
                    d, end = entering[root]
                    verify("own complete run", used[d] == (end, list(range(length))))
                if sum(root) + 1 in used:
                    verify("side branch partial", len(used[sum(root) + 1][1]) < length)


def rotations():
    # Rational rotation matrices acting on the actual adjoint color space.
    def rotate(k, u):
        i, j = (k + 1) % 3, (k + 2) % 3
        a, b = (1 - u * u) / (1 + u * u), 2 * u / (1 + u * u)
        out = eye(3)
        out[i, i] = out[j, j] = a
        out[j, i], out[i, j] = b, -b
        return out

    for n in (1, 2, 3, 6, 9):
        for axis in range(3):
            p = eye(3)
            original = eye(3)
            twist = rotate(axis, Q(2, 3))
            second = rotate(axis, Q(1, 7))
            for j in range(1, n + 1):
                link = rotate((axis + j) % 3, Q(j, j + 1))
                incoming = original.T * twist * original
                simultaneous = p.T * second * p
                verify(
                    "unchanged generator",
                    simultaneous == original.T * second * original,
                )
                p = p * simultaneous * incoming * link
                original = original * link
                verify("prefix action", p == (second * twist) ** j * original)
        for m in range(1, 4):
            for positions in product(range(2), repeat=2 * m):
                for signs in product((-1, 1), repeat=2 * m):
                    freq = [
                        sum(t for j, t in zip(positions, signs, strict=True) if j == i)
                        for i in range(2)
                    ]
                    if not any(freq):
                        verify(
                            "zero frequencies",
                            all(
                                k >= 2 and k % 2 == 0
                                for k in Counter(positions).values()
                            ),
                        )


def thermal_matrices():
    # A circle block in real paired coordinates, repeated for quaternionic
    # multiplicity. Includes a lifted zero mode and a noncommuting projection.
    for y in (0, Q(1, 999), Q(1, 3), Q(4, 5)):
        for v in (Q(1, 4), Q(2, 3)):
            g = Q(1, 2)

            def pair(q):
                return Matrix([[q * q, q], [-q, q * q]]) / (1 + q * q)

            h = Matrix.diag(pair(y), pair(g))
            d = kronecker_product(h, eye(2))
            verify("circle", d + d.T == 2 * d.T * d and d.T * d == d * d.T)
            a = (1 - v * v) / (1 + v * v)
            b = 2 * v / (1 + v * v)
            q = kronecker_product(Matrix([[a, 0, b, 0], [0, a, 0, b]]), eye(2))
            verify("coisometry", q * q.T == eye(4))
            for width in (3, 9, 27, 81):
                c = Q(width - 1, 2 * width)
                t = 1 / (width * c)
                shifted = d + t * q.T * q
                m = shifted.inv()
                db = (eye(4) - t * q * m * q.T) / c
                verify("vacuum recovery", c**4 * shifted.det() * db.det() == d.det())
                verify("lifted singularity fixture", (db.det() == 0) == (y == 0))
                verify(
                    "shifted real part",
                    m + m.T == 2 * m.T * (d.T * d + t * q.T * q) * m,
                )
                verify("terminal residual", d * m * q.T == c * q.T * db)
                low = Matrix.diag(1, 1, 1, 1, 0, 0, 0, 0)
                hard = d * (eye(8) - low) + low
                verify(
                    "finite-rank ratio",
                    shifted * hard.inv()
                    == eye(8) + (d - eye(8)) * low + t * q.T * q * hard.inv(),
                )
                verify("low zero retained", hard.det() != 0 and shifted.det() != 0)
                for mu in (Q(1, width), Q(1, width**2)):
                    r = (d.T * d + mu**2 * eye(8)).inv()
                    verify(
                        "clipped trace",
                        mu**2 * r.trace() <= 4 + mu**2 * (m.T * m).trace(),
                    )
                    verify(
                        "clipped end",
                        q * m.T * r.inv() * m * q.T
                        == c**2 * db.T * db + mu**2 * q * m.T * m * q.T,
                    )
                    lhs = (t**2 * q * m * q.T * q * m.T * q.T).trace()
                    bound = (
                        t**2 * (q * r * q.T).trace() * (4 + mu**2 * (m.T * m).trace())
                    )
                    verify("HS terminal estimate", lhs <= bound)
    # Verify interlacing and the product loss with exact rectangular counts.
    for n in range(4, 9):
        for first in combinations_with_replacement((0, F(1, 3), F(1, 2), 1), n):
            for r in (1, 2):
                for k in range(n - r):
                    if first.count(0) > k:
                        continue
                    shifted = sorted([F(1, 7)] * r + list(first[r:]))
                    verify(
                        "rank-r slots",
                        all(shifted[j] <= first[j + r] for j in range(n - r)),
                    )
                    verify(
                        "product lower",
                        prod(shifted) >= min(shifted) ** (r + k) * prod(first[k:]),
                    )


def exponents():
    for index, g in product(range(1, 50), range(0, 50)):
        width, excess = F(index, 100), F(g, 100)
        gap = 1 - 2 * excess - 3 * width
        if gap <= 0:
            continue
        eps = gap / 5
        tr = 1 - width + 4 * (width - 1) + eps
        verify("depth and trace", tr == 3 * (width - 1) + eps)
        verify("norm power", -1 + 2 + excess + tr / 2 == -(gap - eps) / 2)
    verify("example", (1 - 2 * F(1, 10) - 3 * F(1, 5)) / 2 == F(1, 10))


if __name__ == "__main__":
    sparse_means()
    remainder()
    depth_classes()
    rotations()
    thermal_matrices()
    exponents()
    for name, count in hits.items():
        print(f"{name} = {count}")
    print("PASS", sum(hits.values()), "checks")
