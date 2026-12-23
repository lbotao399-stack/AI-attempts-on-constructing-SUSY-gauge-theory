"""Exact controls for the positive overlap exponent, edge moments and defect.

Only the indicated finite identities are tested. The probability and
uniformity statements require the separate analytic arguments.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
from random import Random
from runpy import run_path

counts = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1


def two_background():
    # Reuse the exterior multiplication routine, not its Wilson signs or law.
    work = Path(__file__).resolve().parents[1] / "november_majorana_transfer_20261201"
    inputs = run_path(str(work / "check_wilson_force_dec23.py"))
    integral = inputs["square_exp_integral"]
    mm, tr, add = (inputs[s] for s in ("mm", "transpose", "add"))
    rng = Random(305231226)

    def mat(n, m):
        return [[rng.randrange(-3, 4) for _ in range(m)] for _ in range(n)]

    def skew(n):
        a = mat(n, n)
        return add(a, tr(a), -1)

    def scale(t, a):
        return [[t * x for x in row] for row in a]

    # C = -spinJ chir. The signs of its two successive blocks differ.
    c = [[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
    ci = scale(-1, c)
    ident = mm(ci, c)
    check("donor charge", ident == [[int(i == j) for j in range(4)] for i in range(4)])
    for trial in range(36):
        n = 4
        a = skew(n)
        if trial % 4 == 0:
            a = [
                [x if i < 2 and j < 2 else 0 for j, x in enumerate(row)]
                for i, row in enumerate(a)
            ]
        d, dd = mm(ci, a), mm(ci, skew(n))
        f, df, g, dg = [mat(3, n) for _ in range(4)]
        n_sources = len(f) + len(g)
        for t in (-2, -1, 0, 1, 2):
            delta = scale(t, dd)
            dp, fp, gp = add(d, delta), add(f, scale(t, df)), add(g, scale(t, dg))

            def pair(k):
                return mm(mm(mm(fp, k), ci), tr(fp))

            shared = [(0, 0, a, Q(1, 2)), (n + len(f), 0, gp, 1)]
            left = shared + [(n, 0, mm(fp, dp), 1), (n, n, pair(dp), Q(-1, 2))]
            right = shared + [
                (n, 0, mm(fp, delta), 1),
                (n, n, pair(delta), Q(1, 2)),
                (n, n + len(f), mm(mm(fp, ci), tr(gp)), 1),
            ]
            lhs, rhs = (integral(n, n_sources, p) for p in (left, right))
            for mask, (x, y) in enumerate(zip(lhs, rhs, strict=True)):
                check("positive two-background coefficient", x == y)
                if t == 0 and (mask % 8).bit_count() > (mask >> 3).bit_count():
                    check("no free equation surplus", x == 0)
            if trial % 4 == 0:
                check("zero-vacuum fixture", lhs[0] == 0)
            if t == 0:
                cross = mm(mm(f, ci), tr(g))
                for i, j in product(range(3), repeat=2):
                    # Two odd left sources acquire minus in field order.
                    check(
                        "negative field contact",
                        -lhs[(1 << i) | (1 << (3 + j))] == -cross[i][j] * lhs[0],
                    )

    # Replay the common SU(2) group calculations, independent of a measure.
    for name in ("quaternions", "rotations", "geometry"):
        inputs[name]()
    for label in (
        "plaquette scalar Hessian",
        "transported prefix derivative",
        "inverse prefix derivative",
        "relative prefix direction",
        "proper rotations",
        "one adjoint",
        "two adjoints",
        "fresh stretches",
        "ordered metric cancellation",
        "no two collinear bonds",
        "six incident plaquettes",
    ):
        checked = inputs["checks"][label]
        if checked <= 0:
            raise AssertionError(label)
        counts[label] += checked


def moments():
    # Constant Laurent coefficients for one axis, no quadrature.
    def avg_d_power(n):
        return sum(
            (-1) ** j * comb(n, j) * Q(comb(j, j // 2), 2**j)
            for j in range(0, n + 1, 2)
        )

    def filtered(n):
        return avg_d_power(n) - avg_d_power(n + 1) / 2

    check(
        "one-axis filter",
        [filtered(i) for i in range(3)] == [Q(1, 2), Q(1, 4), Q(1, 4)],
    )
    for p in combinations(range(4), 2):

        def avg(axes):
            return prod(
                (filtered if i in p else avg_d_power)(axes.count(i)) for i in range(4)
            )

        mass = sum(avg([i]) for i in p)
        first = sum(avg([i, j]) for i in p for j in range(4))
        check("pole weight", mass == Q(1, 4) and first == Q(7, 8))
        check("massless bound", (32 * mass - 4 * first) / 81 == Q(1, 18))
        check("heavy bound", mass**2 / first == Q(1, 14))
    for d in product([Q(i, 4) for i in range(9)], repeat=4):
        t = sum(d)
        square = 1 + 2 * sum(x * y for x, y in combinations(d, 2))
        check(
            "half-overlap circle", square - (t - 1) ** 2 == sum(x * (2 - x) for x in d)
        )
        check("denominator bounds", 1 <= square <= (1 + t) ** 2)
        check("affine support", (1 + t) * (32 - 4 * t) + (2 * t - 7) ** 2 == 81)
        if t <= 1:
            check("small-momentum branch", Q(32 - 4 * t, 81) < Q(1, 2))

    # The four clover leaves have centers at the four half-offsets.
    def unit(i, sign=1):
        return tuple(sign * int(i == j) for j in range(4))

    def step(x, y):
        return tuple(a + b for a, b in zip(x, y, strict=True))

    def sub(x, y):
        return step(x, tuple(-a for a in y))

    zero = (0,) * 4
    symbols = {}
    for i, j in combinations(range(4), 2):
        walk = [(i, 1), (j, 1), (i, -1), (j, -1)]
        curl = Counter()
        expected = Counter()
        for leaf in range(4):
            x = zero
            for axis, sign in walk[leaf:] + walk[:leaf]:
                mid = step(x, unit(axis, sign))
                curl[axis, mid] += Q(sign, 4)
                x = step(mid, unit(axis, sign))
            check("four closed leaves", x == zero)
        for first, second, orientation in ((i, j, 1), (j, i, -1)):
            for s, t, v in product((-1, 1), repeat=3):
                key = step(step(unit(i, s), unit(j, t)), unit(first, v))
                expected[second, key] += Q(orientation * v, 4)
        check("ordered clover incidence", curl == expected)
        symbols[i, j] = curl
    for p, q in product(symbols, repeat=2):
        out = Counter()
        for (i, x), a in symbols[p].items():
            for (j, y), b in symbols[q].items():
                if i == j:
                    out[sub(y, x)] += a * b
        for z, c in out.items():
            check("integral frequency", all(v % 2 == 0 for v in z))
            check("even plane product", out[sub(zero, z)] == c)
            for i in range(4):
                reflection = z[:i] + (-z[i],) + z[i + 1 :]
                check(
                    "individual reflection",
                    out[reflection] == (-1) ** ((i in p) + (i in q)) * c,
                )


def powers():
    for r in range(16):
        for t in range(r + 1):
            for q in range(t, 2 * t + 1):
                for p in range(q % 2, 10, 2):
                    twice = 2 * (r - t) - 2 * ((r - t) // 2) + 3 * q + p
                    check("force power", twice >= 2 * ((r + 1) // 2))
                    if r % 2 == 0:
                        check("even equality", (twice == r) == (p == q == 0))
                    if r == 1 and (p or q):
                        check("single derivative power", twice >= 4)
    for k, ordinary, n, q in product(range(9), range(9), range(10), range(4)):
        p = ordinary - k + q
        if q > k or p < 0 or (p + q) % 2 == 0:
            continue
        if q <= 1:
            s = p + n + q
            for v in range(s + 1):
                for c in range(v // 2 + 1):
                    if (c == 0) != (v == 0):
                        continue
                    loss = (s - v) + 2 * (v - 2 * c)
                    # Twice the gain in inverse powers of b, using original rows.
                    gain = 5 * p + 4 * n + 3 * q - 1 - 2 * (4 * c + s - v)
                    check("first defect power", gain == p - 1 - q + 2 * loss)
                    if gain < 2:
                        check(
                            "dangerous patterns",
                            (q, p, loss)
                            in ((0, 1, 0), (1, 2, 0), (1, 0, 0), (1, 0, 1)),
                        )
                        if loss == 0:
                            check("isolated mixed pair", n % 2 == 1 and gain + 4 >= 2)
                        else:
                            check("noncycle", s - v == 1 and v == 2 * c)
                    if q == 1 and p == 0:
                        check("two-power prescription", gain + 4 >= 2)
                    check("current power", gain + 2 >= 0)
        elif q == 2:
            check("two hits leave partner", p >= 1 and 6 - 1 + 5 - 8 + (p - 1) >= 2)
        else:
            check(
                "three hits",
                3 * q - 1 - 8 + p == p and ((p == 0) == (k == ordinary + 3)),
            )


def paths():
    # Exact six-run permutations. Vary the two last-run cutoffs around
    # the transitions x=P, t=P and t=2P. Test a scaled small example.
    def path(x, t, P):
        out = []
        y = (0, 0)
        for axis, length in [
            (0, max(x - P, 0)),
            (1, max(t - P, 0)),
            (0, min(x, P)),
            (1, min(t, P)),
        ]:
            for _ in range(length):
                out.append((y, axis))
                y = (y[0] + (axis == 0), y[1] + (axis == 1))
        check("final runs", y == (x, t))
        return out

    for P in (2, 4, 7):
        paths = {(x, t): path(x, t, P) for x, t in product(range(4 * P + 1), repeat=2)}
        for (x, t), a in paths.items():
            for dx, dt in product(range(-1, 2), repeat=2):
                if (x + dx, t + dt) not in paths:
                    continue
                b = paths[x + dx, t + dt]
                if a == b:
                    check("coincident path", dx == dt == 0)
                    continue
                common = next(
                    (i for i, (v, w) in enumerate(zip(a, b)) if v != w),
                    min(len(a), len(b)),
                )
                tails = len(a) + len(b) - 2 * common
                if min(t, t + dt) <= 2 * P or (dx == 0 and x < P):
                    check("short tails", tails <= 10 * P)
                else:
                    if dx:
                        last = (a if dx < 0 else b)[-P:]
                        other = b if dx < 0 else a
                    else:
                        last = a[-2 * P : -P]
                        other = b
                    check(
                        "exclusive run",
                        len(last) == P and not set(last).intersection(other),
                    )
    # Central difference by parts, with a seam in BOTH spinors.
    for n in (2, 4, 6, 8, 10):

        def diff(f, i):
            return sum(
                sign * (-1) ** (((i + sign) // n) % 2) * f[(i + sign) % n]
                for sign in (1, -1)
            )

        for i, j in product(range(n), repeat=2):
            a = [int(k == i) for k in range(n)]
            b = [int(k == j) for k in range(n)]
            check("antiperiodic summation by parts", diff(a, j) == -diff(b, i))


if __name__ == "__main__":
    for fn in (two_background, moments, powers, paths):
        fn()
    for name, number in sorted(counts.items()):
        print(name, number)
    print("PASS", sum(counts.values()))
