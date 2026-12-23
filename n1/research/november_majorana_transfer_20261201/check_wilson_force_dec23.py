"""Exact finite checks for the signed Wilson gauge-equation contacts.

Exercises finite Gaussian, group, geometry and differential identities.
No cutoff-uniform bound follows from the finite examples.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from random import Random

checks = Counter()
rng = Random(270231226)


def require(key, condition):
    if not condition:
        raise AssertionError(key)
    checks[key] += 1


def transpose(a):
    return list(map(list, zip(*a, strict=True)))


def mm(a, b):
    cols = transpose(b)
    return [
        [sum(x * y for x, y in zip(row, col, strict=True)) for col in cols] for row in a
    ]


def add(a, b, sign=1):
    return [
        [x + sign * y for x, y in zip(row, col, strict=True)]
        for row, col in zip(a, b, strict=True)
    ]


def minus(a):
    return [[-x for x in row] for row in a]


def random_matrix(n, m):
    return [[rng.randrange(-2, 3) for _ in range(m)] for _ in range(n)]


def square_exp_integral(n, source_count, terms):
    """Extract lambda_1 ... lambda_n of the full ordered exterior exponential.

    Each term contributes sum matrix[i,j] theta[offset1+i] theta[offset2+j].
    Independent bilinears commute and square to zero, so multiply (1+term).
    """
    pairs = Counter()
    for i0, j0, matrix, weight in terms:
        for i, row in enumerate(matrix, i0):
            for j, entry in enumerate(row, j0):
                if i != j and entry:
                    pairs[min(i, j), max(i, j)] += weight * entry * (1 if i < j else -1)
    poly = {0: 1}
    for (i, j), value in pairs.items():
        if not value:
            continue
        require("integer quadratic coefficient", int(value) == value)
        value = int(value)
        mark = (1 << i) | (1 << j)
        for word, coeff in list(poly.items()):
            if word & mark:
                continue
            sign = (-1) ** (
                (word >> (i + 1)).bit_count() + (word >> (j + 1)).bit_count()
            )
            target = word | mark
            poly[target] = poly.get(target, 0) + sign * value * coeff
    return [
        poly.get((mask << n) | ((1 << n) - 1), 0) for mask in range(1 << source_count)
    ]


def gaussian():
    # C consists of independent alternating two-dimensional blocks.
    # D = -C A makes CD=A with no invertibility requirement on A.
    for n in (2, 4, 6):
        c = [
            [
                int(j == i + 1 and i % 2 == 0) - int(j == i - 1 and i % 2 == 1)
                for j in range(n)
            ]
            for i in range(n)
        ]
        ci = minus(c)
        for rep in range(24):
            nx, ny = 2 + rep % 2, 2 + rep // 2 % 2
            f, g = random_matrix(nx, n), random_matrix(ny, n)
            a = random_matrix(n, n)
            a = add(a, transpose(a), -1)
            if rep % 3 == 0:
                # Force a kernel of dimension at least two.
                a = [
                    [x if max(i, j) < n - 2 else 0 for j, x in enumerate(row)]
                    for i, row in enumerate(a)
                ]
            ap = random_matrix(n, n)
            ap = add(ap, transpose(ap), -1)
            if rep % 5 == 1:
                ap = a
            d, dp = mm(ci, a), mm(ci, ap)
            delta = add(dp, d, -1)
            require("charge transpose", mm(transpose(dp), c) == mm(c, dp))

            def ee(k):
                return mm(mm(mm(f, k), ci), transpose(f))

            shared = [(0, 0, a, Q(-1, 2)), (n + nx, 0, g, 1)]
            left = shared + [(n, 0, mm(f, dp), 1), (n, n, ee(dp), Q(1, 2))]
            right = shared + [
                (n, 0, mm(f, delta), 1),
                (n, n, ee(delta), Q(-1, 2)),
                (n, n + nx, mm(mm(f, ci), transpose(g)), -1),
            ]
            before = square_exp_integral(n, nx + ny, left)
            after = square_exp_integral(n, nx + ny, right)
            for mask, (v, w) in enumerate(zip(before, after, strict=True)):
                require("two-background coefficient", v == w)
                if rep % 3 == 0:
                    require("singular two-background coefficient", v == w)
                if (
                    ap == a
                    and (mask % (1 << nx)).bit_count() > (mask >> nx).bit_count()
                ):
                    require("equation surplus", v == 0)
            if rep % 3 == 0 and n == 2:
                require("zero vacuum", before[0] == 0 and after[0] == 0)
    # A particular full-rank external pair on a matrix with zero vacuum.
    require(
        "nonzero saturation at singular D",
        square_exp_integral(2, 2, [(2, 0, [[1, 0], [0, 1]], 1)]) == [0, 0, 0, -1],
    )


def quaternion(a, b):
    w, x, y, z = a
    s, t, u, v = b
    return (
        w * s - x * t - y * u - z * v,
        w * t + x * s + y * v - z * u,
        w * u - x * v + y * s + z * t,
        w * v + x * u - y * t + z * s,
    )


def conjugate(q):
    return (q[0], -q[1], -q[2], -q[3])


def scale(t, q):
    return tuple(t * x for x in q)


def adjoint(q, x):
    return quaternion(quaternion(q, x), conjugate(q))


def total(words):
    return tuple(map(sum, zip(*words, strict=True)))


def multiply(words):
    out = (1, 0, 0, 0)
    for q in words:
        out = quaternion(out, q)
    return out


def quaternions():
    # In q0 I - i q.sigma the generators are imaginary units / 2.
    basis = [tuple(Q(int(i == j), 2) for i in range(4)) for j in (1, 2, 3)]
    link_candidates = [
        tuple(Q(x, 2) for x in row) for row in product((-1, 1), repeat=4)
    ]
    link_candidates += [
        tuple(Q(x, 5) for x in row) for row in permutations((3, 4, 0, 0))
    ]
    for b in (2, 3, 4, 7, 9, 13):
        links = [rng.choice(link_candidates) for _ in range(b)]
        prefixes = [multiply(links[:j]) for j in range(b + 1)]
        for x in basis:
            axes = [adjoint(conjugate(q), x) for q in prefixes[:-1]]
            for j in range(1, b + 1):
                ds = [multiply([*links[:k], axes[k], *links[k:j]]) for k in range(j)]
                require(
                    "transported prefix derivative",
                    scale(Q(1, b), total(ds))
                    == scale(Q(j, b), quaternion(x, prefixes[j])),
                )
                require(
                    "inverse prefix derivative",
                    scale(Q(1, b), conjugate(total(ds)))
                    == scale(Q(-j, b), quaternion(conjugate(prefixes[j]), x)),
                )
        for j, k in product(range(b), repeat=2):
            if j <= k:
                for x in basis:
                    require(
                        "relative prefix direction",
                        adjoint(
                            conjugate(multiply(links[j:k])),
                            adjoint(conjugate(prefixes[j]), x),
                        )
                        == adjoint(conjugate(prefixes[k]), x),
                    )
    for u in link_candidates:
        for v in basis:
            require("fundamental square", quaternion(v, v) == (Q(-1, 4), 0, 0, 0))
            for right in (False, True):
                second = multiply([u, v, v]) if right else multiply([v, v, u])
                require("plaquette scalar Hessian", -4 * second[0] == u[0])
            # Derive the adjoint Casimir by differentiating U X U^-1.
            z = adjoint(u, v)
            second = total(
                total(
                    (
                        multiply([w, w, z]),
                        scale(-2, multiply([w, z, w])),
                        multiply([z, w, w]),
                    )
                )
                for w in basis
            )
            require("hopping Hessian", second == scale(-2, z))


def rotations():
    # The proper signed permutations have the required first two adjoint moments.
    group = []
    for p in permutations(range(3)):
        parity = (-1) ** sum(p[i] > p[j] for i, j in combinations(range(3), 2))
        for signs in product((-1, 1), repeat=3):
            if parity * prod(signs) == 1:
                group.append(
                    [[signs[i] * int(p[i] == j) for j in range(3)] for i in range(3)]
                )
    require("proper rotations", len(group) == 24)
    for i, j in product(range(3), repeat=2):
        require("one adjoint", sum(u[i][j] for u in group) == 0)
    for i, j, k, col in product(range(3), repeat=4):
        require(
            "two adjoints",
            3 * sum(u[i][j] * u[k][col] for u in group)
            == len(group) * (i == k) * (j == col),
        )
    for g in group:
        products = [(a, mm(mm(a, g), b)) for a, b in product(group, repeat=2)]
        require(
            "fresh stretches", len({(str(u), str(v)) for u, v in products}) == 24**2
        )
    # Noncommuting ordered derivatives on the two open slots of the metric.
    generators = [
        [[0, 0, 0], [0, 0, -1], [0, 1, 0]],
        [[0, 0, 1], [0, 0, 0], [-1, 0, 0]],
        [[0, -1, 0], [1, 0, 0], [0, 0, 0]],
    ]
    identity = [[int(i == j) for i in range(3)] for j in range(3)]
    for order in range(1, 5):
        for word in product(generators, repeat=order):
            terms = [[0] * 3 for _ in range(3)]
            for choices in product((0, 1), repeat=order):
                factors = [identity, identity]
                for key, gen in zip(choices, word, strict=True):
                    factors[key] = mm(gen, factors[key])
                terms = add(terms, mm(factors[0], transpose(factors[1])))
            require("ordered metric cancellation", terms == [[0] * 3 for _ in range(3)])


def geometry():
    for depth in range(1, 6):
        b = 3**depth
        for mu in range(4):
            for endpoint in range(b + 1):
                x = [0] * 4
                x[mu] = endpoint % b
                sequence = []
                for p in reversed(range(depth)):
                    for axis in range(4):
                        sequence.extend([axis] * (x[axis] // (3**p) % 3 * 3**p))
                require("ternary edge and seam", sequence == [mu] * (endpoint % b))
    n = 6

    def shift(x, axis):
        return tuple((t + (i == axis)) % n for i, t in enumerate(x))

    incident = Counter()
    for x in product(range(n), repeat=4):
        for mu, nu in combinations(range(4), 2):
            edges = ((x, mu), (shift(x, mu), nu), (shift(x, nu), mu), (x, nu))
            incident.update(edges)
            lines = [(i, site[:i] + site[i + 1 :]) for site, i in edges]
            require("no two collinear bonds", len(set(lines)) == 4)
    require("every oriented bond", len(incident) == 4 * n**4)
    for count in incident.values():
        require("six incident plaquettes", count == 6)


def counts():
    for r in range(16):
        for t in range(r + 1):
            for q in range(t, 2 * t + 1):
                gain = 2 * ((r - t + 1) // 2) + 3 * q - 2 * ((r + 1) // 2)
                require("force-position gain", gain >= 0)
                if r % 2 == 0:
                    require("even power gain", gain >= 2 * q)
                if q:
                    require("ordered row hit", gain + (q % 2) >= 2)
                if r == 1 and q:
                    require("single force contact", gain + (q % 2) >= 2)
    for r in range(15):
        for p in range(r + 1):
            for v in range(r + 1):
                for c in range(v // 2 + 1):
                    power = 4 * c + r - v - 2 * r - Q(p, 2)
                    require(
                        "cycle power", power == -Q(p, 2) - (r - v) - 2 * (v - 2 * c)
                    )
                    require(
                        "two-cycle equality",
                        (power == 0) == (p == 0 and v == r and v == 2 * c),
                    )
    for b in range(1, 20):
        for left, right in product(range(4), repeat=2):
            profile = (
                sum(
                    Q(i, b) ** left * Q(j, b) ** right * (6 if i == j else 0)
                    for i, j in product(range(b), repeat=2)
                )
                / b**2
            )
            require(
                "profile diagonal",
                profile
                == Q(6, b) * sum(Q(i, b) ** (left + right) for i in range(b)) / b,
            )


def ordered():
    # Test reversal in the Haar transpose with skew matrices on the test space.
    # The differentiated scalar K is a free noncommutative word in the labels.
    for m in range(1, 9):
        labels = tuple(range(m))
        direct = Counter()
        for selected in product((False, True), repeat=m):
            on_k = tuple(i for i in reversed(labels) if selected[i])
            on_test = tuple(i for i in reversed(labels) if not selected[i])
            direct[on_k, on_test[::-1]] += (-1) ** (m + len(on_test))
        closed = Counter()
        for k in range(m + 1):
            for group in combinations(labels, k):
                closed[group[::-1], tuple(i for i in labels if i not in group)] += (
                    -1
                ) ** k
        require("reversed product rule", direct == closed)
        for slots in range(1, 5):
            assignments = Counter()
            for owners in product(range(slots), repeat=m):
                words = tuple(
                    tuple(i for i in labels if owners[i] == j) for j in range(slots)
                )
                assignments[words] += 1
            require(
                "each ordered subword once",
                len(assignments) == slots**m and max(assignments.values()) == 1,
            )


def main():
    gaussian()
    quaternions()
    rotations()
    geometry()
    counts()
    ordered()
    for key in sorted(checks):
        print(f"{key}: {checks[key]}")
    print(f"PASS {sum(checks.values())} in {len(checks)} groups")


if __name__ == "__main__":
    main()
