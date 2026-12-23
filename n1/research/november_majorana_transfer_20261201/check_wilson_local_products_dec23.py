"""Finite exact controls for the multi-slot prescription and graded shift.

No assertion here establishes a signed integral estimate or continuum limit.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, permutations, product

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros

counts = Counter()


def check(name, condition):
    if not condition:
        raise AssertionError(name)
    counts[name] += 1


def powers():
    # Degree counts include a breaking with a residual internal contraction.
    for t in range(2, 10):
        for breaking in (False, True):
            for z in range(t + 1 - int(breaking)):
                for w in range(z + 1):
                    for edges in range(t - 1, 3 * t + 1):
                        j = 3 * edges + 2 * z + 3 * int(breaking) - 4 * (t - 1)
                        before = 4 * (t - 1) - 3 * edges - 2 * w - 3 * int(breaking)
                        check("component", before == -j + 2 * (z - w))
                        check("two powers", before + max(0, j + 2) >= 2)
                        if not breaking:
                            check("one power", before + max(0, j + 1) >= 1)
    for legs in (1, 3):
        for loops in range(legs // 2 + 1):
            for q in range(legs - 2 * loops + 1):
                r = legs - 2 * loops - q
                weight = F(-1 + 3 * q, 2)
                check("breaking loss", 4 - F(3 * r, 2) - weight in (0, 3))
                if r == 0:
                    check("isolated breaking", (q, weight) in ((1, 1), (3, 4)))
    for q in range(1, 13):
        check("shift dimension", 4 - F(3 * q, 2) - F(1, 2) == 4 - F(3 * (q - 1), 2) - 2)
    check("Wilson crossing bound", F(12, 2 * 8**2) == F(3, 32))


def subsets(mask):
    s = mask
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & mask


def overlap_of_jets():
    # Two slots per position, with three disjoint slot edges 01,12,02.
    # They share position variables. Compute exact operators on all
    # homogeneous polynomials of degree six in those three variables.
    degree = 6
    basis = [
        (i, j, degree - i - j) for i in range(degree + 1) for j in range(degree - i + 1)
    ]
    where = {p: k for k, p in enumerate(basis)}
    unit = eye(len(basis))
    zero = zeros(len(basis))
    edges = [(0, 1), (1, 2), (0, 2)]

    @cache
    def remainder(vertices, order):
        if order < 0:
            return unit
        if order >= degree:
            return zero
        # Substitute (sum X + u*(t X_i - sum X))/t at every moving
        # position, collecting the powers of u, without differentiation.
        result = zeros(len(basis))
        t = len(vertices)
        for col, exp in enumerate(basis):
            state = {(0, (0, 0, 0)): 1}
            denom = 1
            for i, n in enumerate(exp):
                if i in vertices:
                    linear = [(0, v, 1) for v in vertices] + [
                        (1, v, t * int(v == i) - 1) for v in vertices
                    ]
                    denom *= t**n
                else:
                    linear = [(0, i, 1)]
                for _ in range(n):
                    nxt = defaultdict(int)
                    for (k, p), value in state.items():
                        for u, v, coef in linear:
                            m = list(p)
                            m[v] += 1
                            nxt[k + u, tuple(m)] += value * coef
                    state = nxt
            for (k, p), value in state.items():
                if k > order:
                    result[where[p], col] += Rational(value, denom)
        return result

    for extra in (0, 1):
        R = {0: unit}
        for mask in range(1, 8):
            vertices = tuple(
                sorted({v for k, e in enumerate(edges) if (mask >> k) & 1 for v in e})
            )
            j = 3 * mask.bit_count() + 2 * len(vertices) - 4 * (len(vertices) - 1)
            R[mask] = remainder(vertices, j + extra)
            check("idempotent", R[mask] ** 2 == R[mask])
        check("noncommuting jets", R[1] * R[2] != R[2] * R[1])
        C = {
            s: sum(
                ((-1) ** (s.bit_count() - f.bit_count()) * R[f] for f in subsets(s)),
                zero,
            )
            for s in range(8)
        }
        for s in range(8):
            check("subset inversion", sum((C[h] for h in subsets(s)), zero) == R[s])
        check("naive order fails", C[1] * C[2] != C[3])

        # Disjoint edge-mask convolution retains matrix order. The signed
        # exterior factor of each final matching is common to all its subsets.
        def compose(a, b):
            out = {}
            for m, x in a.items():
                for n, y in b.items():
                    if not m & n:
                        out[m | n] = out.get(m | n, zero) + x * y
            return {i: r for i, r in out.items() if r != zero}

        @cache
        def ops(mask):
            return {i: C[i] for i in subsets(mask) if C[i] != zero}

        @cache
        def inverse(mask):
            op = ops(mask)
            minus = {i: -x for i, x in op.items() if i}
            inv = part = {0: unit}
            for _ in range(mask.bit_count()):
                part = compose(minus, part)
                inv = {
                    i: inv.get(i, zero) + part.get(i, zero)
                    for i in set(inv) | set(part)
                }
            check("right inverse", compose(op, inv) == {0: unit})
            check("left inverse", compose(inv, op) == {0: unit})
            return inv

        for order in permutations((1, 2, 4)):
            mask = 0
            partial = ops(0)
            for add in order:
                correction = compose(ops(mask | add), inverse(mask))
                check("new edge", all(i == 0 or i & add for i in correction))
                partial = compose(correction, partial)
                mask |= add
                check("nested order", partial == ops(mask))
            check("all orders", partial == ops(7))


def marked_slots():
    # Each chosen edge has a separate even weight. For each exterior order
    # test the sign for varying one unremoved gluino slot at its actual place.
    for n in range(1, 10):
        slots = tuple(range(n))

        def match(word):
            if not word:
                yield ()
                return
            x, *rest = word
            yield from match(rest)
            for i, y in enumerate(rest):
                for tail in match(rest[:i] + rest[i + 1 :]):
                    yield ((x, y),) + tail

        def remove(pairs, word):
            order = list(word)
            sign = 1
            for x, y in pairs:
                sign *= (-1) ** order.index(x)
                order.remove(x)
                sign *= (-1) ** order.index(y)
                order.remove(y)
            return sign, order

        for pairs in match(slots):
            sign, rem = remove(pairs, slots)
            for j, v in enumerate(rem):
                second, after = remove(pairs, slots[:v] + slots[v + 1 :])
                check(
                    "marked sign",
                    sign * (-1) ** j == (-1) ** v * second
                    and after == rem[:j] + rem[j + 1 :],
                )


def spin_and_ward(mixed, shift):
    # mixed is the field/equation covariance sign. shift is the signed
    # coefficient of gamma(F) xi. No bare coupling enters these fixtures.
    e = Matrix([[0, 1], [-1, 0]])
    x, z = Matrix([[0, 1], [1, 0]]), diag(1, -1)
    gamma = [
        kronecker_product(x, eye(2)),
        *(kronecker_product(I * e, p) for p in (x, -I * e, z)),
    ]
    chir = kronecker_product(z, eye(2))
    c = kronecker_product(-z, e)
    j = c * chir
    check("charge skew", c.T == -c and j.T == -j)
    for g in gamma:
        check("charge transpose", g.T * c == -c * g)
        check("grading", chir * g == -g * chir)
    for i, k in combinations(range(4), 2):
        p = gamma[i] * gamma[k]
        check("bilinear shift", shift * p.T * j == -shift * c * p * chir)
        check(
            "ordered contact",
            -c * (mixed * c.inv()) * (shift * p.T * j).T
            == mixed * shift * (c * p * chir).T,
        )
        check("invertible witness", (c * p * chir).det() != 0)
    # Two-site cross-pair contractions. Independently use the two ordered
    # Wick signs for the bilinears rather than the trace expression.
    for block in (eye(4), gamma[0] + 2 * gamma[1], gamma[1] * gamma[2] + eye(4)):
        G = mixed * block * c.inv()
        other = chir * block.H * chir
        check("skew off diagonal", mixed * other * c.inv() == -G.T)
        cross = (
            sum(
                j[i, k] * j[u, v] * (-G[i, u] * G[k, v] + G[i, v] * G[k, u])
                for i, k, u, v in product(range(4), repeat=4)
            )
            / 4
        )
        check("HS cross", (cross + (other.H * other).trace() / 2).expand() == 0)
    # Berezin Ward shift on arbitrary odd words including repeated indices.
    # A = signed action matrix. Ordered field covariance is A^{-1}.
    A = mixed * c
    G = A.inv()
    delta = Matrix([1, -2, 3, 5]) * shift
    front = delta.T * A

    @cache
    def wick(word):
        if not word:
            return 1
        i, *rem = word
        return sum(
            (-1) ** r * G[i, k] * wick(tuple(rem[:r] + rem[r + 1 :]))
            for r, k in enumerate(rem)
        )

    for n in (1, 3, 5):
        for word in product(range(4), repeat=n):
            variation = sum(
                (-1) ** r * delta[i] * wick(word[:r] + word[r + 1 :])
                for r, i in enumerate(word)
            )
            action = sum(front[i] * wick((i,) + word) for i in range(4))
            check("graded shift", variation == action)
    # The covector acts on the left. Verify both corrections in the Ward
    # reading, for all spectator parities and independent test coefficients.
    for n in range(8):
        for b, s, db, ds in product((-3, 2, 5), repeat=4):
            raw = (-1) ** n * (b - s)
            check(
                "full Ward correction", (-1) ** n * raw - db + ds == (b - db) - (s - ds)
            )


def run(mixed, shift):
    powers()
    overlap_of_jets()
    marked_slots()
    spin_and_ward(mixed, shift)
    print(dict(counts))
    print("PASS", sum(counts.values()))


if __name__ == "__main__":
    run(1, -1)
