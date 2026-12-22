"""Exact finite tests for the interval argument, Issue 305, Li Botao and OpenAI Codex GPT-6."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product

from sympy import I, Rational as R, diag, eye, zeros

hits = Counter()


def check(label, condition):
    if not condition:
        raise AssertionError(label)
    hits[label] += 1


def clean(matrix):
    return matrix.applyfunc(lambda z: z.expand().cancel())


def equal(label, left, right):
    check(label, clean(left - right).is_zero_matrix)


def rotation(t):
    return eye(2) * (1 - t**2) / (1 + t**2) + eye(2).elementary_row_op(
        "n<->m", row1=0, row2=1
    ) * diag(2 * t, -2 * t) / (1 + t**2)


def sign_block(r, orientation):
    # Two real row entries whose squared length is the sine.
    p = 2 * r * r
    return orientation * (1 - p * p) / (1 + p * p), (
        2 * r / (1 + p * p),
        2 * r * p / (1 + p * p),
    )


def data(rows):
    k = zeros(len(rows))
    t = zeros(len(rows), 2 * len(rows))
    for i, (r, orientation) in enumerate(rows):
        k[i, i], (t[i, 2 * i], t[i, 2 * i + 1]) = sign_block(r, orientation)
    f = t * t.T
    equal("double sign squared", k * k + f * f, eye(k.rows))
    equal("commuting blocks", k * f, f * k)
    return k, t


def join_trial(j):
    # Two pieces, each with an outer and inner end. Rotate inside the joined block.
    outer = eye(8).extract([0, 1, 6, 7], range(8))
    inner = eye(8).extract([2, 3, 4, 5], range(8))
    gamma = diag(*([eye(2)[::-1, :]] * 2))
    k, t = data([(R(1, 2), 1), (R(1, 2), -1), (R(1, 3), 1), (R(2, 3), -1)])
    joined_k, joined_t = data(
        [(R(1, 2), 1), (R(1, 2**j), 1), (R(1, 4), -1), (R(2, 3), -1)]
    )
    u = diag(1, rotation(R(j, j + 1)), 1)
    joined_k, joined_t = u * joined_k * u.T, u * joined_t
    a, b = k + I * t * t.T, joined_k + I * joined_t * joined_t.T
    equal("two circles", a.H * a + b.H * b, 2 * eye(4))
    check("noncommuting sign and chirality", gamma * b != b * gamma)
    # Right inverse on the site space; only the two interior sites change.
    inv = t.T * (t * t.T).inv()
    ell = inner * inv * (b - a) * inv.T * inner.T
    equal("interior compression", a + t * inner.T * ell * inner * t.T, b)
    rows = []
    for m in (R(0), R(1, 128), R(1, 2)):
        h = (1 + m) * gamma + (1 - m) * a
        y = (1 + m) * gamma + (1 - m) * b
        w = clean((1 - m) * t.T * h.inv() * t)
        wc = inner * w * inner.T
        g = eye(4) + ell * wc
        equal("contractive response identity", w - w.H, -2 * I * w.H * w)
        equal(
            "inverse identity",
            g.inv(),
            eye(4) - (1 - m) * ell * inner * t.T * y.inv() * t * inner.T,
        )
        check("determinant", (g.det() * h.det() - y.det()).expand().cancel() == 0)
        actual = (1 - m) * outer * joined_t.T * y.inv() * joined_t * outer.T
        update = outer * w * inner.T * g.inv() * ell * inner * w * outer.T
        equal("outer response", actual, outer * w * outer.T - update)
        wrong = outer * w * inner.T * ell * g.inv() * inner * w * outer.T
        check("reversed order fails", not clean(wrong - update).is_zero_matrix)
        rows.append((m, h, y, w, g))
    for (m, h, y, w, g), (v, hv, yv, wv, gv) in zip(rows, rows[1:]):
        change = (1 - m) * t.T * h.inv() * (hv - h) * hv.inv() * t + (
            v - m
        ) * t.T * hv.inv() * t
        equal("mass change in order", w - wv, change)
        ratio = gv.det() / g.det()
        check(
            "signed increment",
            (ratio - yv.det() * h.det() / (y.det() * hv.det())).expand().cancel() == 0,
        )
        for first, second in ((h, hv), (y, yv)):
            direct = (second.det() / first.det()).expand().cancel()
            check(
                "positive self increments",
                (direct * direct.conjugate()).expand().cancel() >= 1,
            )
        check(
            "strict change at join", (ratio * ratio.conjugate()).expand().cancel() != 1
        )


def lengths():
    for m in range(24, 258):
        lengths = list(range((m + 2) // 3, 2 * m // 3 + 1))
        check("paired lengths", [m - k for k in lengths] == lengths[::-1])
        for d in range(1, min(len(lengths) // 2, lengths[0] // 2)):
            vals = [((i * 173 + 19) % 231) ** 2 for i in range(m + 1)]
            lower, upper = lengths[0], lengths[-1]
            drift = sum(vals[k] - vals[k - 2 * d] for k in lengths)
            top = sum(vals[upper + 1 - 2 * d : upper + 1])
            bottom = sum(vals[lower - 2 * d : lower])
            check("telescoping with signs", drift == top - bottom)
            check("discarding only negative end", drift <= top <= 2 * d * max(vals))
            check("valid lower side", lower - 2 * d >= 2)
            check(
                "both starts represented", set(m - k for k in lengths) == set(lengths)
            )


def clipped_lists():
    # Log values in base two. Test signed direction counts even at repeated slots.
    for j in range(1, 22):
        floor, h = 2 * j, 40 * j
        for a, b, c in product(range(8), repeat=3):
            old = [-h - 1] * a + [-h] * b + [-floor] * c + [j] * 2
            new = [-16 * j] * b + [-floor] * a + [-1] * c + [2 * j] * 2
            old_floor = sum(max(x, -floor) for x in old)
            new_floor = sum(max(x, -floor) for x in new)
            q = sum(x < -h for x in old)
            check("strict floor", q == a)
            check("clipped difference", old_floor - sum(old) >= (h - floor) * q)
            check("upper mass loss", new_floor - sum(new) <= 16 * j * b)
            check(
                "increment inequality",
                h * q
                <= 2 * (sum(new) - sum(old) + abs(old_floor - new_floor) + 16 * j * b),
            )


def scales():
    # beta exponent and ell exponent. tau carries ell^(33/4).
    tau = (Q(-3, 8), Q(33, 4))
    d, s, theta = (Q(3, 4), Q(0)), (Q(-3, 2), Q(33)), (Q(-6, 7), Q(6, 7))
    h = tuple(x + y for x, y in zip(tau, d))
    target = tuple(3 * x for x in tau)
    check("amplification exponent", h[0] == Q(3, 8))
    check("strip floor", d[0] - 2 < target[0])
    check("pressure after averaging", tuple(x - y for x, y in zip(s, tau)) == target)
    check("old tail improves", theta[0] - h[0] < target[0] < -1)
    check("increment surplus", theta[0] - d[0] - s[0] == Q(-3, 28))
    check("separate bound insufficient", -h[0] > target[0])
    check("frame cost", -2 - 2 * tau[0] < -1)
    check("weighted symbol", 2 * (6 + 1) == 14)
    check(
        "source improvement", -1 - theta[0] == Q(-1, 7) and 3 - theta[1] - 1 == Q(8, 7)
    )
    check("new moment", 3 * Q(6, 5) / 4 < 1 and 3 * Q(6, 5) / 4 > -theta[0])


def symbol():
    # A pair of gapped, noncommuting finite stencils. Exact rational Fourier
    # modes from the Cayley transform of a positive real matrix.
    for depth in range(1, 7):
        size = depth + 2
        stencil = 3 * eye(size)
        for i in range(size - 1):
            stencil[i, i + 1] = stencil[i + 1, i] = R(1, 2)
        changed = stencil.copy()
        changed[depth, depth] += R(1, 5)
        row = eye(size)[:1, :]
        u = eye(size)
        check("noncommuting stencil", changed * stencil != stencil * changed)
        for t in (R(0), R(1, 3), R(2), R(-2)):
            left = (stencil - I * t * u).inv()
            right = (changed - I * t * u).inv()
            equal(
                "depth compression",
                row * (left - right) * row.T,
                row * left * (changed - stencil) * right * row.T,
            )
            value = (row * (left - right) * row.T)[0, 0].expand()
            check(
                "exponential depth",
                (value * value.conjugate()).expand().cancel()
                <= R(1, 25 * 2 ** (4 * depth)),
            )
        # At each coefficient compare the compressed resolvent difference
        # to the telescope of powers at the same Fourier frequency.
        ra, rb = (stencil + u).inv(), (changed + u).inv()
        a, b = 2 * ra - u, 2 * rb - u
        for frequency in range(1, 10):
            total = zeros(size)
            for j in range(frequency):
                total += a**j * (a - b) * b ** (frequency - 1 - j)
            equal(
                "frequency powers",
                row * (a**frequency - b**frequency) * row.T,
                row * total * row.T,
            )
            equal("frequency insertion", a - b, 2 * ra * (changed - stencil) * rb)


if __name__ == "__main__":
    for j in range(2, 6):
        join_trial(j)
    lengths()
    clipped_lists()
    scales()
    symbol()
    print(dict(hits))
    print("PASS", sum(hits.values()))
