"""Exact tests of sharp and buffered lifts on singular, uncut observers."""
from collections import Counter
from fractions import Fraction as Q
from random import Random


COUNTS = Counter()
SEED = 202612292154
RNG = Random(SEED)


def check(kind, claim):
    if not claim:
        raise ArithmeticError(kind)
    COUNTS[kind] += 1


def vecadd(u, v):
    return tuple(x + y for x, y in zip(u, v, strict=True))


def times(a, x):
    return tuple(a * t for t in x)


def diff(v, w):
    return vecadd(v, times(-1, w))


def dot(u, v):
    return sum((x * y for x, y in zip(u, v, strict=True) if x and y), Q(0))


def sq(v):
    return dot(v, v)


def basis(n, i):
    return tuple(Q(j == i) for j in range(n))


def trans(a):
    return tuple(zip(*a, strict=True))


def mv(a, v):
    return tuple(dot(row, v) for row in a)


def mm(a, b, *rest):
    c = trans(b)
    result = tuple(mv(c, row) for row in a)
    return mm(result, *rest) if rest else result


def diag(d):
    return tuple(times(c, basis(len(d), i)) for i, c in enumerate(d))


def eye(n):
    return diag([Q(1)] * n)


def scale(c, a):
    return tuple(times(c, row) for row in a)


def sub(a, b):
    return tuple(diff(x, y) for x, y in zip(a, b, strict=True))


def inv(a):
    n = len(a)
    t = [u + v for u, v in zip(a, eye(n), strict=True)]
    for j in range(n):
        p = next(i for i in range(j, n) if t[i][j])
        t[j], t[p] = t[p], t[j]
        t[j] = times(1 / t[j][j], t[j])
        for i in range(n):
            if i != j:
                t[i] = diff(t[i], times(t[i][j], t[j]))
    check("invertible solve", tuple(row[:n] for row in t) == eye(n))
    return tuple(row[n:] for row in t)


def gram(a):
    return mm(trans(a), a)


def psd(a):
    # An exact pivot test includes the zero-pivot, nonzero-row obstruction.
    if trans(a) != a:
        return False
    while a:
        t = a[0][0]
        if t < 0 or (not t and any(a[0])):
            return False
        a = tuple((diff(u, times(u[0] / t, a[0])) if t else u)[1:] for u in a[1:])
    return True


def rotation(n):
    rows = list(eye(n))
    for _ in range(n + 2):
        i, j = RNG.sample(range(n), 2)
        a, b = RNG.choice(((Q(3, 5), Q(4, 5)), (Q(12, 13), Q(-5, 13)), (Q(0), Q(1))))
        r, s = rows[i], rows[j]
        rows[i] = vecadd(times(a, r), times(b, s))
        rows[j] = diff(times(a, s), times(b, r))
    check("orthogonal frame", gram(rows) == eye(n))
    return tuple(rows)


def proj(u, d):
    return mm(u, diag(d), trans(u))


def sample(n):
    return tuple(Q(RNG.randint(-4, 5), RNG.randint(1, 3)) for _ in range(n))


def ramp(q, t):
    return max(0, min(1, (4 * q - 4 * t) / (3 * q)))


def solve(p, e, k, c, delta):
    a = sub(eye(len(p)), p)
    w = mm(a, e)
    w0 = scale(c / max(delta, c), w)
    t = mm(inv(sub(eye(len(p)), w0)), p)
    h = sub(eye(len(p)), e)
    r = sub(eye(len(p)), t)
    check("defining equation", sub(t, mm(w0, t)) == p)
    check("idempotent", mm(t, t) == t)
    check("retained part", mm(p, t) == p)
    check("initial space", mm(t, p) == t)
    check("norm from retained", psd(sub(p, scale(1 - c*c, gram(t)))))
    check("residual norm", psd(sub(eye(len(p)), scale(1 - c*c, gram(r)))))
    check("correction price", psd(sub(scale(c*c, p), scale(1 - c*c, gram(sub(t, p))))))
    if k:
        check("sharp visibility", psd(sub(scale(c*c, eye(len(p))), gram(w))) == (delta <= c))
        check("sharp endpoint", (mm(t, e) == e) == (delta <= c))
        if delta <= c:
            check("open complement only", psd(sub(h, scale(1 - c*c, gram(r)))))
            check("normal equation", mm(a, h, t) == scale(0, p))
    return t


def test_frame(sines, singular, cap):
    k, m = len(sines), len(singular)
    n = 2*k + 2
    u, v = rotation(n), rotation(m)
    raw, normalized = [], []
    for j in range(m):
        if j < k:
            x, y = sines[j]
            check("rational angle", x*x + y*y == 1)
            r = vecadd(times(x, basis(n, j)), times(y, basis(n, k+j)))
        else:
            r = basis(n, 2*k + (j-k))
        raw.append(times(singular[j], r))
        normalized.append(r if singular[j] else times(0, r))
    b = mm(v, raw, trans(u))
    q = mm(v, normalized, trans(u))
    p = gram(q)
    root = proj(v, [1 / t if t else Q(0) for t in singular])
    check("uncut Gram", mm(root, b) == q)
    check("partial isometry", mm(q, p) == q)
    check("input projector", mm(p, p) == p)
    check("original kernel", mm(b, p) == b)
    check("zero convention", mm(root, b, trans(b), root) == mm(q, trans(q)))
    d = Q(1, 4)
    heights = ([Q(0), Q(1, 16)] + [d] * (k-2) + [Q(4, 5)] * (n-k-1) + [Q(1)])
    e = proj(u, [int(x <= d) for x in heights])
    f = proj(u, [ramp(d, x) for x in heights])
    kinetic = proj(u, heights)
    delta = max(abs(y) if singular[j] else Q(1) for j, (_, y) in enumerate(sines))
    deltab = max((abs(y) if singular[j] else Q(1))*ramp(d, heights[j])
                 for j, (_, y) in enumerate(sines))
    t = solve(p, e, True, cap, delta)
    tb = solve(p, f, False, cap, deltab)
    h = sub(eye(n), e)
    z = sub(eye(n), p)
    r = sub(eye(n), t)
    lift = mm(t, trans(q))
    check("all earlier rows", mm(b, t) == b)
    check("output recovery", mm(lift, q) == t)
    check("lift price", psd(sub(eye(m), scale(1 - cap*cap, gram(lift)))))
    check("sharp dual", psd(sub(scale(cap*cap, eye(n)), gram(mm(e, z)))) == (delta <= cap))
    # A nonzero invisible input saturates the minimax lower bound.
    i = max(range(k), key=lambda j: abs(sines[j][1]) if singular[j] else 1)
    if singular[i]:
        left, right = sines[i]
        w = mv(u, diff(times(right, basis(n, i)), times(left, basis(n, k+i))))
    else:
        w = mv(u, basis(n, i))
    check("indistinguishable", not any(mv(b, w)) and not any(mv(q, w)))
    check("minimax witness", sq(mv(h, w)) == 1 - delta**2 and sq(w) == 1)
    if delta <= cap:
        check("kinetic estimate", psd(sub(kinetic, scale((1-cap**2)*d, gram(r)))))
        check("global hidden floor", psd(sub(mm(z, kinetic, z), scale((1-cap**2)*d, z))))
        check("exact optimum", psd(sub(h, scale(1-delta**2, gram(r)))))
        check("strictly smaller price fails", not psd(sub(h, scale(1-delta**2+Q(1, 10**9), gram(r)))))
    if deltab <= cap:
        low = proj(u, [int(x <= d/4) for x in heights])
        check("buffer exact", mm(tb, low) == low)
    # Non-commuting and repeated levels, using the entire eigenspace.
    for level in set(heights):
        atom = proj(u, [int(x == level) for x in heights])
        check("full level", mm(kinetic, atom) == scale(level, atom))
        if level <= d and delta <= cap:
            check("critical atom fixed", mm(t, atom) == atom)
            check("through the output", mm(lift, q, atom) == atom)
    for _ in range(12):
        x, r0, a = sample(n), sample(m), sample(n)
        y = vecadd(x, mv(z, a))
        tx = mv(t, x)
        check("compatible", mv(b, y) == mv(b, tx) == mv(b, x))
        check("identical output", mv(t, y) == tx)
        check("no range loss", mv(lift, mv(q, x)) == tx)
        row = sample(n)
        check("row pairing", dot(row, tx) == dot(mv(trans(lift), row), mv(q, x)))
        if delta <= cap:
            check("best identity", sq(mv(h, y)) == sq(mv(h, tx)) + sq(mv(h, diff(y, tx))))
            # Compare against the sum of the norms by squaring only when positive.
            noisy = diff(x, mv(lift, vecadd(mv(q, x), r0)))
            left = (1-cap**2)*sq(noisy) - sq(mv(h, x)) - sq(r0)
            check("noisy read", left <= 0 or left**2 <= 4 * sq(mv(h, x)) * sq(r0))
    # Orthogonal changes, including realifications of conjugations.
    s = rotation(n)
    tp = solve(mm(s, p, trans(s)), mm(s, e, trans(s)), True, cap, delta)
    check("symmetry", mm(tp, s) == mm(s, t))
    if 0 < delta <= cap:
        check("noncommuting restriction", mm(e, p) != mm(p, e))
        check("not ordinary projection", mm(p, e) != e)
        check("nonorthogonal lift", mm(e, t) != e and trans(t) != t)
    if 0 < delta < 1:
        # Recomputing normalization after the low cut erases the true loss.
        check("false restricted Gram", mm(e, p, e) != e)


def frames():
    angles = [(Q(1), Q(0)), (Q(12, 13), Q(5, 13)), (Q(4, 5), Q(3, 5)),
              (Q(3, 5), Q(4, 5)), (Q(0), Q(1))]
    for indices, live, caps in [
        ((0, 0, 0, 0), (1, 1, 1, 1, 0, 0), (Q(1, 7),)),
        ((1, 2, 1, 1), (1, 1, 1, 1, 0, 1), (Q(3, 5), Q(1, 2), Q(4, 5))),
        ((0, 1, 3, 2), (1, 1, 1, 1, 1, 0), (Q(3, 5), Q(4, 5))),
        ((1, 2, 4, 1), (1, 1, 1, 1, 0, 0), (Q(3, 5),)),
        ((2, 0, 1, 3), (0, 1, 1, 1, 1, 0), (Q(4, 5),)),
        ((0, 0, 0, 0), (0, 0, 0, 0, 0, 0), (Q(1, 3),)),
        ((1, 2, 0, 1), (1, 1, 1, 1, 1, 1), (Q(3, 5),)),
    ]:
        singular = [a*t for a, t in zip(live, (Q(1, 2**37), Q(1), Q(1), Q(3, 5), Q(2**9), Q(2)), strict=True)]
        for cap in caps:
            test_frame([angles[i] for i in indices], singular, cap)


if __name__ == "__main__":
    frames()
    print("PASS", sum(COUNTS.values()), "exact checks in", len(COUNTS), "groups, seed", SEED)
