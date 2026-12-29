"""Check the complete equation square and both endpoint hits in a finite exterior algebra."""
from fractions import Fraction as Q
from itertools import product


def check(cond, *diagnostic):
    if not cond:
        raise ValueError(diagnostic)


def add(*args):
    out = {}
    for a in args:
        for i, c in a.items():
            out[i] = out.get(i, 0) + c
    return {i: c for i, c in out.items() if c}


def scale(c, x):
    return {i: c*d for i, d in x.items() if c*d}


def mul2(a, b):
    out = {}
    for i, c in a.items():
        for j, d in b.items():
            if i & j:
                continue
            parity = sum((j & (k-1)).bit_count() for k in LETTERS if i & k)
            out[i | j] = out.get(i | j, 0) + (-1)**parity*c*d
    return {i: c for i, c in out.items() if c}


def mul(x, *args):
    for a in args:
        x = mul2(x, a)
    return x


def exp(x):
    u = t = {0: Q(1)}
    for i in range(1, len(LETTERS)+2):
        t = scale(Q(1, i), mul(t, x))
        if not t:
            return u
        u = add(u, t)
    raise ValueError("exponential failed to terminate")


def mv(m, v):
    return [add(*(scale(a, b) for a, b in zip(row, v, strict=True))) for row in m]


def integral(x):
    return {i >> 4: c for i, c in x.items() if i & 15 == 15}


LETTERS = tuple(1 << i for i in range(7))
L = [{i: Q(1)} for i in LETTERS[:4]]
X, H, Z = ({i: Q(1)} for i in LETTERS[4:])
C = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
CI = [[-x for x in row] for row in C]


def trial(t, root, r, equation, mix):
    # Half-overlap two-line form with c² = 1/(1+t²), cs = t/(1+t²).
    # The special input None tests a fully singular block before division.
    p = Q(1, 1+t*t) if t is not None else 0
    q = t*p if t is not None else 0
    D = [[p, 0, q, 0], [0, p, 0, q], [-q, 0, p, 0], [0, -q, 0, p]]
    vel = Q(1, 2*root)

    def action(f):
        return scale(Q(1, 2), add(*(mul(a, b) for a, b in
                                    zip(f, mv(C, mv(D, f)), strict=True))))

    def sum_rows(a, b, m=1):
        return [add(x, scale(m, y)) for x, y in zip(a, b, strict=True)]

    # spin row on coordinate 2 at the child, 3 at the parent,
    # optional shifted direction to test off-diagonal equation squares.
    tags = [{}, scale(1/root, Z) if equation else {}, scale(r/root, X), scale(mix/root, X)]
    s = [scale(-1, v) for v in mv(CI, tags)]
    shifted = sum_rows(L, s, -1)
    S = action(L)
    single = add(*(mul(x, y) for x, y in zip(tags, mv(D, L), strict=True)))
    square = scale(Q(-1, 2), add(*(mul(x, y) for x, y in
                                  zip(tags, mv(D, mv(CI, tags)), strict=True))))
    check(add(S, single, square) == action(sum_rows(L, s)), t, root, tags)

    def ordinary(f):
        Y = mul(H, scale(root, f[3]))
        P = {} if equation else mul(Z, scale(root, f[1]))
        return exp(add(Y, P))

    raw = integral(mul(exp(add(S, single, square)), scale(vel, L[0]), ordinary(L)))
    moved = mul(exp(S), ordinary(shifted))
    keep = integral(mul(scale(vel, L[0]), moved))
    hit = integral(mul(scale(-vel, s[0]), moved))
    check(raw == add(keep, hit), t, root, r, equation, raw, keep, hit)
    # Three left source tags and an odd velocity first. The two minus signs cancel.
    vac = integral(exp(S)).get(0, 0)
    target = vac * (-r) * Q(1, 2)
    if equation:
        target /= root**2
    check(raw.get(7, 0) == target, t, root, r, equation, raw, target)
    check((keep if equation else hit).get(7, 0) == 0, keep, hit)
    if square and vac:
        wrong = integral(mul(exp(add(S, single)), scale(vel, L[0]), ordinary(L)))
        return wrong != raw
    return False


def main():
    total = corrections = 0
    for t, root, r, e, mix in product(
            (None, 0, Q(4, 3), Q(-12, 5)), (Q(1), Q(1, 3), Q(1, 9)),
            (1, -1, Q(1, 9)), (False, True), (0, 1, -1)):
        corrections += trial(t, root, r, e, mix)
        total += 1
    check(corrections > 0, corrections)
    print("PASS", total, "translated coefficients,", corrections, "changed by dropping the square")


if __name__ == "__main__":
    main()
