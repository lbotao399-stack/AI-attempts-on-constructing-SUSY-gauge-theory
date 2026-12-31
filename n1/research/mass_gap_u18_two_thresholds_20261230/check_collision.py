"""Exact reflected mass-axial tests on the real spin plane. Python standard library."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import prod

# Components of 1/2 X^T C P_+ X, 1/2 X^T C P_- X, 1/2 X^T C gamma_4 Gamma X.
# Each triple is (coefficient, first spin index, second spin index).
LETTER = {"+": ((-1, 0, 1),), "-": ((1, 2, 3),), "A": ((1, 0, 3), (-1, 1, 2))}
STAR = {"+": "-", "-": "+", "A": "A"}
T, B = Q(1, 4), Q(1, 4)
Z = 6 * (1 / (2 * T)**6 + 1 / ((2 * T)**2 + B**2)**3)


def entry(i, j, t, x):
    """slash(t,x) C^-1 / |(t,x)|^4, with pi^-2 removed."""
    if i // 2 == j // 2:
        return Q(0)
    if i % 2 == j % 2:
        return -x / (t*t + x*x)**2
    return (-1)**(1 + i // 2 + i % 2) * t / (t*t + x*x)**2


def antisym(a, b):
    if a == b:
        return (0, 0, 0)
    return (1, a, b) if a < b else (-1, b, a)


def reduced(terms):
    pairs = {}
    for c, a, b in terms:
        sign, i, j = antisym(a, b)
        pairs[i, j] = pairs.get((i, j), Q(0)) + sign * c
    return tuple((c, i, j) for (i, j), c in sorted(pairs.items()) if c)


def reflect_terms(name):
    # S = C gamma_4 acts on X by (-X_3,X_2,X_1,-X_0). Reverse field order.
    s = (-1, 1, 1, -1)
    return reduced((a*s[i]*s[j], 3-j, 3-i) for a, i, j in LETTER[name])


def fuse(left, right):
    """One short contraction along increasing time. Remove distance^-3."""
    for (c, i, j), (d, k, l) in product(LETTER[left], LETTER[right]):
        for a, b in product(range(2), repeat=2):
            f, g = (i, j), (k, l)
            yield (c*d*(-1)**(1+a+b)*entry(f[a], g[b], Q(-1), Q(0)), f[1-a], g[1-b])


@lru_cache(None)
def pfaffian(legs):
    if not legs:
        return Q(1)
    (t, x, i, p), *rest = legs
    out = Q(0)
    for m, (s, y, j, r) in enumerate(rest):
        if p == r:  # no within-bilinear pairing
            continue
        v = entry(i, j, t-s, x-y)
        if v:
            out += (-1)**m * v * pfaffian(tuple(rest[:m] + rest[m+1:]))
    return out


@lru_cache(None)
def one(row):
    y = Q(0)
    for expansion in product(*(LETTER[name] for _, _, name in row)):
        coeff = prod(a for a, _, _ in expansion)
        legs = tuple((t, x, i, p) for p, ((t, x, _), (_, k, l)) in
                     enumerate(zip(row, expansion)) for i in (k, l))
        y += coeff * pfaffian(legs)
    return y


def wick(row, colors, sign):
    # Every occupied color occurs at least twice. There are three possible
    # unordered partitions into two pairs, each with colors*(colors-1) choices.
    v = colors * one(row)
    if len(row) == 4:
        for j in (1, 2, 3):
            v += colors * (colors-1) * one((row[0], row[j])) * one(row[1:j]+row[j+1:])
    return sign**len(row) * v


def theta(row):
    return tuple((-t, x, STAR[name]) for t, x, name in row[::-1])


def gram(left, right, colors, sign):
    return sum(a*b * wick(theta(u)+v, colors, sign) for a, u in left for b, v in right)


def collision(d, sign):
    # The axial and mass slots both carry d^(3/2). Their product is d^3.
    u = [(d**3 * (-1)**(i+j), ((T, i*B, "+"), (T+d, j*B, "A")))
         for i, j in product(range(2), repeat=2)]
    v = [(-2*sign, ((T, i*B, "+"),)) for i in range(2)]
    uu = gram(u, u, 3, sign)
    vu = gram(v, u, 3, sign)
    vv = gram(v, v, 3, sign)
    assert uu == 3 * gram(u, u, 1, sign) + 6 * (
        sum(a*b * one(theta((row[0],))+(col[0],)) * one(theta((row[1],))+(col[1],))
            for a, row in u for b, col in u))
    assert vu == gram(u, v, 3, sign)
    assert vv == 4*Z and 0 <= vu**2 <= vv*uu
    err = uu - 2*vu + vv
    assert 0 <= err and vv <= 2*err + 2*uu
    assert err < uu + 2*vu + vv  # reversed reference sign would fail
    # Only the pairing between reflected mass slots and reflected axial
    # slots survives in the two-point Wick prediction.
    def norm(name, t):
        w = [((-1)**i, ((t, i*B, name),)) for i in range(2)]
        return gram(w, w, 3, sign)
    predicted = d**6 * norm("+", T) * norm("A", T+d)
    assert 0 <= predicted and vv > 2*err + 2*predicted
    return err/vv, predicted/vv


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the checks execute.")
    for name in LETTER:
        assert reflect_terms(name) == LETTER[STAR[name]]
    assert reduced(fuse("+", "A")) == ((2, 0, 1),)
    assert reduced(fuse("A", "-")) == ((-2, 2, 3),)
    assert Z == Q(72576, 125)
    for t, x in [(Q(1), Q(0)), (Q(-3), Q(2)), (Q(6, 5), Q(-5, 3))]:
        for i, j in product(range(4), repeat=2):
            assert entry(i, j, t, x) == -entry(j, i, -t, -x)
        for name in "+-":
            assert not one(((t, x, name), (0, 0, "A")))
        assert one(((t, x, "+"), (0, 0, "-"))) == 1/(t*t+x*x)**3
        assert one(((t, x, "A"), (0, 0, "A"))) == 2*(t*t-x*x)/(t*t+x*x)**4
    print("PASS  Reflections, short contractions and two-point signs.")
    for n in (4, 6, 8, 10, 12):
        d = Q(1, 2**n)
        err, predicted = collision(d, -1)
        assert (err, predicted) == collision(d, 1)
        assert err <= 100*d**2 and predicted <= 10000*d**6
        print(f"d={str(d):6s}  ||U-V||^2/vv = {float(err):.7g}, Gaussian uu/vv = {float(predicted):.7g}")
    print(f"PASS  Mixed Gram matrices and both conventions. vv = {4*Z}.")
