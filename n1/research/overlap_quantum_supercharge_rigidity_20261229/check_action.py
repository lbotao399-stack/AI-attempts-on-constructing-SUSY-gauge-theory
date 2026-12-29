"""Exact checks of action.md, of the family d(alpha h) + beta X' and of the Cartan argument in Theorem 2.

    python3 -I -B check_action.py
"""
import random
import sys
from fractions import Fraction as Q
from itertools import permutations, product
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan, fan_moment, fan_word  # noqa: E402
from pure_bf import (B, C, COLORS, E1, E2, Jet, Z, accumulate, add, axis, combine, f, loop, moment,  # noqa: E402
                     quadratic_tower, split, sub, times, tree)

rng = random.Random(20261229)
count = 0


def ok(value, what):
    global count
    if not value:
        raise SystemExit("FAIL " + what)
    count += 1


def ad_product(colours):
    m = {(d, d): 1 for d in COLORS}
    for a in colours:
        new = {}
        for (d, r), c in m.items():
            for e in COLORS:
                v = f(a, e, r)
                if v:
                    new[d, e] = new.get((d, e), 0) + c*v
        m = {k: v for k, v in new.items() if v}
    return m


def wedge(out, n, scale, first, second, rest=()):
    """scale * D^n(first, second) times the untouched letters."""
    for k in range(n+1):
        accumulate(out, (Jet(first.parity, first.color, add(first.index, (n-k, k))),
                         Jet(second.parity, second.color, add(second.index, (k, n-k)))) + rest,
                   scale*comb(n, k)*(-1)**k)


def formula(word):
    """Equation (1) with all n+1 letters active, a ghost written first."""
    n = len(word)-1
    ghosts = sum(x.parity for x in word)
    out = {}
    if ghosts > 1:
        return out
    for order in permutations(word):
        chain = ad_product([x.color for x in order])
        for choice in product(*(tuple(split(x.index)) for x in order)):
            weight, left, right = Q(1), Z, Z
            for (i, c), x in zip(choice, order):
                weight *= c
                left, right = add(left, i), add(right, sub(x.index, i))
            weight *= fan_moment(tuple(sum(i) for i, _ in choice),
                                 tuple(sum(x.index)-sum(i) for (i, _), x in zip(choice, order)))
            for (d, e), v in chain.items():
                wedge(out, n, -v*weight*(Q(1, 2) if ghosts else 1), Jet(C, d, left), Jet(C if ghosts else B, e, right))
    return out


def random_word(evens, odds, size=2):
    letters = [Jet(C, rng.randrange(3), (rng.randrange(size), rng.randrange(size))) for _ in range(odds)]
    letters += sorted(Jet(B, rng.randrange(3), (rng.randrange(size), rng.randrange(size))) for _ in range(evens))
    return tuple(letters)


def check_formula():
    seen = 0
    for n in range(5):
        ok(fan_moment((0,)*(n+1), (0,)*(n+1)) == Q(1, factorial(n)**3*(n+1)), "zero displacement")
        for _ in range(25):
            a, b = (tuple(rng.randrange(3) for _ in range(n+1)) for _ in range(2))
            ok(fan_moment(a, b) == fan_moment(b[::-1], a[::-1]), "reflection of F_n")
        for _ in range(16 if n < 4 else 6):
            ghost = rng.randrange(2)
            w = random_word(n+1-ghost, ghost)
            mine = formula(w)
            ok(mine == fan_word(n, w, False), "uniform formula")
            seen += bool(mine)
    ok(seen >= 40, "enough nonzero cases")


def check_divided_difference():
    """Order by order, (2) reads sum of moments = complete homogeneous polynomial / (k+2)!."""
    for k in range(9):
        for _ in range(4):
            zp, wp, zq, wq = (rng.randrange(-9, 10) for _ in range(4))
            left = sum(moment(a, b, c, k-a-b-c)*Q(zp**a*wp**b*zq**c*wq**(k-a-b-c),
                                                 factorial(a)*factorial(b)*factorial(c)*factorial(k-a-b-c))
                       for a in range(k+1) for b in range(k-a+1) for c in range(k-a-b+1))
            x, y, z = zp+wq, zp+zq, wp+wq
            right = sum(x**i*y**j*z**(k-i-j) for i in range(k+1) for j in range(k-i+1))
            ok(left == Q(right, factorial(k+2)), "divided difference")


def d(p, a):
    """Derivative of a polynomial in b^1, b^2, b^3, stored as exponents."""
    return {tuple(e-(i == a) for i, e in enumerate(m)): c*m[a] for m, c in p.items() if m[a]}


def plus(*ps):
    out = {}
    for s, p in ps:
        for m, c in p.items():
            out[m] = out.get(m, 0) + s*c
    return {m: c for m, c in out.items() if c}


def laplace(p):
    return plus(*((1, d(d(p, a), a)) for a in COLORS))


def letters(p):
    out = {}
    for m, c in p.items():
        accumulate(out, tuple(Jet(B, a, Z) for a in COLORS for _ in range(m[a])), c)
    return out


def check_closed_form():
    for _ in range(12):
        p = {}
        for _ in range(4):
            m = tuple(rng.randrange(3) for _ in range(3))
            p[m] = p.get(m, 0) + rng.randrange(-5, 6)
        p = {m: c for m, c in p.items() if c}
        lap = laplace(p)
        want = {1: {}, 2: {}, 3: {}}
        for a, b in product(COLORS, repeat=2):
            hess = plus((-1, d(d(p, a), b)), *([(1, lap)] if a == b else []))
            hess2 = plus((-1, d(d(lap, a), b)), *([(1, laplace(lap))] if a == b else []))
            curl = plus(*((f(k, a, b), d(lap, k)) for k in COLORS if f(k, a, b)))
            for n, q, s in ((1, hess, Q(1, 2)), (2, curl, Q(-1, 24)), (3, hess2, Q(-1, 864))):
                for w, c in letters(q).items():
                    wedge(want[n], n, s*c, Jet(C, a, Z), Jet(B, b, Z), w)
        for n in want:
            ok(want[n] == fan(n, letters(p), False), f"closed form of Q_{n}")


def contracted(n):
    out = {}
    for a in COLORS:
        wedge(out, n, 1, Jet(C, a, Z), Jet(B, a, Z))
    return out


def check_examples():
    o = quadratic_tower()[0]
    square = times(o, o)
    ok(fan(1, o) == combine((2, contracted(1))), "Q_1 O")
    other, cross = {}, {}
    for a, b in product(COLORS, repeat=2):
        wedge(other, 1, 1, Jet(C, a, Z), Jet(B, b, Z), (Jet(B, a, Z), Jet(B, b, Z)))
        for k in COLORS:
            if f(k, a, b):
                wedge(cross, 2, f(k, a, b), Jet(C, a, Z), Jet(B, b, Z), (Jet(B, k, Z),))
    ok(fan(1, square) == combine((8, times(o, contracted(1))), (-4, other)), "Q_1 O^2")
    ok(fan(2, square) == combine((Q(-5, 3), cross)), "Q_2 O^2")
    ok(fan(3, square) == combine((Q(-5, 54), contracted(3))), "Q_3 O^2")
    ok(loop(loop(square)) == combine((-1, tree(fan(2, square)))) and loop(loop(square)), "Q_1^2 = -Q_0 Q_2 on O^2")


def h(p, e):
    """The odd derivation b -> derivative of c, c -> 0."""
    out = {}
    for w, c in p.items():
        sign = 1
        for j, x in enumerate(w):
            if x.parity == B:
                accumulate(out, w[:j]+(Jet(C, x.color, add(x.index, e)),)+w[j+1:], c*sign)
            else:
                sign = -sign
    return out


def extra(p):
    return combine((1, h(axis(p, E2), E1)), (-1, h(axis(p, E1), E2)))


def cartan(p):
    return {w: c for w, c in p.items() if all(x.color == 0 for x in w)}


def check_extra():
    seen = 0
    for evens, odds in ((2, 0), (2, 1), (3, 0), (3, 1), (1, 2), (4, 0), (4, 1), (3, 2)):
        for _ in range(3):
            p = {}
            accumulate(p, random_word(evens, odds))
            x = extra(p)
            seen += bool(x)
            ok(not extra(x), "X'^2 = 0")
            ok(not combine((1, tree(x, False)), (1, extra(tree(p, False)))), "{d_0, X'} = 0")
            for n in range(1, 4):
                ok(not combine((1, fan(n, x, False)), (1, extra(fan(n, p, False)))), "{d_n, X'} = 0")
    ok(seen >= 15, "enough nonzero cases")
    tower = quadratic_tower()
    for p in tower:
        for i in range(3):
            for j in range(3):
                q = p
                for _ in range(i):
                    q = axis(q, E1)
                for _ in range(j):
                    q = axis(q, E2)
                ok(extra(q) == loop(q), "X' = d_1 on the pair module")
    o = tower[0]
    square = times(o, o)
    one, two = extra(square), loop(square)
    ok(set(one) != set(two) or len({Q(one[w])/two[w] for w in one}) > 1, "X' O^2 and d_1 O^2 are not proportional")
    cross = combine((1, loop(square)), (-2, times(loop(o), o)))
    ok(cross and not cartan(cross), "cross terms of d_1 vanish on the Cartan slice")
    cross = combine((1, extra(square)), (-2, times(extra(o), o)))
    ok(bool(cartan(cross)), "cross terms of X' do not")
    pure = {}
    accumulate(pure, (Jet(B, 1, Z), Jet(B, 1, E1), Jet(B, 2, Z)))
    ok(tree(pure) and not cartan(tree(pure)), "tree images vanish on the Cartan slice")


for part in (check_formula, check_divided_difference, check_closed_form, check_examples, check_extra):
    part()
    print(part.__name__, count, flush=True)
print("PASS", count)
