"""The first correction to the operator product (descent.md, section 4), exact rational arithmetic for SU(2).

    python3 -I -B check_product.py
"""
import random
import sys
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "overlap_bf_quadratic_jets_20261229"))
from fans import fan  # noqa: E402
from pure_bf import B, C, COLORS, E1, E2, Jet, Z, accumulate, combine, f, times, tree  # noqa: E402

rng = random.Random(4)


def beta(a, b):
    """Integral of s^a (1-s)^b."""
    return Q(factorial(a)*factorial(b), factorial(a+b+1))


def joined(m, n, chart):
    """d_z^m d_w^n of (1/zeta_e) int d_o b(w+s zeta) ds at w = 0, on the line where only zeta_e is not zero.

    e = chart, o the other coordinate.  Returns {(power of zeta_e, derivative of b): coefficient}.
    """
    out = {}
    e = chart
    o = 1-e
    # 1/(zeta_e + u_e - v_e) contributes u_e^i v_e^j with coefficient (-1)^i (i+j)!/(i! j!) zeta_e^(-1-i-j)
    for i, j in product(range(m[e]+1), range(n[e]+1)):
        pole = (-1)**i*comb(i+j, i)
        a, b = m[e]-i, n[e]-j                 # powers of u_e and v_e left for the line integral
        front = Q(factorial(m[e])*factorial(n[e]), factorial(a)*factorial(b))*pole
        for t in range(i+j+2):                # t powers of zeta_e from b(v + s(zeta+u-v)); only power <= 0 matters
            power = t-1-i-j
            value = front*beta(m[o]+a+t, n[o]+b)/factorial(t)
            index = [0, 0]
            index[e] = a+b+t
            index[o] = m[o]+n[o]+1
            out[power, tuple(index)] = out.get((power, tuple(index)), 0) + value
    return out


def shifted(word, k, e):
    """Coefficient of zeta_e^k in the word translated by zeta_e."""
    if not word:
        return {(): Q(1)} if k == 0 else {}
    out = {}
    x = word[0]
    for i in range(k+1):
        index = (x.index[0]+(i if e == 0 else 0), x.index[1]+(i if e == 1 else 0))
        for rest, c in shifted(word[1:], k-i, e).items():
            out[(Jet(x.parity, x.color, index),)+rest] = c/factorial(i)
    return out


def y_constant_term(p, q, chart):
    """Constant term in zeta of Y_chart(A(zeta) B(0)), with sign -1 for chart 0 as in (2)."""
    out = {}
    sign = -1 if chart == 0 else 1            # chart 1 is zeta_2 != 0
    for (wa, ca), (wb, cb) in product(p.items(), q.items()):
        for i, x in enumerate(wa):
            for j, y in enumerate(wb):
                if x.parity and y.parity:
                    continue
                for d in COLORS:
                    s = f(x.color, y.color, d)
                    if not s:
                        continue
                    for (power, index), v in joined(x.index, y.index, chart).items():
                        # spectators of A supply zeta^(-power); the new letter sits where the ghost (if any) was
                        for u, w in shifted(wa[:i]+wa[i+1:], -power, chart).items():
                            new = Jet(x.parity or y.parity, d, index)
                            if y.parity:
                                letters = u+wb[:j]+(new,)+wb[j+1:]
                            else:
                                letters = u[:i]+(new,)+u[i:]+wb[:j]+wb[j+1:]
                            accumulate(out, letters, ca*cb*s*sign*v*w)
    return out


def bilinear(p, q, mix):
    """P_1 at alpha = 1; mix = weights of the two charts."""
    return combine(*((-w, y_constant_term(p, q, k)) for k, w in enumerate(mix) if w))


def parity(p):
    return sum(x.parity for x in next(iter(p))) % 2


def defect(a, b, mix):
    """d_0 P_1(A,B) + d_1(AB) - P_1(d_0 A,B) - (-1)^A P_1(A,d_0 B) - d_1(A) B - (-1)^A A d_1(B)."""
    s = (-1)**parity(a)
    return combine((1, tree(bilinear(a, b, mix), False)), (1, fan(1, times(a, b), False)),
                   (-1, bilinear(tree(a, False), b, mix)), (-s, bilinear(a, tree(b, False), mix)),
                   (-1, times(fan(1, a, False), b)), (-s, times(a, fan(1, b, False))))


def word(evens, odds):
    while True:
        out = {}
        accumulate(out, tuple(Jet(B, rng.randrange(3), (rng.randrange(2), rng.randrange(2))) for _ in range(evens))
                   + tuple(Jet(C, rng.randrange(3), (rng.randrange(2), rng.randrange(2))) for _ in range(odds)), Q(1))
        if out:
            return out


def cubic():
    """V = f_{abc} b^a D^1(b^b, b^c)."""
    out = {}
    for a, b, c in product(COLORS, repeat=3):
        for i, j, e in ((E1, E2, 1), (E2, E1, -1)):
            accumulate(out, (Jet(B, a, Z), Jet(B, b, i), Jet(B, c, j)), Q(e*f(a, b, c)))
    return out


half = (Q(1, 2), Q(1, 2))
pair = {}
for a in COLORS:
    accumulate(pair, (Jet(B, a, Z), Jet(B, a, Z)), Q(1))
V = cubic()
for mix in ((1, 0), (0, 1), half):
    assert not combine((1, bilinear(pair, pair, mix)), (2, V)), "P_1(O,O) = -2 V"
cross = combine((1, fan(1, times(pair, pair))), (-2, times(pair, fan(1, pair))))
assert cross and not combine((1, cross), (-2, tree(V))), "Q_1(O^2) - 2 O Q_1(O) = 2 d_0 V"

checked = nonzero = control = 0
shapes = [((1, 0), (1, 0)), ((2, 0), (1, 0)), ((1, 0), (2, 0)), ((2, 0), (2, 0)), ((1, 1), (1, 0)), ((1, 0), (1, 1)),
          ((0, 1), (1, 0)), ((0, 1), (2, 0)), ((1, 1), (1, 1)), ((2, 1), (1, 0)), ((0, 1), (0, 1)), ((1, 1), (2, 0))]
for left, right in shapes:
    for _ in range(4):
        a, b = word(*left), word(*right)
        control += bool(defect(a, b, (0, 0)))
        for mix in ((1, 0), (0, 1), half):
            bad = defect(a, b, mix)
            assert not bad, (a, b, mix, bad)
            checked += 1
            nonzero += bool(bilinear(a, b, mix))
assert nonzero > 30 and control > 10
print("PASS", checked, "Leibniz identities,", nonzero, "with P_1 not zero;", control, "of", checked//3, "pairs fail without P_1")
