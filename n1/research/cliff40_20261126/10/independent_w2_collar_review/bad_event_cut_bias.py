"""Exact algebraic stress tests for probability vs signed normalization."""
from fractions import Fraction as Q

p = Q(1, 10_000)
# Three tagged atoms with a positive probability law. Only last atom is bad.
weights = ((1 + p * p) / 2, (1 - 2 * p - p * p) / 2, p)
signs = (1, -1, -1)
bad = (False, False, True)
obs = (1, 0, 0)
slope = (0, 0, 1)
assert sum(weights) == 1 and all(w > 0 for w in weights)


def avg(values, cut=False):
    return sum(w * v for w, v, b in zip(weights, values, bad) if not (cut and b))


d, dg = avg(signs), avg(signs, True)
dp, dgp = avg(slope), avg(slope, True)
n = avg([s * h for s, h in zip(signs, obs)])
assert d == p * p and dg == p + p * p
assert abs(d - dg) == p
assert dp / d - dgp / dg == 1 / p
assert n / d - n / dg == n * p / (d * dg)
assert avg([0, 0, 1]) - avg([0, 0, 1], True) == p

# Surgical zero example: move p²/2 from positive to negative good mass.
q = list(weights)
q[0] -= p * p / 2
q[1] += p * p / 2
assert sum(w * s for w, s in zip(q, signs)) == 0
assert sum(w * s for w, s in zip(q[:2], signs[:2])) == p
# In the nearby nonzero fixture, Z(z)=p²+p*z has a zero at -p although
# the conditional noise ratio R(z)≡1 has perfectly stable denominator.
assert d + dp * (-p) == 0 and dg + dgp * (-p) == dg
print(f'p={p}, positive-law cut error={p}, signed D={d}, cut D_G={dg}')
print(f'signed ratio gap={n / d - n / dg}, log-derivative gap={dp / d - dgp / dg}')
print('bounded signs permit actual D=0; affine D has zero at z=-p, while E(R)=1')
