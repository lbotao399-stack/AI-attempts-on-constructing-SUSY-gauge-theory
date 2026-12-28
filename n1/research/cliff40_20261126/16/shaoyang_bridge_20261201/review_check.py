#!/usr/bin/env python3
"""Independent exact finite review checks; not interacting-model evidence."""
from fractions import Fraction as F
from itertools import product

n = 0
for q, c, h, R in product(
    [F(i, 3) for i in range(-3, 10)],
    [F(i, 4) for i in range(5)],
    [F(i, 5) for i in range(5)],
    [F(i, 6) for i in range(1, 10)],
):
    if c == 0:
        claimed = q > 0 and q * R > h
        maxval = max(-h, q * R - h)
    else:
        x = min(R, max(F(0), q / (2 * c)))
        maxval = q * x - c * x * x - h
        # Square-root-free equivalent of q>0,D>0,R>rminus.
        D = q * q - 4 * c * h
        claimed = q > 0 and D > 0 and (
            2 * c * R >= q or D > (q - 2 * c * R) ** 2
        )
    assert claimed == (maxval > 0), (q, c, h, R)
    n += 1
print('independent rational feasibility grid:', n, 'PASS')
A = [F(3), F(5), F(7)]
e = [F(1, 11), F(-2, 13), F(3, 17)]
mu = F(2, 19)
x = mu
for a, t in reversed(list(zip(A, e))):
    x = a * x + t
p = F(1)
expanded = F(0)
for a, t in zip(A, e):
    expanded += p * t
    p *= a
assert x == expanded + p * mu
print('three-step error orientation: PASS')
