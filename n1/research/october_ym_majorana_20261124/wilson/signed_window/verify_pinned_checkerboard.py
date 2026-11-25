"""Exact forest reflection and endpoint Rayleigh tests for the pinned Wilson example."""
from fractions import Fraction as F
from itertools import product


def phase_power(x, y):
    rx, ry = x % 3, y % 3
    root_sign = (-1) ** (x - rx + y - ry)
    return root_sign * ((rx % 2) - (-1) ** rx * (ry % 2))


def multiply(u, v):
    return u[0] * v[0] - u[1] * v[1], u[0] * v[1] + u[1] * v[0]


def unit_power(u, n):
    if n < 0:
        return unit_power((u[0], -u[1]), -n)
    result = (F(1), F(0))
    for _ in range(n):
        result = multiply(result, u)
    return result


for j in (1, 2, 3, 4):
    b = 3 ** j
    n = 2 * b
    for x, y in product(range(n), repeat=2):
        ix, iy = (b - 1 - x) % n, (b - 1 - y) % n
        assert ix // b == x // b and iy // b == y // b
        assert phase_power(ix, iy) == phase_power(x, y)
        assert phase_power(ix, y) == phase_power(x, y)
        assert phase_power(x, iy) == phase_power(x, y)
        assert phase_power((x + b) % n, y) == -phase_power(x, y)
        for dx, dy in ((1, 0), (0, 1)):
            assert (-1) ** (ix + iy - dx - dy) == -(-1) ** (x + y)
print('four depths: full and individual reflections preserve all terminal cells and ordered phases')

# A uniform superposition of the four terminal cells in the two active axes
# loads only period-six waves and is constant in the two spectator axes.
m, b = F(-2, 5), 9
p = F(2, b - 1)
assert abs(m) > p
r = F(333, 1000)
cosine, sine = (1-r*r)/(1+r*r), 2*r/(1+r*r)
alpha = m + 2*(1-cosine)
assert alpha < 0
unit = cosine, sine
values = [unit_power(unit, phase_power(x, y)) for x, y in product(range(6), repeat=2)]
mean = tuple(sum(value[k] for value in values)/len(values) for k in (0, 1))
weight = mean[0]**2 + mean[1]**2
assert 0 < weight <= 1
# The scalar Wilson part on a Fourier pair has eigenvalues 2 ± sqrt(sq).
# Outside the constant/alternating pair its mass-shifted lower value exceeds 1/3.
for x, y in product((F(-1), F(-1, 2), F(1, 2), F(1)), repeat=2):
    if x == y and abs(x) == 1:
        continue
    sq = cosine**2 * (x+y)**2 + sine**2 * (x-y)**2
    assert sq < (2+m-F(1,3))**2
# Within the removed pair only the alternating wave remains in the complement.
assert 2+m+2*cosine > F(1,3)
rayleigh_upper = weight/alpha + 3*(1-weight)
assert rayleigh_upper < -1/p
print('rational period-six source: a charged compression Rayleigh quotient is below -1/p')
