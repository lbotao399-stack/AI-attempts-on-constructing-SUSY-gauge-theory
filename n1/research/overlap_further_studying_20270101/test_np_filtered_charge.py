"""Exact linear algebra checks for the physical filtration, no loop input."""
from fractions import Fraction as F
from itertools import product


def cols(*rows):
    return tuple(zip(*rows))


def mul(a, b):
    return cols(*(tuple(sum(x*y for x, y in zip(row, v)) for row in a)
                  for v in cols(*b)))


def sub(a, b):
    return tuple(tuple(x-y for x, y in zip(r, s)) for r, s in zip(a, b))


def check_shear(t):
    # Two characters on an even block with a sheared lower representative.
    r = ((1, -2*t), (0, -1))
    g = ((1, -t), (-t, 1+t*t))
    assert mul(mul(cols(*r), g), r) == g
    u = mul(((1, 0), (0, -1)), r)
    ui = ((1, 2*t), (0, 1))
    e = sub(cols(*u), ui)
    assert e[0][1] == 2*g[0][1] and e[1][0] == -2*t


def check_pairs(t, a):
    # d y = z + t b, d x = t z + (t^2 + a) b in order y,z,x,b
    d = ((0, 0, 0, 0), (1, 0, t, 0), (0, 0, 0, 0), (t, 0, t*t+a, 0))
    h = ((0, 1, 0, 0),) + ((0,)*4,)*3
    pi = ((0, 0, 1, 0), (0, -t, 0, 1))
    one = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
    p = sub(sub(one, mul(d, h)), mul(h, d))
    i = mul(p, cols(one[2], one[3]))
    assert mul(d, d) == ((0,)*4,)*4
    assert mul(h, mul(d, h)) == h and mul(p, p) == p
    assert mul(pi, i) == ((1, 0), (0, 1)) and mul(i, pi) == p
    reduced = mul(pi, mul(d, i))
    assert reduced == ((0, 0), (a, 0))
    assert mul(d, i) == mul(i, reduced) and mul(pi, d) == mul(reduced, pi)


for m in (2, 5, 17, 101):
    check_shear(F(1, m))
    for drop in (0, 6, 12, 18):
        check_pairs(F(1, m), F(1, m**drop))
    check_pairs(F(-2, m), 0)

seen = set()
for n, r in product(range(33), repeat=2):
    if r > n:
        continue
    for k in range(n+1):
        p = k-n+r+1
        if p < 0 or p > k or (p-r-1) % 4:
            continue
        s, rem = divmod(n-k, 4)
        assert rem == 0 and p == r+1-4*s
        assert (2*n+r)+1-(2*k+p) == 12*s
        seen.add(s)
assert seen == set(range(9))
print("Filtered charge: reflected shear, cancellation, grade drops through N=32")
