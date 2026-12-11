"""Exact tables and scale algebra only; the Wilson Ward/spectral calculations are analytical."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product

# A one-path law with within-path bank dependence.
states = list(product(range(2), repeat=2))
mu = dict(zip(states, map(F, ["3/8", "1/8", "1/8", "3/8"])))
mA = {a: sum(mu[a, b] for b in range(2)) for a in range(2)}
mB = {b: sum(mu[a, b] for a in range(2)) for b in range(2)}
F2 = [tuple(s) for s in product(states, repeat=2)]
p = {((a, c), (b, d)): mu[a,b]*mu[c,d] for ((a,b),(c,d)) in F2}
pm = {((a, c), (b, d)): mA[a]*mA[c]*mB[b]*mB[d] for ((a,b),(c,d)) in F2}
ref = {x: F(0) for x in p}
for a, c, b, d in product(states, repeat=4):
    ref[(a[0], c[0]), (b[1], d[1])] += mu[a]*mu[c]*mu[b]*mu[d]
assert ref == pm
one_ratio = {x: mu[x]/(mA[x[0]]*mB[x[1]]) for x in mu}
events = 0
for x, y in p:
    a, c = x
    b, d = y
    assert p[x,y]/ref[x,y] == one_ratio[a,b]*one_ratio[c,d]
    assert p[x,y] == p[x[::-1],y[::-1]]  # no separate invariance of p asserted
    assert ref[x,y] == ref[x[::-1],y] == ref[x,y[::-1]]
    Q = F((a-c)*(b-d),2)
    assert Q == -F((c-a)*(b-d),2)
    events += 1
mean_P = sum(w*F((x[0]-x[1])*(y[0]-y[1]),2) for (x,y),w in p.items())
mean_R = sum(w*F((x[0]-x[1])*(y[0]-y[1]),2) for (x,y),w in ref.items())
assert mean_P == F(1,8) and mean_R == 0

# Common exterior metadata can correlate charts unconditionally. They factor only given it.
def prob(v, j, side):
    return F(1+(v+j+side)%6, 8)
center_checks = 0
for y1,y2 in product(range(3), repeat=2):
    for j in range(4):
        e_left = prob(y1,j,0) - prob(y2,j,0)
        for y3, y4 in product(range(3),repeat=2):
            e_right = prob(y3,j,1) - prob(y4,j,1)
            ps = [prob(y1,j,0),prob(y2,j,0),prob(y3,j,1),prob(y4,j,1)]
            expectation = F(0)
            for st in product(range(2),repeat=4):
                m = F(1)
                for p_i, z_i in zip(ps, st):
                    m *= p_i if z_i else 1-p_i
                expectation += m*F((st[0]-st[1])*(st[2]-st[3]),2)
            assert expectation == e_left*e_right/2
            center_checks += 1

for eta in (F(j,960) for j in range(1,120)):
    d_exp = F(1,8)-eta
    eps_power = F(1,2)-4*d_exp
    assert eps_power > 0
    assert eps_power*F(2,5) == F(8,5)*eta
    assert eps_power*F(2,3) == F(8,3)*eta
    assert -2*eps_power + 3*eps_power*F(2,3) == 0
    assert eps_power*F(2,5) < eps_power*F(2,3) < 2*eps_power

print(f"PASS: {events} exact selected-pair density/ratio tuples, "
      f"{center_checks} conditioned four-copy product fixtures, 119 exponent guards.")
