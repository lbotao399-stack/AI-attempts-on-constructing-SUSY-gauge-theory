#!/usr/bin/env python3
"""Exact original thermal Wilson spin-trace algebra; no ensemble sampling."""
from fractions import Fraction as F
from itertools import product, combinations
from math import isqrt
import json

Z = (F(0), F(0))
O = (F(1), F(0))
I = (F(0), F(1))

def q(x, y=0): return (F(x), F(y))
def add(a, b): return (a[0]+b[0], a[1]+b[1])
def neg(a): return (-a[0], -a[1])
def conj(a): return (a[0], -a[1])
def mul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def zeros(n, m=None): return [[Z for _ in range(n if m is None else m)] for _ in range(n)]
def eye(n): return [[O if j == i else Z for j in range(n)] for i in range(n)]
def trans(a): return [list(row) for row in zip(*a)]
def dag(a): return [[conj(x) for x in row] for row in zip(*a)]
def ms(a, s): return [[mul(x, s) for x in row] for row in a]
def ma(*aa):
    out = zeros(len(aa[0]), len(aa[0][0]))
    for a in aa:
        for i, row in enumerate(a):
            for j, x in enumerate(row): out[i][j] = add(out[i][j], x)
    return out
def mm(a, b):
    out = zeros(len(a), len(b[0]))
    for i, row in enumerate(a):
        for k, x in enumerate(row):
            if x == Z: continue
            for j, y in enumerate(b[k]):
                if y != Z: out[i][j] = add(out[i][j], mul(x, y))
    return out
def kron(a, b):
    return [[mul(x, y) for x in ar for y in br] for ar in a for br in b]
def blocks(a, b, c, d):
    return [ra+rb for ra, rb in zip(a, b)]+[rc+rd for rc, rd in zip(c, d)]
def matreal(a): return [[q(x) for x in row] for row in a]

E2, E3, E4, E12 = eye(2), eye(3), eye(4), eye(12)
zero2 = zeros(2)
eps = matreal([[0, 1], [-1, 0]])
pauli = [matreal([[0, 1], [1, 0]]), [[Z, neg(I)], [I, Z]], matreal([[1, 0], [0, -1]])]
gamma = [blocks(E2, zero2, zero2, ms(E2, q(-1)))]
gamma += [blocks(zero2, ms(p, I), ms(p, neg(I)), zero2) for p in pauli]
C = blocks(zero2, eps, eps, zero2)
C12 = kron(C, E3)

def cross(a, b): return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
def qp(q1, q2):
    x, a = q1[0], q1[1:]
    y, b = q2[0], q2[1:]
    return (x*y-sum(u*v for u, v in zip(a, b)),
            *(x*v+y*u+w for u, v, w in zip(a, b, cross(a, b))))
def qi(q1): return (q1[0], *(-x for x in q1[1:]))
def adj(q1):
    cols = []
    for j in range(3):
        e = (F(0), *(F(i == j) for i in range(3)))
        cols.append(qp(qp(q1, e), qi(q1))[1:])
    return matreal(list(zip(*cols)))

QUATS = [(F(3,5),F(4,5),F(0),F(0)),
         (F(5,13),F(0),F(12,13),F(0)),
         (F(8,17),F(0),F(0),F(15,17)),
         (F(1,2),F(1,2),F(1,2),F(1,2))]
ROTS = [adj(x) for x in QUATS]

def wilson(phases, mass):
    ws, aa = [], []
    for phase, rot in zip(phases, ROTS):
        T = ms(rot, phase)
        ws.append(ma(E3, ms(ma(T, dag(T)), q(F(-1,2)))))
        aa.append(ms(ma(T, ms(dag(T), q(-1))), q(F(1,2))))
    W = ma(*ws)
    D = ma(kron(E4, ma(W, ms(E3, q(mass)))),
           *[kron(g, a) for g, a in zip(gamma, aa)])
    return ws, aa, W, D

def spintrace(a):
    return [[sumq(a[3*s+i][3*s+j] for s in range(4)) for j in range(3)] for i in range(3)]
def sumq(xs):
    r = Z
    for x in xs: r = add(r, x)
    return r

def sqrt_interval(x, scale=10**30):
    n = isqrt(x.numerator*scale*scale//x.denominator)
    lo, hi = F(n, scale), F(n+1, scale)
    assert lo*lo <= x < hi*hi
    return lo, hi

def main():
    assert trans(C) == ms(C, q(-1)) and mm(dag(C), C) == E4
    for i, g in enumerate(gamma):
        assert dag(g) == g and mm(g, g) == E4
        assert mm(trans(g), C) == ms(mm(C, g), q(-1))
        for j, h in enumerate(gamma):
            assert ma(mm(g, h), mm(h, g)) == ms(E4, q(2 if i == j else 0))
    for quat, rot in zip(QUATS, ROTS):
        assert sum(x*x for x in quat) == 1
        assert mm(dag(rot), rot) == E3
    noncommuting = sum(qp(a,b) != qp(b,a) for a,b in combinations(QUATS, 2))
    assert noncommuting == 6
    delta = F(1,2592)
    spatial = [O, I, q(-1), neg(I)]
    count = 0
    for phases in product([I, neg(I)], spatial, spatial, spatial):
        ws, aa, W, Dm = wilson(phases, -delta)
        Gm = mm(dag(Dm), Dm)
        Wm = ma(W, ms(E3, q(-delta)))
        rhs = ms(ma(mm(Wm, Wm), *[mm(dag(a), a) for a in aa]), q(4))
        assert spintrace(Gm) == rhs
        for w, a in zip(ws, aa):
            assert mm(dag(a), a) == ma(ms(w, q(2)), ms(mm(w,w), q(-1)))
        lhs_sos = ma(ms(ma(*[mm(w,w) for w in ws]),q(4)), ms(mm(W,W),q(-1)))
        diffs = [ma(a,ms(b,q(-1))) for a,b in combinations(ws,2)]
        assert lhs_sos == ma(*[mm(d,d) for d in diffs])
        Dp = ma(Dm,ms(E12,q(2*delta)))
        assert ma(mm(dag(Dp),Dp),ms(Gm,q(-1))) == ms(kron(E4,W),q(4*delta))
        _, _, _, Dopp = wilson([conj(p) for p in phases], -delta)
        assert mm(trans(Dm),C12) == mm(C12,Dopp)
        count += 1
    assert count == 128

    masses = [F(1,2592),F(1,5184),F(9820671690445,10**17),F(1,8),F(9,10)]
    optimization_checks = 0
    brackets = []
    for d in masses:
        lo,hi = sqrt_interval(144-136*d+17*d*d)
        tl,th = (lo-12+7*d)/4,(hi-12+7*d)/4
        deriv = lambda t: 4*d*(1-d)+(7*d-12)*t-2*t*t
        assert 0 < tl < th < d and deriv(tl)>0>deriv(th)
        simple_sq=(4*d+d*d)**3/108
        for k in range(101):
            t=d*k/100
            f=d*d+(2-2*d)*t+F(3,4)*t*t
            l=d*d+(4-2*d)*t+t*t/2
            assert f-(d-t)**2 == 2*t-t*t/4
            assert l == 2*f-(d-t)**2
            assert (d-t)**2*l <= simple_sq
            assert l <= d*d+4*t <= (8-2*d)*t+d*d
            optimization_checks += 1
        brackets.append({"delta":str(d),"t_star_lower":str(tl),"t_star_upper":str(th)})
    assert (4+F(1,2592))**3/128 < F(500145,10**6) < F(70721,10**5)**2

    # Negative controls: pair multiplicity does NOT make each value <= its mean,
    # and two low singular values alone do NOT imply the Wilson 3/2 exponent.
    a,b=F(1),F(3)
    assert b*b > (2*a*a+2*b*b)/4
    d=F(1,10000)
    assert (d*1)**2 > 4*d**3
    print(json.dumps({
        "status":"pass","arithmetic":"exact Gaussian rational, Python standard library",
        "geometry":[2,4,4,4],"thermal_momentum_blocks":count,
        "noncommuting_fundamental_direction_pairs":noncommuting,
        "checks_per_block":["full four-spin Gram trace","four directional quadratic identities",
                            "scalar sum of squares","mass reflection","opposite-momentum charge pairing"],
        "rational_optimization_checks":optimization_checks,
        "optimizer_brackets":brackets,"negative_controls":2,
        "negative_control_scope":"abstract skew spectra, not Wilson realizations",
        "scope":"finite original-stencil identities; no gauge integration or cutoff-uniform claim"
    },indent=2))

if __name__ == "__main__": main()
