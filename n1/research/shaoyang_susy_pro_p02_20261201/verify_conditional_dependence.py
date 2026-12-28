#!/usr/bin/env python3
"""Exact finite checks; no numerical physical gauge integral or repository writes."""
from fractions import Fraction as Q
from math import comb
import json


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def zeros(n, m=None):
    return [[Q(0) for _ in range(n if m is None else m)] for _ in range(n)]


def add(a, b):
    return [[x+y for x, y in zip(ar, br)] for ar, br in zip(a, b)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def mul(a, b):
    out = zeros(len(a), len(b[0]))
    for i, row in enumerate(a):
        for k, v in enumerate(row):
            if v:
                for j, w in enumerate(b[k]):
                    if w:
                        out[i][j] += v*w
    return out


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def trans(a):
    return list(map(list, zip(*a)))


def kron(a, b):
    return [[x*y for x in ar for y in br] for ar in a for br in b]


def rank(a):
    a = [row[:] for row in a]
    r = 0
    for col in range(len(a[0])):
        piv = next((i for i in range(r, len(a)) if a[i][col]), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        z = a[r][col]
        a[r] = [x/z for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][col]:
                z = a[i][col]
                a[i] = [x-z*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def inverse(a):
    n = len(a)
    unit = eye(n)
    a = [row[:]+unit[i] for i, row in enumerate(a)]
    for col in range(n):
        piv = next(i for i in range(col, n) if a[i][col])
        a[col], a[piv] = a[piv], a[col]
        z = a[col][col]
        a[col] = [x/z for x in a[col]]
        for i in range(n):
            if i != col and a[i][col]:
                z = a[i][col]
                a[i] = [x-z*y for x, y in zip(a[i], a[col])]
    return [row[n:] for row in a]


# Whole four-spinor and three-color forward/backward derivative.
pm = [[Q(i == j and i >= 2) for j in range(4)] for i in range(4)]
pp = [[Q(i == j and i < 2) for j in range(4)] for i in range(4)]
J = [[Q(0), Q(-1), Q(0)], [Q(1), Q(0), Q(0)], [Q(0), Q(0), Q(0)]]
fwd, bwd = scale(-1, kron(pm, J)), kron(pp, J)
de = zeros(24)
for i in range(12):
    for j in range(12):
        de[i][j+12] = fwd[i][j]
        de[i+12][j] = bwd[i][j]
de2 = mul(trans(de), de)
assert rank(de) == 8
assert de2 == trans(de2) and mul(de2, de2) == de2 and tr(de2) == 8
# Thus all eight nonzero singular values are exactly one.
R = [[Q(1), Q(0), Q(0)], [Q(0), Q(-7,25), Q(-24,25)], [Q(0), Q(24,25), Q(-7,25)]]
assert mul(trans(R), R) == eye(3)
shift = zeros(6)
for i in range(3):
    for j in range(3):
        shift[i][j+3] = R[i][j]
        shift[i+3][j] = Q(i == j)
assert mul(trans(shift), shift) == eye(6)
h = add(kron(pm, shift), kron(pp, trans(shift)))
assert mul(trans(h), h) == eye(24)
# Finite link change: both SO(3) differences keep rank two, both hops remain.
delta_r = add(R, scale(-1, eye(3)))
delta_fwd, delta_bwd = scale(-1, kron(pm, delta_r)), scale(-1, kron(pp, trans(delta_r)))
delta_d = zeros(24)
for i in range(12):
    for j in range(12):
        delta_d[i][j+12] = delta_fwd[i][j]
        delta_d[i+12][j] = delta_bwd[i][j]
delta_gram = mul(trans(delta_d), delta_d)
projector = scale(Q(25,64), delta_gram)
assert rank(delta_r) == 2 and rank(delta_fwd) == rank(delta_bwd) == 4
assert rank(delta_d) == 8 and mul(projector, projector) == projector
assert tr(projector) == 8 and Q(64,25) < 4


# Four-mode positive Pfaffian fixture, not a physical lattice truncation.
x, y = Q(1,5), Q(2,7)
a, b, u, v = 3+x, 4+y, Q(1,2), Q(1,3)
A = [[Q(0),a,u,Q(0)],[-a,Q(0),Q(0),v],[-u,Q(0),Q(0),b],[Q(0),-v,-b,Q(0)]]
Ae, Af = zeros(4), zeros(4)
Ae[0][1], Ae[1][0] = Q(1), Q(-1)
Af[2][3], Af[3][2] = Q(1), Q(-1)
C = inverse(A)
pf = a*b-u*v
assert pf > 0
score_e = Q(1,2)*tr(mul(C,Ae))
score_f = Q(1,2)*tr(mul(C,Af))
score_ef = -Q(1,2)*tr(mul(mul(mul(C,Ae),C),Af))
assert score_e == b/pf and score_f == a/pf
assert score_ef == -u*v/pf**2
# Explicit cofactor C_01=-b/(ab-uv): d_e C01=b^2/Pf^2,
# and d_f d_e C01=2b/Pf^2-2ab^2/Pf^3=-2buv/Pf^3.
cef = add(mul(mul(mul(mul(C,Ae),C),Af),C), mul(mul(mul(mul(C,Af),C),Ae),C))
assert C[0][1] == -b/pf
assert cef[0][1] == -2*b*u*v/pf**3
# The disconnected product of single scores is not the mixed log score.
assert score_e*score_f != score_ef


# Sharp two-state covariance coefficient and an external-dependence control.
for k in [Q(1), Q(7,5), Q(2), Q(9)]:
    weights = [[k, Q(1)], [Q(1), k]]
    norm = 2*(k+1)
    cov = sum(Q((1 if i == 0 else -1)*(1 if j == 0 else -1))*weights[i][j]/norm for i in range(2) for j in range(2))
    assert cov == (k-1)/(k+1)
    assert weights[0][0]*weights[1][1]/(weights[0][1]*weights[1][0]) == k*k
law = []
for z in [-1, 1]:
    for xx in [-1, 1]:
        for yy in [-1, 1]:
            prob = Q(1,2)*(Q(3,4) if xx == z else Q(1,4))*(Q(3,4) if yy == z else Q(1,4))
            law.append((z,xx,yy,prob))
assert sum(p for _,_,_,p in law) == 1
assert sum(xx*p for _,xx,_,p in law) == 0
assert sum(yy*p for _,_,yy,p in law) == 0
full_cov = sum(xx*yy*p for _,xx,yy,p in law)
assert full_cov == Q(1,4)
for z in [-1,1]:
    mean_x = sum(xx*p*2 for zz,xx,_,p in law if zz == z)
    mean_y = sum(yy*p*2 for zz,_,yy,p in law if zz == z)
    mixed = sum(xx*yy*p*2 for zz,xx,yy,p in law if zz == z)
    assert mean_x == Q(z,2) and mean_y == Q(z,2)
    assert mixed-mean_x*mean_y == 0


# Exact admissible endpoint scale; no floating-point logs, pi or exp.
B = 10368
lower = sum(Q(comb(B,j), B**j) for j in range(5))
assert lower > Q(100,37) > Q(8,3)
# (1+1/B)^B > lower gives r^B < 37/100 and < 3/8.
pi2_upper = Q(22,7)**2
m_inverse = 2592
N1 = 466620
d1 = N1//3-4
assert N1 % 3 == 0 and 2*d1 >= 30*B
bound1 = pi2_upper*m_inverse**2*Q(37,100)**30
assert bound1 < Q(1,100000)
N2 = 2000004
d2 = N2//3-4
assert N2 % 3 == 0 and 2*d2 >= 128*B
bound2 = pi2_upper*m_inverse**2*361*N2**6*Q(37,100)**128
assert bound2 < Q(1,10000000)
assert N2 > 9*10369
N_root = 373254
d_root = N_root//3-2
assert N_root % 3 == 0 and 2*d_root >= 24*B
bound_root = Q(10)*m_inverse**2*Q(3,8)**24
assert bound_root < Q(1,100)
# Directional resolvent q=1/(1+m): same exact binomial method.
Btime=2592
lower_time=sum(Q(comb(Btime,j),Btime**j) for j in range(5))
assert lower_time > Q(100,37) > Q(8,3)
Ntime1=116652
dtime1=Ntime1//3-4
assert Ntime1%3 == 0 and 2*dtime1 >= 30*Btime
boundtime1=pi2_upper*m_inverse**2*Q(37,100)**30
assert boundtime1 < Q(1,100000)
Ntime2=466572
dtime2=Ntime2//3-4
assert Ntime2%3 == 0 and 2*dtime2 >= 120*Btime
boundtime2=pi2_upper*m_inverse**2*361*Ntime2**6*Q(37,100)**120
assert boundtime2 < Q(1,10000000)
assert Ntime2 > 9*2593
Ntime_root=93318
dtime_root=Ntime_root//3-2
assert 2*dtime_root >= 24*Btime and Ntime_root%3 == 0
assert Q(10)*m_inverse**2*Q(3,8)**24 < Q(1,100)
# Full five-slice source slabs: 15 spatial + 4 temporal links/site.
assert 5*3+4 == 19
N0, t0 = 36, 12
support_a = {(t0+j) % N0 for j in range(-2,3)}
support_b = {j % N0 for j in range(-2,3)}
d0 = min(min((aa-bb)%N0,(bb-aa)%N0) for aa in support_a for bb in support_b)
assert d0 == t0-4 == 8

print(json.dumps({
  'status':'pass',
  'finite_algebra_groups':4,
  'link_derivative_dimension':24,
  'link_derivative_rank':8,
  'link_derivative_nonzero_singular_values':'eight copies of 1',
  'hopping_unitary_dimension':24,
  'finite_pfaffian_mixed_score':str(score_ef),
  'binary_covariance_constant':'sharp tanh(epsilon/4)',
  'external_covariance_negative_control':str(full_cov),
  'endpoint_rational_bounds':[
    {'N':Ntime_root,'temporal_distance':dtime_root,'link_counts':[1,1],'tau_less_than':'1/100'},
    {'N':Ntime1,'temporal_distance':dtime1,'link_counts':[1,1],'tau_less_than':'1/100000'},
    {'N':Ntime2,'temporal_distance':dtime2,'link_counts':'19*N^3 each','tau_less_than':'1/10000000'}],
  'weaker_graph_thresholds_replayed':[N_root,N1,N2],
  'physical_integral_evaluations':0,
  'new_endpoint_signs':0,
  'uses_floating_point':False,
  'writes':0
}, indent=2, sort_keys=True))
