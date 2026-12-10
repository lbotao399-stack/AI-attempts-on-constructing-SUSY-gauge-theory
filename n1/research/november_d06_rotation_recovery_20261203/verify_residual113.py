"""Exact regression for local Haar score removal (not simulation/proof of Wilson).
Four compact SU(2) slots, coupled nearest-neighbor positive polynomial weight.
The two endpoint score footprints are disjoint; dependence travels through both
middle slots. Polynomial Haar integration uses exact normalized S^3 moments.
"""
from itertools import product
from fractions import Fraction as Q
from math import prod
from functools import lru_cache
import sympy as sp

q = [sp.symbols(f'q{i}_0:4') for i in range(4)]
vs = tuple(v for slot in q for v in slot)


def X(i, f):
    a, b, c, d = q[i]
    return -b*sp.diff(f,a) + a*sp.diff(f,b) - d*sp.diff(f,c) + c*sp.diff(f,d)


@lru_cache(None)
def haar_s3(es):
    if any(e % 2 for e in es):
        return Q(0)
    ks = tuple(e//2 for e in es)
    n = sum(ks)
    num = prod(prod(range(1, 2*k, 2)) for k in ks)
    den = prod(range(4, 4 + 2*n, 2))
    return Q(num, den)


def ih(expr):
    """Integral of a polynomial over four independent Haar SU(2) slots."""
    out = Q(0)
    for ex, coeff in sp.Poly(expr, vs, domain=sp.QQ).terms():
        m = prod(haar_s3(tuple(ex[4*j:4*j+4])) for j in range(4))
        out += Q(coeff)*m
    return out

# check the elementary S^3 moments and actual compact left-tangent rule
assert haar_s3((0,0,0,0)) == 1
assert haar_s3((2,0,0,0)) == Q(1,4)
assert haar_s3((4,0,0,0)) == Q(1,8)
assert haar_s3((2,2,0,0)) == Q(1,24)
for i in range(4):
    assert sp.expand(X(i,sum(v*v for v in q[i]))) == 0
    for es in product(range(3), repeat=4):
        mon = prod(v**e for v,e in zip(q[i],es))
        assert ih(X(i,mon)) == 0

# Exact pointwise residual identity, with b*beta=root. Test rational data
# including negative derivative/divergence/drift values.
checks = 0
for beta in (1,4,9,16,25):
    root = Q(int(beta**0.5)); b = 1/root
    for vals in product((-2,0,3), repeat=7):
        u,v,p,xe,xf,dh,drift = (Q(n,7) for n in vals)
        score = -4*b*(xf+v*(dh-beta*xe+drift))
        residual = v*(u-4*root*xe)+4*(b*xf-p)+4*b*v*(dh+drift)
        assert u*v-4*p == score+residual
        checks += 1

# Coupled chain with all three edge factors nontrivial and positive.
# Use beta=16 (4/sqrt(beta)=1) and F_v=q_{endpoint,1} in each score.
# At the two endpoints the scores are ratios with disjoint denominators.
# Retain each full density factor, including the middle edge.
chains=0
weighted_checks=0
for eps in map(sp.Rational,(Q(1,2),Q(1,3),Q(3,4),Q(-1,2))):
    a=1+eps*q[0][0]*q[1][0]
    b=1+eps*q[1][0]*q[2][0]
    c=1+eps*q[2][0]*q[3][0]
    assert abs(eps)<1
    w=a*b*c
    Z=ih(w)
    assert Z==1
    sx=-X(0,q[0][1]*a) # Score_x=sx/a
    sy=-X(3,q[3][1]*c) # Score_y=sy/c
    assert ih(sx*b*c)==0 and ih(a*b*sy)==0
    for B in (q[0][0],q[0][1],q[1][0],q[2][0],q[3][0],q[0][0]*q[3][0],q[0][1]*q[1][0],q[0][0]**2*q[2][0]):
        assert ih(sx*b*c*B)==ih(w*q[0][1]*X(0,B))
        assert ih(a*b*sy*B)==ih(w*q[3][1]*X(3,B))
        weighted_checks+=2
    tx,ty=q[0][0],q[3][0]
    assert ih(w*tx)==0 and ih(w*ty)==0
    rx_num=tx*a-sx # residual R_x=rx_num/a
    ry_num=ty*c-sy
    assert ih(rx_num*b*c)==0 and ih(a*b*ry_num)==0
    # First IBP against true t_y; second against true local residual R_x.
    assert ih(sx*b*c*ty)==0
    assert ih(rx_num*b*sy)==0
    far=ih(w*tx*ty)
    assert far==Q(eps)**3/256 and far!=0
    assert far==ih(rx_num*b*c*ty)==ih(rx_num*b*ry_num)
    chains+=1

# Scope veto: if the second field moves a coordinate read by the first
# residual, score orthogonality cannot be assumed (even under product Haar).
T=q[0][0]; S=-X(0,q[0][1]); R=T-S
assert ih(T)==ih(S)==ih(R)==0
assert ih(T*T)==Q(1,4) and ih(R*R)==1 and ih(R*S)!=0

# Exact normalized three-dimensional Fejér coefficients, near/far cardinality
# split. This tests the scalar weighted floor, not a Wilson concentration bound.
fejer=0
for l in (2,3,4,6):
    wts={z:prod(Q(l-abs(x),l*l) for x in z)
         for z in product(range(-l+1,l),repeat=3)}
    assert sum(wts.values())==1 and max(wts.values())==Q(1,l**3)
    for R in range(l):
        near=[z for z in wts if max(map(abs,z))<=R]
        for delta in (Q(1,3),Q(1,7)):
            weighted=sum(a*(1 if z in near else delta) for z,a in wts.items())
            assert weighted<=Q(len(near),l**3)+delta
            fejer+=1
print(f'PASS: {checks} exact score identities, 324 compact Haar tangent tests, '
      f'{chains} coupled SU(2) chain remote double-score tests (nonzero covariance), '
      f'{weighted_checks} genuine weighted Haar IBPs, overlap veto, {fejer} Fejer floor splits')
