#!/usr/bin/env python3
"""Finite exact arithmetic checks for source-weighted coarse-skeleton theorem.
Not a numerical simulation of the actual Wilson law or proof of asymptotic TV.
"""
from fractions import Fraction as Q
from itertools import product
from random import Random

count = {}
def ck(name, truth):
    assert truth, name
    count[name] = count.get(name, 0) + 1

# Uniform high-weight inequality and exact low-weight mean-square formula.
ck("high-spin sinc Taylor", 1-Q(1,24)+Q(1,1920)<Q(31,32))
ck("high-spin annulus constant",Q(31,32)*Q(600,599)<Q(49,50))
ck("sin lower ratio",1-Q(1,600)==Q(599,600))
for j in range(1,1025):
    c=sum((j-2*v)**2 for v in range(j+1))
    ck("mean squared weight",3*c==(j+1)*j*(j+2))
    ck("nontrivial mean square",c>=j+1)

# Exact coarse edge interior geometry, periodic distances. Test all pairs of
# axes/relative coarse base vertices, and extreme/middle parameters.
def dist(x,y,N):
    return sum(min((a-b)%N,(b-a)%N) for a,b in zip(x,y))
def pt(base,axis,t,N):
    return tuple((p+(t if i==axis else 0))%N for i,p in enumerate(base))
def edgepoints(base,axis,t,N):
    return pt(base,axis,t,N),pt(base,axis,t+1,N)
def ed(e,f,N):
    return min(dist(x,y,N) for x,y in product(e,f))
for ell in (8,12,16):
    N=3*ell
    base=(0,0,0,0)
    lo=(ell+3)//4
    hi=(3*ell)//4-1
    positions=(lo,(lo+hi)//2,hi)
    for a,b in product(range(4),repeat=2):
        for vec in product(range(3),repeat=4):
            other=tuple(t*ell for t in vec)
            if a==b and base==other:continue
            for s,t in product(positions,repeat=2):
                ck("distinct coarse middle separation",
                   ed(edgepoints(base,a,s,N),edgepoints(other,b,t,N),N)>=ell//4-1)
    # A periodically translated anchor ball removes only O(radius / spacing + 1)
    # regularly spaced candidates on a straight path.
    step=3
    piv=list(range(lo,hi+1,step))
    for r in (1,2,3):
        for x in range(N):
            anchor=(x,0,0,0)
            removed=sum(min(dist(anchor,y,N) for y in edgepoints(base,0,s,N))<=r for s in piv)
            ck("bounded anchor pivot loss",removed<=2*((2*r+3)//step+2))

# Product-TV inequality for exact small rational independent reference laws.
rng=Random(30075)
def prob(n):
    a=[rng.randrange(1,11) for _ in range(n)]
    return [Q(x,sum(a)) for x in a]
def tensor(laws):
    result=[Q(1)]
    for l in laws:result=[x*y for x in result for y in l]
    return result
def l1(a,b): return sum(abs(x-y) for x,y in zip(a,b))
for _ in range(300):
    dims=[rng.randrange(2,5) for _ in range(rng.randrange(1,5))]
    A=[prob(n) for n in dims];B=[prob(n) for n in dims]
    ck("product-TV telescope",l1(tensor(A),tensor(B))<=sum(l1(x,y) for x,y in zip(A,B)))
    # Conditional moment / covariance stability exact test on finite positive law.
    ng,nu=3,4
    w=prob(ng); laws=[prob(nu) for _ in range(ng)]
    q=[Q(rng.randrange(-10,11),10) for _ in range(nu)]
    t=[Q(rng.randrange(-10,11),10) for _ in range(nu)]
    ux=[sum(p*x for p,x in zip(l,q)) for l in laws]
    uy=[sum(p*x for p,x in zip(l,t)) for l in laws]
    uxy=[sum(p*x*y for p,x,y in zip(l,q,t)) for l in laws]
    mx=sum(p*x for p,x in zip(w,ux));my=sum(p*y for p,y in zip(w,uy))
    mxy=sum(p*z for p,z in zip(w,uxy))
    cov=mxy-mx*my
    cond=[z-x*y for z,x,y in zip(uxy,ux,uy)]
    dx=sum(p*abs(x-mx) for p,x in zip(w,ux))
    dy=sum(p*abs(y-my) for p,y in zip(w,uy))
    dxy=sum(p*abs(z-mxy) for p,z in zip(w,uxy))
    ck("conditional covariance survival",sum(p*abs(c-cov) for p,c in zip(w,cond))<=dxy+dx+dy)
    ck("total covariance",
       sum(p*c for p,c in zip(w,cond))+sum(p*(x-mx)*(y-my) for p,x,y in zip(w,ux,uy))==cov)
    ck("L2 projection from L1",sum(p*(x-mx)**2 for p,x in zip(w,ux))<=2*dx)

print("EXACT FINITE CHECKS:",count,"TOTAL",sum(count.values()))

