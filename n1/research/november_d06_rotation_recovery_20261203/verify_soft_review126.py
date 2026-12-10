"""Independent exact review: finite alternating, unequal slabs; canonical marginal score."""
from itertools import product
from fractions import Fraction as Q
from math import prod
# A periodic coordinate circle with alternating unequal slabs, nearest and next-neighbor action.
n=10
states=list(product((-1,1),repeat=n))
Eidx=(0,1,5,6); Oidx=tuple(i for i in range(n) if i not in Eidx)
E=[tuple(s[i] for i in Eidx) for s in states]
O=[tuple(s[i] for i in Oidx) for s in states]
# Rational positive finite-range action; distinct conditionally resampled same-color slabs
# separated by at least two kept coordinates; include 3-body interaction factors.
w=[Q(prod((2 if s[i]==s[(i+1)%n] else 1)*(3 if s[i]*s[(i+1)%n]*s[(i+2)%n]==1 else 1) for i in range(n))) for s in states]
Z=sum(w)
def cond(f,labels):
    den={};num={}
    for l,a,p in zip(labels,f,w):
        den[l]=den.get(l,0)+p
        num[l]=num.get(l,0)+p*a
    return [num[l]/den[l] for l in labels]
def ip(f,g):return sum(p*a*b for p,a,b in zip(w,f,g))/Z
def K(f):return [(a+b)/2 for a,b in zip(cond(f,E),cond(f,O))]
def A(f):return [a-b for a,b in zip(f,K(f))]
checks=0
for j in range(n):
    f=[Q(s[j]) for s in states]
    # for each updated slab verify conditional factorization of separated coordinates
    # on same color given opposite one, including an additional outside factor.
    for labels,ia,ib in ((E,2,7),(O,0,5)):
        a=[Q(s[ia]+s[(ia+1)%n]) for s in states]
        b=[Q(s[ib]*s[(ib+1)%n]) for s in states]
        assert cond([x*y for x,y in zip(a,b)],labels)==[x*y for x,y in zip(cond(a,labels),cond(b,labels))]
        checks+=1
# Real separated F and G, even if E[F G] nonzero, first variation precisely zero.
for j,k in ((0,5),(1,6),(2,7),(3,8),(4,9)):
    f=[Q(s[j]) for s in states]
    g=[Q(s[k]) for s in states]
    assert ip(f,A(g))==0
    checks+=1
# On a larger unit-range periodic toy, choose enough separation for degree-1 filter exact.
n=12;states=list(product((-1,1),repeat=n))
E=[s[::2] for s in states];O=[s[1::2] for s in states]
w=[Q(prod(2 if s[i]==s[(i+1)%n] else 1 for i in range(n))) for s in states];Z=sum(w)
for j,k in ((0,6),(1,7),(2,8),(3,9)):
    f=[Q(s[j]) for s in states];g=[Q(s[k]) for s in states]
    for a in (Q(1,5),Q(2,3),Q(1)):
        af=A(f);ag=A(g)
        pf=[x-a*y for x,y in zip(f,af)]
        pg=[x-a*y for x,y in zip(g,ag)]
        assert ip(pf,pg)==ip(f,g);checks+=1
# 3x3 full-rank positive law: two centered canonical directions with rho,
# arbitrary mixture of v=f(X)+g(Y); exact inverse K price and marginal predictions.
can=0
for rho in (Q(1,9),Q(1,2),Q(7,8),Q(999,1000)):
    states=list(product(range(3),repeat=2))
    w=[(1-rho)/9+rho*Q(int(x==y),3) for x,y in states];Z=sum(w)
    E=[x for x,y in states];O=[y for x,y in states]
    for f,g in (((1,0,-1),(2,-1,-1)),((3,-4,1),(1,2,-3)),((1,1,-2),(-3,2,1))):
        vs=[Q(f[x]+g[y]) for x,y in states]
        u=[Q(f[x]+g[x]+f[y]+g[y],2) for x,y in states]
        kw=(1+rho)/2
        assert K(u)==[kw*x for x in u]
        assert ip(u,vs)==ip(u,u)
        pv=cond(vs,E);qv=cond(vs,O)
        assert ip(u,u)<=(ip(pv,pv)+ip(qv,qv))/(2*kw)
        can+=1
print(f'PASS: {checks} exact unequal-slab/factorization/finite propagation filter guards; {can} nonbinary centered canonical score prices')
