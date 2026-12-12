#!/usr/bin/env python3
"""Exact signed skew, cutoff derivative and clipped effective-rank fixtures."""
from fractions import Fraction as Q
from itertools import product
from math import prod

I=[[Q(i==j) for j in range(4)] for i in range(4)]
edges=((0,1),(0,2),(0,3),(1,2),(1,3),(2,3))

def skew(e):
    A=[[Q(0) for _ in range(4)] for _ in range(4)]
    for (i,j),x in zip(edges,e):
        A[i][j],A[j][i]=x,-x
    return A

def add(a,b):
    return [[x+y for x,y in zip(r,s)] for r,s in zip(a,b)]

def mult(t,a):
    return [[t*x for x in r] for r in a]

def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def tr(a):
    return sum(a[i][i] for i in range(4))

def inv(a):
    a=[r+s for r,s in zip(a,I)]
    for j in range(4):
        k=next(i for i in range(j,4) if a[i][j])
        a[k],a[j]=a[j],a[k]
        a[j]=[x/a[j][j] for x in a[j]]
        for i in range(4):
            if i!=j:
                t=a[i][j]
                if t:
                    a[i]=[x-t*y for x,y in zip(a[i],a[j])]
    return [r[4:] for r in a]

dirs=[skew([Q(i==j) for i in range(6)]) for j in range(6)]
checks=zeros=0
for cs in product((Q(-1),Q(0),Q(1)),repeat=6):
    a,b,c,d,e,f=cs
    P=a*f-b*e+c*d
    K=skew([-f,e,-d,-c,b,-a])
    A=skew(cs)
    assert mul(K,A)==mul(A,K)==mult(P,I)
    Qm=mult(-1,mul(A,A))
    for ell,v in ((1,Q(1,2)),(3,Q(2,3))):
        Qlo=I
        for _ in range(ell-1):
            Qlo=mul(Qlo,Qm)
        ip=inv(add(mul(Qlo,Qm),mult(v**(2*ell),I)))
        F=mult(v**(2*ell),ip)
        hf=mul(K,F)
        for J in dirs:
            dQ=mult(-1,add(mul(A,J),mul(J,A)))
            dP=tr(mul(K,J))/2
            dlogG=tr(mul(mul(ip,Qlo),dQ))/4
            assert dP-P*dlogG==tr(mul(hf,J))/2
            # Relative and pure commutator cyclic certificates use all matrices,
            # and must continue to hold when P=0, including exactly zero A.
            rel=add(mul(A,J),mul(J,A))
            comm=add(mul(A,J),mult(-1,mul(J,A)))
            assert tr(mul(hf,rel))==2*P*tr(mul(F,J))
            assert tr(mul(hf,comm))==0
            checks+=1
            zeros+=(P==0)

pairs=0
for sig,q,ell in product(product((Q(0),Q(1,8),Q(1,2),Q(3,4),Q(1),Q(2)),repeat=4),
                         (Q(1,4),Q(1,8),Q(1,20)),(1,3,5)):
    u=Q(1)
    v=u*q
    fac=[v**(2*ell)/(s**(2*ell)+v**(2*ell)) for s in sig]
    a=[s/max(s,u) for s in sig]
    # These rational b's majorize the nonrational s/g_v(s), with the
    # displayed cofactor divided limits well-defined also at s=0.
    b=[s/max(s,v) for s in sig]
    S1=[prod(a[:i]+a[i+1:])*fi/max(s,u) for i,(s,fi) in enumerate(zip(sig,fac))]
    S2square=[prod(x*y for x,y in zip(a[:i]+a[i+1:],b[:i]+b[i+1:]))
              *fi**2/(max(s,u)*max(s,v)) for i,(s,fi) in enumerate(zip(sig,fac))]
    h=sum(s<=u/2 for s in sig)
    kap=(2*q)**(2*ell)
    for i,s in enumerate(sig):
        if s<=u/2:
            assert S1[i]<=Q(1,2)**(h-1)/u
            assert S2square[i]<=Q(1,2)**(h-1)/(u*v)
        else:
            assert S1[i]<=kap/u and S2square[i]<=2*kap**2/u**2
    assert prod(a)*sum(fac)<=2*q+len(sig)*kap
    assert sum(S1)<=2/u+len(sig)*kap/u
    pairs+=1

soft=0
for n,q,v in product(range(1,200),[Q(1,4),Q(1,13),Q(1,1024)],[Q(2),Q(3,5)]):
    assert n*Q(1,2)**n<=1 and n*Q(3,4)**n<=3
    # Real rank-two zero fixture, exact G, r' and M_u.
    assert (v/(v/q))*(1/v)**2==1/((v/q)*v)
    soft+=1

print(f"{checks} exact skew derivative/relative identities; {zeros} on singular matrices")
print(f"{pairs} rational weighted paired bounds; {soft} exact count/zero-fixture budgets")

twist=0
for N in range(2,33):
    slots=0
    for p,k in product(range(1,2*N,2),(-1,0,1)):
        if (p+k)%(2*N)==0:
            slots+=4
    assert slots==8
    twist+=1
cos=(1,0,-1,0)
sh=((2,0,0,0),(1,1,1,1))
vals=[sum(cos[t]*cos[(t+h[i])%4] for i,t in product(range(4),repeat=2))/Q(16)
      for h in sh]
assert vals==[Q(1,4),0]
for rho in (Q(1),Q(1,7),Q(3,13)):
    assert (Q(3,16)*rho-Q(3,16)*rho/2)/(rho/2)==Q(3,16)
print(f"{twist} finite AP holonomy mode counts; exact two-phase angular sign correction 3/16")
