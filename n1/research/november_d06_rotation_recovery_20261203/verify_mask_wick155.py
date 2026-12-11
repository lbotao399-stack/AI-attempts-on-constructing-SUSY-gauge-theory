#!/usr/bin/env python3
"""Exact weighted product-S3 Wick algebra and true-projector bookkeeping."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
import sys

pins = {
    "clip_entropy134.md": "910b34a068585baa255d1135b4571d86ac7204f4",
    "mask_gap154.md": "199289fca28db4431575d9f1cfdf02c29449ab5c",
    "annular_pressure_band154.md": "5fc5e014931017c6fd802df89044d55f3f7d747c",
    "contrast_review154.md": "534878adba9b36c873b02897aa5055dfc8efdffa",
}
for name, ref in pins.items():
    b=(Path(sys.argv[1])/name).read_bytes()
    assert sha1(f"blob {len(b)}\0".encode()+b).hexdigest()==ref, name

class P(dict):
    def __add__(p,q):
        if not isinstance(q,P): q=P({Z:Q(q)})
        s=P(p)
        for k,v in q.items():
            s[k]=s.get(k,Q(0))+v
            if not s[k]: del s[k]
        return s
    __radd__=__add__
    def __sub__(p,q): return p+(-1)*q
    def __rsub__(p,q): return (-1)*p+q
    def __mul__(p,q):
        if not isinstance(q,P):
            return P({k:v*q for k,v in p.items() if v*q})
        s=P()
        for a,u in p.items():
            for b,v in q.items():
                k=tuple(x+y for x,y in zip(a,b,strict=True))
                s[k]=s.get(k,Q(0))+u*v
        return P({k:v for k,v in s.items() if v})
    __rmul__=__mul__
    def d(p,i):
        keys=lambda a: tuple(v-(j==i) for j,v in enumerate(a))
        return P({keys(k):v*k[i] for k,v in p.items() if k[i]})
    def ha(p):
        def mom(k):
            if any(x%2 for x in k): return Q(0)
            t=Q(1)
            for e in range(n):
                u=k[4*e:4*e+4]
                for x in u:
                    for j in range(1,x,2): t*=j
                for j in range(sum(u)//2): t/=4+2*j
            return t
        return sum((v*mom(k) for k,v in p.items()),Q(0))

def gamma(p,q):
    ans=P()
    for index in sets:
        dp=[p.d(i) for i in index]
        dq=[q.d(i) for i in index]
        ans+=sum((a*b for a,b in zip(dp,dq,strict=True)),P())
        ans-=sum((u[i]*a for i,a in zip(index,dp,strict=True)),P())*sum(
            (u[i]*b for i,b in zip(index,dq,strict=True)),P())
    return ans

def lap(p):
    ans=P()
    for index in sets:
        dp=[p.d(i) for i in index]
        ans+=sum((p.d(i).d(i) for i in index),P())
        ans-=sum((u[i]*u[j]*a.d(j) for i,a in zip(index,dp,strict=True)
                  for j in index),P())
        ans-=3*sum((u[i]*a for i,a in zip(index,dp,strict=True)),P())
    return ans

def mp(v,a,w):
    return sum((a[i][j]*v[i]*w[j] for i in range(len(v)) for j in range(len(w))
                if a[i][j]),P())

count=0
for n in (1,2,3):
    Z=(0,)*(4*n)
    X=[tuple(int(i==j) for i in range(4*n)) for j in range(4*n)]
    u=[P({k:Q(1)}) for k in X]
    sets=[list(range(4*i,4*i+4)) for i in range(n)]
    # Strictly positive continuous Haar-polynomial interacting fixture. No
    # physical vMF probability approximation or asymptotic claim from it.
    den=1+sum((Q(1,10)*u[i] for i in range(1,4*n,4)),P())
    for e in range(n-1):
        den+=Q(1,7)*u[4*e]*u[4*e+4]+Q(1,11)*u[4*e+2]*u[4*e+5]
    assert den.ha()==1
    eta=[(2+e)*u[4*e+j] for e in range(n) for j in (1,2,3)]
    x=[p-(p*den).ha() for p in eta]
    l=[(2+e)**2 for e in range(n) for _ in range(3)]
    d=3*n
    WL=lambda p: -1*(den*lap(p)+gamma(den,p))
    rhoW=[Q(1,l[i])*WL(x[i])-den*x[i] for i in range(d)]
    assert all(p.ha()==0 for p in rhoW)
    for seed in range(4):
        B=[[Q((i*j+i+j+3*seed)%7-3,11) for j in range(d)] for i in range(d)]
        T=[[Q(B[i][j],l[i]+l[j]) for j in range(d)] for i in range(d)]
        f=mp(x,T,x)
        diag=[[T[i][j] if i//3==j//3 else Q(0) for j in range(d)] for i in range(d)]
        A=[[2*l[i]*T[i][j] for j in range(d)] for i in range(d)]
        rhs=den*(mp(x,B,x)-sum(B[i][i] for i in range(d)))+mp(rhoW,A,x)+2*den*mp(eta,diag,eta)
        # On-sphere Γ identity is valid modulo each |U_e|²=1. Integral
        # of squared residual certifies its exact value on the support.
        dR=WL(f)-rhs
        assert (dR*dR).ha()==0
        g=mp(x,B,x)
        assert (g*WL(f)).ha()==(den*gamma(g,f)).ha()
        count+=1

J=((Q(3,4),Q(1,8)),(Q(1,8),Q(1,2)))
K=((Q(1),Q(0)),(Q(0),Q(1,2)))
dot=lambda x,y:sum(v*w for v,w in zip(x,y,strict=True))
mx=lambda A,x:tuple(dot(r,x) for r in A)
for q in product((Q(-2),Q(1),Q(3)),repeat=2):
    h=mx(J,mx(J,q))
    projected=(h[0],Q(0))
    diff=tuple(a-b for a,b in zip(h,projected,strict=True))
    assert dot(h,h)-dot(projected,projected)==dot(diff,diff)
    assert Q(1,2)*dot(diff,diff)==dot(h,h)-dot(h,mx(K,h))
assert mx(K,mx(J,(Q(0),Q(1))))!=mx(J,mx(K,(Q(0),Q(1))))
assert -2+Q(8,5)+Q(11,5)-Q(7,4)==Q(1,20)
assert -2+Q(8,5)+4*(1+Q(1,5)-Q(11,10))==0
print("PASS 4 pins;",count,"exact interacting continuous multi-sphere Γ/IBP fixtures; 9 noncommuting projector debits; physical exponents")
