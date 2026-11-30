#!/usr/bin/env python3
"""Exact rational finite controls, not a numerical physical admission test."""
from fractions import Fraction as Q
from math import factorial
import random
rng=random.Random(143208)
# Exterior labels: physical generators ordered first, λ1,λ2 last.
NPH=4; NV=6; FT=(1<<4)|(1<<5)
def ga(x): return {} if x==0 else {0:Q(x)}
def gen(i): return {1<<i:Q(1)}
def add(a,b):
    out=a.copy()
    for k,v in b.items():
        out[k]=out.get(k,Q(0))+v
        if not out[k]: del out[k]
    return out
def sc(c,a): return {k:c*v for k,v in a.items() if c*v}
def mul(a,b):
    out={}
    for i,x in a.items():
      for j,y in b.items():
        if i&j: continue
        parity=sum((j&((1<<k)-1)).bit_count() for k in range(NV) if (i>>k)&1)&1
        v=x*y*(-1 if parity else 1); k=i|j
        out[k]=out.get(k,Q(0))+v
    return {k:v for k,v in out.items() if v}
def ep(a):
    assert 0 not in a
    out=term=ga(1)
    for k in range(1,NV+1):
        term=sc(Q(1,k),mul(term,a)); out=add(out,term)
    return out
def p_sc(c,a): return {k:sc(c,v) for k,v in a.items() if v and c}
def p_add(a,b):
    out=a.copy()
    for k,v in b.items():
        out[k]=add(out.get(k,{}),v)
        if not out[k]: del out[k]
    return out
def p_mul(a,b):
    out={}
    for i,x in a.items():
      for j,y in b.items():
        k=tuple(a+b for a,b in zip(i,j)); out[k]=add(out.get(k,{}),mul(x,y))
    return {k:v for k,v in out.items() if v}
def poly(a): return {(0,0):a} if a else {}
def p_ep(a):
    out=term=poly(ga(1))
    for k in range(1,NV+1):
        term=p_sc(Q(1,k),p_mul(term,a)); out=p_add(out,term)
    return out
def moment(n,var):
    if n%2: return Q(0)
    return Q(factorial(n),2**(n//2)*factorial(n//2))*var**(n//2)
def gauss(p,vs):
    out={}
    for (a,b),v in p.items(): out=add(out,sc(moment(a,vs[0])*moment(b,vs[1]),v))
    return out
def berezin(p,a): # normalizes by body of exp(-a λ1λ2)
    return {k^FT:-v/a for k,v in p.items() if k&FT==FT}
def shifted(p,ds):
    coords=[{(1,0):ga(1),(0,0):ds[0]}, {(0,1):ga(1),(0,0):ds[1]}]
    out={}
    for (a,b),v in p.items():
        term=poly(v)
        # increments even, commute even if v odd
        for i,k in enumerate([a,b]):
            for _ in range(k): term=p_mul(term,coords[i])
        out=p_add(out,term)
    return out
def ranlin():
    return {1<<i:Q(x) for i in range(NPH) if (x:=rng.randint(-2,2))}
def ranmon():
    return {rng.randrange(1<<NV):Q(rng.randint(-3,3))}
lams=[gen(4),gen(5)]
for q in range(200):
    a=Q(rng.choice([-3,-2,-1,1,2,3])); vs=[Q(rng.randint(1,4),rng.randint(1,3)) for _ in range(2)]
    js=[ranlin(),ranlin()]; ls=[[ranlin(),ranlin()] for _ in range(2)]
    leading=add(sc(-a,mul(*lams)),add(mul(lams[0],js[0]),mul(lams[1],js[1])))
    ks=[add(mul(lams[0],l[0]),mul(lams[1],l[1])) for l in ls]
    ds=[sc(c,k) for c,k in zip(vs,ks)]
    D12={}; kck={}
    for c,l,k in zip(vs,ls,ks):
        D12=add(D12,sc(c,mul(l[0],l[1]))); kck=add(kck,sc(c/2,mul(k,k)))
    assert kck==sc(-1,mul(mul(*lams),D12)), ('D sign',q)
    U={(rng.randrange(4),rng.randrange(4)):ranmon() for _ in range(7)}
    U=p_add(U,poly(ga(1)))
    direct=berezin(gauss(p_mul(p_ep(p_add(poly(leading),{(1,0):ks[0],(0,1):ks[1]})),U),vs),a)
    shifted_result=berezin(mul(ep(add(leading,kck)),gauss(shifted(U,ds),vs)),a)
    assert direct==shifted_result,(q,direct,shifted_result)
    # Independent sign control: no mixed scalar source, λ1 expectation first source degree.
    mp=berezin(mul(ep(leading),lams[0]),a)
    assert {m:v for m,v in mp.items() if m.bit_count()==1}==sc(-1/a,js[1]) # +A^-1 j column
    # Explicit opposite sign must differ for a nonzero source.
    if js[1]: assert {m:v for m,v in mp.items() if m.bit_count()==1}!=sc(1/a,js[1])
for _ in range(1000):
    p,p0,d,d0=[Q(rng.randint(-20,20),rng.randint(1,20)) for j in range(4)]
    if p0 and p0+d0:
        q=p/p0; assert (p+d)/(p0+d0)-q==(d-q*d0)/(p0+d0)
    x=Q(rng.randint(0,500),1000); assert x**3/(1-x)<=2*x**3
for n in range(1,25):
    for i in range(1,20):
        d=Q(i,200*n); assert (1-2*d)**(-n)<=2
print('PASS 200 exact mixed scalar/exterior polynomial shifts and mean signs; 1000 ratio/cubic controls; 456 multivariate shift bounds')
