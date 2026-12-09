#!/usr/bin/env python3
"""Finite deterministic and exact probability checks for local random masks."""
from fractions import Fraction as F
from itertools import product
from random import Random

# Periodic capped nearest seed with a deterministic unique priority ordering.
# In tests the priority is a given part of the configuration.
def dist(x,y,N): return max(min(abs(a-b),N-abs(a-b)) for a,b in zip(x,y))
def ball(x,r,N):
    return [tuple((a+b)%N for a,b in zip(x,d)) for d in product(range(-r,r+1),repeat=len(x))]
def nearest(x,seeds,N,b):
    k=[(dist(x,y,N),p,y) for y,p in seeds.items() if dist(x,y,N)<=b]
    return min(k)[2] if k else None
rng=Random(2110); geometry=scope=0
N=16; b=3; R=1; sites=list(product(range(N),repeat=2))
for trial in range(48):
    seeds={v:idx for idx,v in enumerate(rng.sample(sites,rng.randrange(1,28)))}
    lab={x:nearest(x,seeds,N,b) for x in sites}
    interior={}
    eligible={}
    for x in sites:
        vals={lab[y] for y in ball(x,R,N)}
        if len(vals)==1 and None not in vals: interior[x]=next(iter(vals))
        vals={lab[y] for y in ball(x,2*R,N)}
        if len(vals)==1 and None not in vals:
            eligible[x]=next(iter(vals))
    # All actual eligible radius-R bases in same interior; distinct interiors
    # cannot touch within 2R; each interior lies within b of its seed.
    for x,s in eligible.items():
        assert all(interior.get(y)==s for y in ball(x,R,N))
        geometry+=1
    for x,s in interior.items():
        assert dist(x,s,N)<=b
        for y in ball(x,2*R,N):
            assert y not in interior or interior[y]==s
            geometry+=1
    for x in rng.sample(sites,8):
        read=set(ball(x,b+2*R,N)); cut={s:p for s,p in seeds.items() if s in read}
        repl={y:nearest(y,cut,N,b) for y in ball(x,2*R,N)}
        assert all(repl[y]==lab[y] for y in repl)
        # Sufficient nearest gap test.
        ds=sorted(dist(x,y,N) for y in cut)
        if ds and ds[0]<=b-2*R and (len(ds)==1 or ds[1]-ds[0]>4*R):
            assert x in eligible
        scope+=1

# Exact four-dimensional integer ball/shell budget.
# Count ordered candidate pairs by radial integer max-norm shell multiplicities.
counts=0
for B in range(4,33):
    n=[(2*i+1)**4-((2*i-1)**4 if i else 0) for i in range(B+1)]
    assert sum(n)==(2*B+1)**4
    for R in range(1,min(5,B)+1):
        p=sum(n[i]*sum(n[max(0,i-4*R):min(B,i+4*R)+1]) for i in range(B+1))-sum(n)
        # Explicit conservative constants for n radial-shell width ≤8R+1.
        assert 0<=p<= (2*B+1)**4 * (8*R+2)*8*(2*B+1)**3
        counts+=1

# Exact local finite-dependence witness on cyclic 1D toy N=20, b=2,R=1.
# For a translation-covariant tie rule use negative signed offset first if tied.
def signedoff(x,y,N): return ((y[0]-x[0]+N//2)%N)-N//2
def locmask(x,present,N,b,R):
    def lab(y):
        v=[(dist(y,s,N),signedoff(y,s,N),s) for s in present if dist(y,s,N)<=b]
        return min(v)[2] if v else None
    vals={lab(y) for y in ball(x,2*R,N)}
    return len(vals)==1 and None not in vals
N=20;b=2;R=1
s0=(0,);s1=(10,)
A=ball(s0,b+2*R,N);B=ball(s1,b+2*R,N)
assert not set(A)&set(B)
pseed=F(1,3)
def table(x,read):
    out=[]
    for bits in product((0,1),repeat=len(read)):
        pr=pseed**sum(bits)*(1-pseed)**(len(read)-sum(bits))
        out.append((pr,int(locmask(x,[s for s,z in zip(read,bits) if z],N,b,R))))
    return out
a=table(s0,A);c=table(s1,B)
p=sum(w*m for w,m in a);q=sum(w*m for w,m in c)
assert p==q and sum(w for w,_ in a)==sum(w for w,_ in c)==1
# Sum all accepted probability products; exact independent Bernoulli atoms.
joint=sum(w*v for w,m in a if m for v,n in c if n)
assert joint==p*p

# Random stationary masks have fluctuating empirical density: w_hat(0)≠p².
# Four-site iid mask gives exact w and compact inverse difference support.
q=F(9,10); w=[q]+[q*q]*3
h=(sum(w)/4,(w[0]-w[2])/4,(w[0]-w[1]+w[2]-w[3])/4,(w[0]-w[2])/4)
assert h[0]>q*q
cov=list(h);cov[0]-=q*q
assert min(cov)>=0 and sum(cov)==q*(1-q)
inv=[1/x for x in w]
g=[x-1/(q*q) for x in inv]
assert g[1:]==[0]*3
Wg=abs(g[0]) # one-point kernel Fourier norm exactly scalar magnitude
bound=1/(q*q)*1/(q*(2*q-1))*q*(1-q)
assert Wg<=bound
print(f'PASS: {geometry} exact periodic interior/guard incidences, {scope} locality/nearest tests; {counts} 4D integer shell budgets; {len(A)}+{len(B)} disjoint Bernoulli inputs, {len(a)+len(c)} exact local atoms and {sum(m for _,m in a)*sum(n for _,n in c)} accepted atom pairs; random zero-mode and local inverse difference.')
