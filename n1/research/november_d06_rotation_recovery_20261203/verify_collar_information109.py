#!/usr/bin/env python3
"""Exact finite regressions for R109, not a test of actual gauge asymptotics."""
from fractions import Fraction as F
from itertools import product
from collections import defaultdict

bits=(0,1)
def bern(x,p):
    return p if x else 1-p
def proj(rows, value, inds):
    num=defaultdict(F); den=defaultdict(F)
    for r,w in rows:
        k=tuple(r[i] for i in inds)
        num[k]+=w*value[r]; den[k]+=w
    return {r:num[tuple(r[i] for i in inds)]/den[tuple(r[i] for i in inds)] for r,w in rows}
def mean(rows, vals):
    return sum(w*vals[r] for r,w in rows)
def dot(rows,x,y):
    return sum(w*x[r]*y[r] for r,w in rows)
def sub(x,y):
    return {r:v-y[r] for r,v in x.items()}

# Positive finite Markov-reference example. X,Y then L(X), B(X,Y), O(Y).
R=[]
for x,y,l,b,o in product(bits,repeat=5):
    w=F(1,2)*bern(y,F(1+2*x,4))*bern(l,F(2+2*x,5))
    w*=bern(b,F(1+x+2*y,5))*bern(o,F(1+2*y,5))
    R.append(((x,y,l,b,o),w))
assert sum(w for _,w in R)==1
x={r:F(r[0]) for r,_ in R}
# For event X=x, actual conditional ratios, including X,Y posterior.
counts=0
for bit in bits:
    v={r:F(r[0]==bit) for r,_ in R}
    q0=proj(R,v,[2]); q1=proj(R,v,[1,2]); q2=proj(R,v,[1,2,3]); q3=proj(R,v,[1,2,3,4])
    for r,w in R:
        assert q3[r]==q2[r]
        assert q3[r]/q0[r]==(q1[r]/q0[r])*(q2[r]/q1[r])
        counts+=2
# L conditional likelihood given X does not know Y, exact I chain ratio.
v={r:F(r[2]) for r,_ in R}
p0=proj(R,v,[0]); p1=proj(R,v,[0,1])
assert p0==p1
for r,_ in R:
    counts+=1

# Positive common collar with two independently updated cells, and a collar-only read.
# Variables S,A,B,W1,W2,W0, and 5 q marks (2 per cell, one in the collar).
rows=[]
for s,a,b,w1,w2,w0 in product(bits,repeat=6):
    w=F(1,2)*bern(a,F(1+2*s,4))*bern(b,F(2+2*s,5))
    w*=bern(w1,F(1+a+s,4))*bern(w2,F(1+b+s,4))*bern(w0,F(1+2*s,4))
    rows.append(((s,a,b,w1,w2,w0),w))
assert sum(w for _,w in rows)==1
f=[]
for g in [lambda s,a,b:a*(2*s-1),lambda s,a,b:2*a+s,lambda s,a,b:b+s,
          lambda s,a,b:(1-b)*(1+2*s),lambda s,a,b:3*s]:
    d={r:F(g(*r[:3])) for r,_ in rows}
    m=mean(rows,d); f.append({r:v-m for r,v in d.items()})
samecell=(0,0,1,1,2)
checks=0
for mask in product(bits,repeat=3):
    idx=[0]+[i+3 for i,m in enumerate(mask) if m]
    g=[proj(rows,v,[0]) for v in f]
    h=[proj(rows,v,idx) for v in f]
    d=[sub(a,b) for a,b in zip(h,g)]
    p=[sub(a,b) for a,b in zip(f,h)]
    for i,j in product(range(5),repeat=2):
        assert dot(rows,f[i],f[j])==dot(rows,g[i],g[j])+dot(rows,d[i],d[j])+dot(rows,p[i],p[j])
        assert dot(rows,g[i],d[j])==dot(rows,g[i],p[j])==dot(rows,d[i],p[j])==0
        if samecell[i]!=samecell[j] or samecell[i]==2:
            assert dot(rows,d[i],d[j])==dot(rows,p[i],p[j])==0
        checks+=1
    for v in product((-1,0,1),repeat=5):
        gv={r:sum(c*x[r] for c,x in zip(v,g)) for r,_ in rows}
        dv={r:sum(c*x[r] for c,x in zip(v,d)) for r,_ in rows}
        pv={r:sum(c*x[r] for c,x in zip(v,p)) for r,_ in rows}
        fv={r:sum(c*x[r] for c,x in zip(v,f)) for r,_ in rows}
        gd,dd,pd,fd=(dot(rows,x,x) for x in (gv,dv,pv,fv))
        assert gd>=0 and dd>=0 and pd>=0 and dd+pd<=fd and fd==gd+dd+pd
        checks+=1

# Adaptive transcript: reveal W1 or W2 according to S, then values choose
# whether to stop, reveal the other cell, or reveal collar-only W0 first.
# This tests transcript-based factorization, not independence of terminal means.
def transcript(r):
    s,a,b,w1,w2,w0=r
    first=3+s
    t=[(first,r[first])]
    if r[first]:
        t.append((7-first,r[7-first]))
    else:
        t.append((5,w0))
        if w0:
            t.append((7-first,r[7-first]))
    return tuple(t)
arows=[(r+(transcript(r),),w) for r,w in rows]
af=[{rr:v[rr[:6]] for rr,_ in arows} for v in f]
ag=[proj(arows,x,[0]) for x in af]
ah=[proj(arows,x,[0,6]) for x in af]
ad=[sub(x,y) for x,y in zip(ah,ag)]
ap=[sub(x,y) for x,y in zip(af,ah)]
for i,j in product(range(5),repeat=2):
    assert dot(arows,af[i],af[j])==dot(arows,ag[i],ag[j])+dot(arows,ad[i],ad[j])+dot(arows,ap[i],ap[j])
    if samecell[i]!=samecell[j] or samecell[i]==2:
        assert dot(arows,ad[i],ad[j])==dot(arows,ap[i],ap[j])==0
    checks+=1
# Direct check of conditional product cell law on each transcript.
za={r:F(r[1]) for r,_ in arows}
zb={r:F(r[2]) for r,_ in arows}
zab={r:za[r]*zb[r] for r,_ in arows}
ma,mb,mab=(proj(arows,v,[0,6]) for v in (za,zb,zab))
for r,_ in arows:
    assert mab[r]==ma[r]*mb[r]
    checks+=1

# Direct exact joint enumeration of sign model (no formula baked in).
# Posterior contains endpoint X1->Y0->J, and noisy adjacent differences L.
chain=0
for n in range(2,7):
    prob=F(1,10*n); s=1-2*prob
    joints=defaultdict(F); moments=defaultdict(F)
    marginal=defaultdict(F); lmom=defaultdict(F)
    signs=(-1,1)
    for x in product(signs,repeat=n):
        for y in signs:
            py=bern(y!=x[0],prob)
            for l in product(signs,repeat=n-1):
                pl=F(1)
                for i,li in enumerate(l):
                    pl*=bern(li!=x[i]*x[i+1],prob)
                for j in signs:
                    w=F(1,2**n)*py*pl*bern(j!=y,prob)
                    joints[l,j]+=w; marginal[l]+=w
                    for i,xi in enumerate(x):
                        moments[l,j,i]+=w*xi; lmom[l,i]+=w*xi
    assert sum(joints.values())==1
    energy=F(0)
    for (l,j),w in joints.items():
        pr=1
        for i in range(n):
            mu=moments[l,j,i]/w
            assert lmom[l,i]==0
            assert mu==s**(i+2)*j*pr
            pr*=l[i] if i<n-1 else 1
            energy+=w*mu**2
            chain+=1
    assert energy==sum(s**(2*i+2) for i in range(1,n+1))>=F(2,5)*n
for n in range(2,129):
    s=1-F(1,5*n)
    assert s**(2*n+2)>=1-F(2*n+2,5*n)>=F(2,5)
    chain+=1
print(f'PASS: {counts} exact conditional chain/Markov ratios; {checks} exact projection/locality/PSD controls; {chain} exact positive-channel countermodel identities.')
