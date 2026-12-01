#!/usr/bin/env python3
"""Exact geometry and finite algebra controls; not full lattice formalization."""
from fractions import Fraction as Q
from itertools import product
import random
rng=random.Random(1730)
# periodic square distance triangle, actual typed share collisions (duplicate sites)
def dist(a,b,n): return sum(min((x-y)%n,(y-x)%n) for x,y in zip(a,b))
cnt=kept=wrap=0
for n in (8,32,61,100,300):
    for _ in range(60):
        B=rng.randrange(2,7); R_s=rng.randrange(B+1); rD=12*B+R_s+4
        shares=[(rng.randrange(n),rng.randrange(n)) for _ in range(rng.randrange(1,6))]
        if rng.randrange(2):shares.append(shares[0])
        for _ in range(50):
            u=(rng.randrange(n),rng.randrange(n))
            d=min(dist(u,s,n) for s in shares)
            off=(rng.randrange(-R_s,R_s+1),rng.randrange(-R_s,R_s+1))
            v=tuple((x+y)%n for x,y in zip(u,off))
            if dist(u,v,n)>R_s:continue
            if d>rD:
                kept+=1
                assert min(dist(v,s,n) for s in shares)>10*B+1
                for j in range(2):
                    for sign in (-1,1):
                        w=list(v);w[j]=(w[j]+sign)%n
                        assert min(dist(w,s,n) for s in shares)>10*B
            if d<=rD:wrap+=1
            if B>=R_s+4:assert rD<=14*B
            cnt+=1
assert kept and wrap
print("exact periodic deterministic shell checks",cnt,"free",kept,"held",wrap)
# all held values can be arbitrary on seed region; intact W support
# enforces free logs + held boundary (not factorwise conditional average).
cnt=0
for _ in range(400):
    held=[-2,-1,0,1,2];free=[-2,-1,0,1,2]
    w={(y,x):Q(rng.randrange(1,10),1) for y,x in product(held,free)}
    # source/product W arbitrary signed coefficient but intact restriction
    v={(y,x):Q(rng.randrange(-6,7),3) if abs(y)<=1 and abs(x)<=1 else Q(0) for y,x in w}
    Z=sum(w.values())
    direct=sum(w[y,x]*v[y,x] for y,x in w)/Z
    conditional=Q(0)
    for y in held:
        zy=sum(w[y,x] for x in free)
        g=abs(y)<=1
        if g:
            conditional+=(zy/Z)*sum(w[y,x]*v[y,x] for x in free if abs(x)<=1)/zy
    assert conditional==direct
    cnt+=1
print("exact same-law deterministic hold/tower compact-support checks",cnt)

# even wedge algebra physical and internal slots; one shared theta.
ONE={0:Q(1)}
def add(*ps):
    out={}
    for p in ps:
        for m,c in p.items():out[m]=out.get(m,Q(0))+c
    return {m:c for m,c in out.items() if c}
def mul(a,b):
    out={}
    for i,c in a.items():
        for j,d in b.items():
            if i&j:continue
            sign=(-1)**sum((j&((1<<k)-1)).bit_count() for k in range(8) if i>>k&1)
            out[i|j]=out.get(i|j,Q(0))+sign*c*d
    return {m:c for m,c in out.items() if c}
def exp(a):
    p=ONE; out=ONE
    for i in range(1,5):
        p=mul(p,a);p={k:v/i for k,v in p.items()}
        out=add(out,p)
    return out
cnt=0
for _ in range(350):
    V={};G={};C={};warm={}
    # first 3 physical tags, 4 internal and one theta=bit7.
    for j in range(12):
        r=rng.randrange(3)
        choices=[m for m in range(1,256) if m>>r&1 and m.bit_count()%2==0]
        m=rng.choice(choices); v={m:Q(rng.randrange(-3,4),7)}
        V=add(V,v)
        if r==0:warm=add(warm,v)
        else:
            C[r]=add(C.get(r,{}),v)
            G=add(G,v)
    cold=ONE
    for r,f in C.items():cold=mul(cold,add(ONE,f))
    assert exp(G)==cold and exp(V)==mul(exp(warm),cold)
    cnt+=1
print("exact warm/cold owner and shared-mark exterior algebra checks",cnt)
cnt=0
for B in range(1,40):
    for rw,rb in product((0,10*B,20*B),(0,40*B,70*B)):
        assert rw+rb+1<=500*B
        for q in [-4,-3,0,3,4]:
            eps=Q(1,5); R=Q(16); a=eps*R*q/16
            assert -R-a/eps<=-R/2 and R-a/eps>=R/2
        cnt+=1
print("exact issued halo and centered cutoff controls",cnt)
