#!/usr/bin/env python3
"""Exact finite controls for source-site projection, not physical radius admission."""
from fractions import Fraction as Q
from random import Random
rng=Random(208143)
def add(a,b):
    out=a.copy()
    for k,v in b.items():
        out[k]=out.get(k,Q(0))+v
        if not out[k]: del out[k]
    return out
def sc(c,a): return {k:c*v for k,v in a.items() if c*v}
def sign(i,j):
    z=0
    while i:
        t=i&-i; z+=(j&(t-1)).bit_count(); i-=t
    return -1 if z&1 else 1
def mul(a,b):
    out={}
    for i,x in a.items():
      for j,y in b.items():
        if i&j: continue
        k=i|j; out[k]=out.get(k,Q(0))+sign(i,j)*x*y
    return {k:v for k,v in out.items() if v}
def factor(a,b,c):
    # ordered generator product c η_a ζ_b etc
    i,j=1<<a,1<<b
    return {i|j:c*sign(i,j)}
def exp_factors(atoms):
    out={0:Q(1)}
    for z in atoms: out=add(out,mul(out,z))
    return out
def proj(P,n): # exact SO3 Haar on one complete adjoint triplet, ext^0/ext^3 invariant only
    return {k:v for k,v in P.items() if all(((k>>(3*i))&7) in (0,7) for i in range(n))}
def log_poly(P,n):
    t=P.copy(); assert t.pop(0)==1
    s={}; x={0:Q(1)}
    for j in range(1,n+1):
        x=mul(x,t); s=add(s,sc(Q((-1)**(j+1),j),x))
    assert not mul(x,t) # every nonconstant projected term activates at least one full triplet
    return s
count=0
for n in range(2,6):
    # select only z variables that appear in target, preserving whole η orbits
    ea=[i%2 for i in range(n-1)]
    selected=[]
    for i in range(n):
        incident=([ea[i-1]] if i else [])+([ea[i]] if i<n-1 else [])
        selected.extend((i,a) for a in range(3) if a not in incident)
    assert len(selected)==n+2 and (0,1) in selected
    z_idx={p:3*n+j for j,p in enumerate(selected)}; target=(1<<(4*n+2))-1
    for rep in range(4):
        d=Q(rng.choice([1,2,3]),rng.choice([5,7])); b=Q(rng.randrange(2,7)); alpha=Q(rng.choice([-2,-1,1,2]),11)
        ref=[]; chosen=[]; marker=factor(1,z_idx[0,1],alpha)
        for i in range(n-1):
          for a in range(3):
            w=factor(3*i+a,3*(i+1)+a,d); ref.append(w)
            if a==ea[i]: chosen.append(w)
        for i,a in selected:
            if (i,a)==(0,1): continue
            w=factor(3*i+a,z_idx[i,a],b); ref.append(w); chosen.append(w)
        chosen.append(marker)
        forced={0:Q(1)}
        for w in chosen: forced=mul(forced,w)
        assert len(forced)==1 and abs(forced[target])==abs(alpha)*b**(n+1)*d**(n-1)
        P=proj(exp_factors(ref+[marker]),n); P0=proj(exp_factors(ref),n)
        L=add(log_poly(P,n),sc(-1,log_poly(P0,n)))
        assert P[target]==forced[target] and L[target]==forced[target]
        assert target not in P0
        # No proper-site factor partition contributes target in higher log powers.
        xp=P.copy(); xp.pop(0); powr=xp
        for j in range(2,n+1):
            powr=mul(powr,xp); assert target not in powr
        # Removing any chosen connecting edge makes target impossible even before projection.
        for e in chosen[:n-1]:
            assert target not in exp_factors([w for w in ref+[marker] if w is not e])
        count+=1
# gate identity and θ extraction, exact rational
for _ in range(1200):
    g=Q(rng.randint(0,100),100); k1=Q(rng.randint(1,20),10); k2=Q(rng.randint(1,20),10)
    good=(k1+k2)*g<1
    twogate=k1*g<1 and k2*g/(1-k1*g)<1
    assert good==twogate
    w=Q(rng.randint(1,20),20); b=Q(rng.randint(0,100),100)/w; a=(1-w*b)/2
    assert a+w*b<=1 and b<=1/w
# Exact connected chain magnitude dominates a fixed small residual in a finite numeric schedule
# with n = B/10, B~log²β. Use β=2^k, b=k (same subpower rate).
for k in [32,64,128,256]:
    n=k*k//10; alpha=Q(1,2**(2*k)); d=Q(1,4); b=Q(k)
    assert alpha*b**(n+1)*d**(n-1)>1
print(f'PASS {count} exact signed Haar chain relative-log witnesses + edge-removal controls; 1200 exact joint tree/mark controls; 4 growth controls')
