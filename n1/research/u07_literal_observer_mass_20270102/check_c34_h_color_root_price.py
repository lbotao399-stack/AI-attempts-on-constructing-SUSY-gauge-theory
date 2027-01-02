"""Exact literal H paths, positive face anchor inverse, invariant colors and root weights."""
from itertools import product, permutations, combinations
from fractions import Fraction as F
from collections import Counter
H=list(product(permutations(range(4)),product((False,True),repeat=4)))
planes=list(combinations(range(4),2))
def add(x,step,n):
    i,s=step; y=list(x); y[i]=(y[i]+s)%n; return tuple(y)
def end(x,path,n):
    for e in path:x=add(x,e,n)
    return x
def posface(p):
    i,j=p; return ((i,1),(j,1),(i,-1),(j,-1))
def rev(path):return tuple((i,-s) for i,s in path[::-1])
def hm(h,path):
    p,s=h; return tuple((p[i],v*(1 if s[i] else -1)) for i,v in path)
def hx(h,x,n):
    p,s=h; y=[0]*4
    for i in range(4):y[p[i]]=x[i]*(1 if s[i] else -1)%n
    return tuple(y)
def face_h(h,p):
    pi,s=h; i,j=p
    k=(0 if s[j] else 3) if s[i] else (1 if s[j] else 2)
    path=hm(h,posface(p)); pp=tuple(sorted((pi[i],pi[j])))
    positive=(pi[i]<pi[j]) if s[i]==s[j] else (pi[j]<pi[i])
    assert path[k:]+path[:k]==(posface(pp) if positive else rev(posface(pp)))
    return pp,path[:k],(1 if positive else -1)
count=0
for h in H:
    for p in planes:
        pp,prefix,sign=face_h(h,p)
        for n in (1,2,3):
            # Fixed H, all translated anchors form a bijection of the actual torus.
            xs=list(product(range(n),repeat=4))
            ys={end(hx(h,x,n),prefix,n) for x in xs}
            assert len(ys)==len(xs)
            count+=len(xs)
# Actual deterministic C3 and C4 finite numbered covers, not fitted samples.
# We choose all relative records in a small exact test roster, with their
# translated roots and true H path lengths. The original cap pins argument0.
def path(z):return tuple((i,1 if v>0 else -1) for i,v in enumerate(z) for _ in range(abs(v)))
for d in (3,4):
    n=2; orig=Counter(); transformed=Counter(); base=F(3,2)
    # each input key has d−1 lifted relative vectors and last zero,
    # distinct keys retained even when period aliases the endpoint.
    for q in range(4):
        zs=[(q-j,j-q,0,0) for j in range(d-1)]+[(0,0,0,0)]
        ps=[planes[(j+q)%len(planes)] for j in range(d)]
        paths=list(map(path,zs)); ell=2*sum(map(len,paths))+4*d
        weight=F(q+1,7); old=weight*base**ell
        for root in product(range(n),repeat=4):
            face0=(end(root,paths[0],n),ps[0]); orig[face0]+=old
            for h in H:
                ppref=[face_h(h,p) for p in ps]
                new=[hm(h,paths[j])+ppref[j][1] for j in range(d)]
                ellp=2*sum(map(len,new))+4*d
                assert ell<=ellp<=ell+6*d
                newface0=(end(hx(h,root,n),new[0],n),ppref[0][0])
                transformed[newface0]+=weight*base**ellp/len(H)
    assert max(transformed.values())<=base**(6*d)*max(orig.values())
# Color tensor exact finite contraction; Cauchy/Hadamard squared.
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def eps(c):
    return 0 if len(set(c))<3 else (-1)**sum(c[i]>c[j] for i in range(3) for j in range(i+1,3))
V=[(1,2,3),(-2,0,1),(0,0,0),(1,-1,1),(-1,-2,3)]
for vv in product(V,repeat=3):
    s=sum(eps(c)*vv[0][c[0]]*vv[1][c[1]]*vv[2][c[2]] for c in product(range(3),repeat=3))
    assert s*s<=dot(vv[0],vv[0])*dot(vv[1],vv[1])*dot(vv[2],vv[2])
for vv in product(V,repeat=4):
    for i,j,k,l in ((0,1,2,3),(0,2,1,3),(0,3,1,2)):
        s=sum(vv[0][c[0]]*vv[1][c[1]]*vv[2][c[2]]*vv[3][c[3]] for c in product(range(3),repeat=4) if c[i]==c[j] and c[k]==c[l])
        assert s==dot(vv[i],vv[j])*dot(vv[k],vv[l])
        assert s*s<=dot(vv[0],vv[0])*dot(vv[1],vv[1])*dot(vv[2],vv[2])*dot(vv[3],vv[3])
print(f'PASS: {len(H)} channels, {count} periodic face-anchor assignments; exact C3/C4 weighted anchored H transfer; {len(V)**3} epsilon and {3*len(V)**4} pair contractions.')
