"""Exact algebra and actual periodic central-flag tests for full-cover packet."""
from fractions import Fraction as F
from itertools import product,combinations
from math import factorial

def sign(a,b):return (-1)**sum((a>>i&1)*(b&((1<<i)-1)).bit_count() for i in range(a.bit_length()))
def mul(a,b,positive=False):
    o={}
    for i,x in a.items():
        for j,y in b.items():
            if not i&j:o[i|j]=o.get(i|j,F(0))+x*y*(1 if positive else sign(i,j))
    return {k:v for k,v in o.items() if v}
def exp(a,d,positive=False):
    out={0:F(1)};cur={0:F(1)}
    for k in range(1,d+1):
        cur={i:x/k for i,x in mul(cur,a,positive).items()}
        for i,x in cur.items():out[i]=out.get(i,F(0))+x
    return {i:x for i,x in out.items() if x}
def norm(p):return sum(abs(x) for x in p.values())
def top(p,internal):return {i^internal:v for i,v in p.items() if i&internal==internal}
n_raw=n_avg=n_fee=0
for c,d,e in product([F(-2),F(-1,3),F(1,2),F(3)],repeat=3):
    # odd internal 0,1,2,3, source 4,5; even local atoms overlap/shared source.
    atoms=[{3:c,17:d},{12:e,36:c},{48:d,10:e}]
    major=[{i:abs(v) for i,v in a.items()} for a in atoms]
    p={0:F(1)};q={0:F(1)};summ={}
    upper=F(1)
    for a,b in zip(atoms,major):
        p=mul(p,exp(a,6));q=mul(q,exp(b,6,True),True)
        dcount=(sum([]) if not a else 0) # literal union cardinal below
        u=0
        for k in a:u|=k
        dcount=u.bit_count()
        upper*=(1+norm(b))**dcount
        for k,v in a.items():summ[k]=summ.get(k,F(0))+v
    assert p==exp(summ,6)
    assert all(abs(v)<=q.get(i,F(0)) for i,v in p.items())
    assert norm(top(p,15))<=norm(q)<=upper
    n_raw+=1
    # Pure-gauge positive average preserves coefficientwise envelope even signed body.
    p0=top(p,15); p1={i:-v for i,v in p0.items()}
    for w in [F(0),F(1,4),F(2,3),F(1)]:
        r={i:w*v+(1-w)*p1[i] for i,v in p0.items()}
        assert all(abs(v)<=abs(p0[i]) for i,v in r.items())
        n_avg+=1
for N,shares,v,c in product(range(1,7),range(1,7),range(1,5),range(4)):
    if N<=shares*v:
        assert c*N<=c*v*shares
        # exact integer-base analogue of exp-spend multiplication
        assert F(3)**(-5*shares)*F(3)**(c*v*shares)==F(3)**((c*v-5)*shares)
        n_fee+=1
# Actual SU2 central configuration on 4D periodic even torus: temporal links
# (-1)^(x1), all other links +I. Every (axis0,axis1) face is -I.
n=4;sites=list(product(range(n),repeat=4))
def step(x,i):
    y=list(x);y[i]=(y[i]+1)%n;return tuple(y)
def link(x,i):return (-1)**x[1] if i==0 else 1
def face(x,i,j):return link(x,i)*link(step(x,i),j)*link(step(x,j),i)*link(x,j)
def verts(x,i,j):return {x,step(x,i),step(x,j),step(step(x,i),j)}
flags=set()
for x in sites:
    for i,j in combinations(range(4),2):
        if face(x,i,j)==-1:flags|=verts(x,i,j)
assert flags==set(sites)
def dist(x,y):return max(min((a-b)%n,(b-a)%n) for a,b in zip(x,y))
def skin(x,r):return {y for y in sites if dist(x,y)<=r}
# Flag subsets with a small-hole net, actual flag fixture and abstract deleted
# sites for geometry implication test only (not claim they are realized).
n_geom=0
for Fset in [flags,{x for x in sites if x[0]%2==0},{x for x in sites if all(v%2==0 for v in x)}]:
    for r in [1,2]:
        skins={x:skin(x,r) for x in Fset}
        if set().union(*(skin(x,r-1) for x in Fset))!=set(sites):continue
        live={next(iter(Fset))}
        while True:
            nex=live|{x for x in Fset if any(skins[x]&skins[y] for y in live)}
            if nex==live:break
            live=nex
        assert live==Fset and set().union(*skins.values())==set(sites)
        assert len(sites)<=len(Fset)*(2*r+1)**4
        assert all(any(y in s for s in skins.values()) for y in sites)
        n_geom+=1
print("PASS raw shared Grassmann",n_raw,"positive conditional envelope",n_avg,"spend",n_fee,
      "actual all-flag sites",len(flags),"net geometry",n_geom)
