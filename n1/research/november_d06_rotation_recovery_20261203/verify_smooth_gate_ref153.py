"""Independent finite checks of the soft-cut center quotient; not a Wilson rate."""
from fractions import Fraction as F
from functools import reduce
from operator import mul
from itertools import product
from random import Random
from hashlib import sha1
from pathlib import Path
import sys
root = Path(sys.argv[1])
for name,h in {
    "center_quotient_covariant_transport.md":"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9",
    "soft_center126.md":"9c1f42ff94315a723d67aa61c525a71352a70ed0",
    "smeared_transmission152.md":"6477cbb79e9d750b019c049837e52a179d270468",
    "smeared_transmission_referee152.md":"ac46579771a295793188ec3d834a920f7d89fb13",
}.items():
    b=(root/name).read_bytes()
    assert sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==h
prod=lambda seq:reduce(mul,seq,F(1))
def eta(c): # C^1 finite stand-in for proof's flat C-infinity step.
    if c<=F(1,32): return F(0)
    if c>=F(1,16): return F(1)
    t=32*c-1
    return t*t*(3-2*t)
def js(c):
    if c<0:return -js(-c)
    if c>=F(1,32):return F(1)
    t=32*c
    return t*(3-t*t)/2
def hop(z,w):return z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]
def inv(z):return z[0],-z[1]
def point(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
R=Random(153773)
V=list(product(range(2),repeat=3))
def sh(v,i):return tuple(x+(1 if j==i else 0) for j,x in enumerate(v))
edges=[(v,i) for v in V for i in range(3) if v[i]==0]
faces=[((edges.index((v,i)),1),(edges.index((sh(v,i),j)),1),(edges.index((sh(v,j),i)),-1),(edges.index((v,j)),-1)) for v in V for i in range(3) for j in range(i+1,3) if not(v[i] or v[j])]
masks=[sum(1<<e for e,_ in face) for face in faces]
from collections import Counter
patterns=Counter(tuple((-1)**((z&m).bit_count()%2) for m in masks) for z in range(1<<len(edges)))
assert len(patterns)==32 and set(patterns.values())=={128}
values=[point(F(i,12)) for i in range(-12,13)]
fixtures=0; transitioned=False; frustrated=False
for sample in range(120):
    E=[R.choice(values) for _ in edges]
    c=[reduce(hop,(E[e] if d==1 else inv(E[e]) for e,d in face),(F(1),F(0)))[0] for face in faces]
    factors=[{s:eta(s*p)*(2+s*p) for s in (-1,1)} for p in c]
    direct=sum(w*prod(f[s] for f,s in zip(factors,pat)) for pat,w in patterns.items())
    right=128*prod(eta(abs(p))*(2+abs(p)) for p in c)*(1+prod(js(p) for p in c))/2
    assert direct==right
    transitioned|=bool(direct and any(0<eta(abs(p))<1 for p in c))
    frustrated|=all(abs(p)>F(1,32) for p in c) and prod(js(p) for p in c)==-1
    fixtures+=1
assert transitioned and frustrated

# Exactly flat SO(3) Klein-valued holonomy with a nontrivial global w2.
# Coordinates 0,1 have wrapping lifts i,j, which anticommute. Their
# commutator -1 is on the (0,1) doubly-wrapping faces, one per parallel plane.
N=8
def b(v,i,j):
    return int((i,j)==(0,1) and v[0]==N-1 and v[1]==N-1)
def move(v,i):
    return tuple((x+(i==k))%N for k,x in enumerate(v))
from itertools import combinations
cube_count=0
for v in product(range(N),repeat=4):
    for axes in combinations(range(4),3):
        parity=0
        for k in axes:
            i,j=[a for a in axes if a!=k]
            parity^=b(v,i,j)^b(move(v,k),i,j)
        assert parity==0
        cube_count+=1
flux=[]
for i,j in combinations(range(4),2):
    parity=0
    for x,y in product(range(N),repeat=2):
        v=[N//2]*4; v[i]=x;v[j]=y
        parity^=b(v,i,j)
        assert all(v[k]==N//2 for k in range(4) if k not in (i,j))
    flux.append(parity)
assert flux==[1,0,0,0,0,0]

# Exact soft-gated covariance formula and bound proportional to omitted weight.
cov_cases=0
for _ in range(100):
    mass=[F(R.randrange(1,30)) for _ in range(7)]
    Z=sum(mass); mass=[m/Z for m in mass]
    x=[F(R.randrange(-7,9)) for _ in mass]; y=[F(R.randrange(-7,9)) for _ in mass]
    av=lambda arr:sum(p*v for p,v in zip(mass,arr))
    x0,y0=av(x),av(y)
    x=[t-x0 for t in x];y=[t-y0 for t in y]
    W=[F(R.randrange(1,8),7) for _ in mass];g=av(W);H=[1-w for w in W]
    raw=av([a*b for a,b in zip(x,y)])
    formula=(raw-av([c*a*b for c,a,b in zip(H,x,y)]))/g-av([a*c for a,c in zip(x,H)])*av([b*c for b,c in zip(y,H)])/g**2
    direct=av([w*a*b for w,a,b in zip(W,x,y)])/g-av([w*a for w,a in zip(W,x)])*av([w*b for w,b in zip(W,y)])/g**2
    assert formula==direct
    cov_cases+=1
assert 4*F(109845,64000)-6==F(2769,3200)
print(f"4 actual hashes; {fixtures} rational 12-link cubes (4096 sign lifts each), smooth transition and cube obstruction observed; {cube_count} closed-cube checks and one nontrivial exterior plane flux on the 8^4 torus; {cov_cases} weighted normalized covariance identities passed")
