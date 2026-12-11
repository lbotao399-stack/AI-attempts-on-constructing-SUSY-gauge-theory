"""R154 deterministic exact finite checks: genuine nonabelian tetrahedral frame group
(within SU2/SO3), surface graph and orbit algebra. No probability claim for Wilson
is sampled. Run: python3 -I -B verify_interface_frames154.py PINNED_SCOPE."""
from pathlib import Path
from hashlib import sha1
from fractions import Fraction as F
from collections import Counter
from itertools import product
from math import comb
from random import Random
import sys
src=Path(sys.argv[1])
pins={"replica_seam151.md":"c19ba555723f149a20d7c32ae2a0d05fbd909601",
      "patch_exchange153.md":"8e71962031e089760c9cbe64275a8aa2807d431c",
      "patch_exchange_review153.md":"284b3b6498c9e147eec89a25e2430d5f05aca002",
      "adjoint_annuli153.md":"992c4b16b3f5bd741cbf2dfab8d732aa2d8a4a05",
      "adjoint_annuli_review153.md":"15ce39d690785b47743a3183edea4af6ba06d93b",
      "center_quotient_covariant_transport.md":"cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9"}
for name,sha in pins.items():
    data=(src/name).read_bytes()
    assert sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==sha

# Each tuple stores twice a Hurwitz unit quaternion's coordinates.
one=(2,0,0,0)
G=[one,(-2,0,0,0)]
for i in (1,2,3):
    for sign in (-2,2):
        t=[0]*4;t[i]=sign;G.append(tuple(t))
G+=list(product((-1,1),repeat=4))
def mul(a,b):
    s,x,y,z=a;t,u,v,w=b
    h=(s*t-x*u-y*v-z*w,s*u+x*t+y*w-z*v,s*v+y*t+z*u-x*w,s*w+z*t+x*v-y*u)
    assert all(n%2==0 for n in h)
    return tuple(n//2 for n in h)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def prod(*xs):
    ans=one
    for x in xs:ans=mul(ans,x)
    return ans
def centerclass(a):return min(a,tuple(-v for v in a))
assert {mul(x,y) for x,y in product(G,repeat=2)}==set(G)
assert len({centerclass(x) for x in G})==12
assert any(centerclass(mul(a,b))!=centerclass(mul(b,a)) for a,b in product(G,repeat=2))
rng=Random(154)
rand=lambda:rng.choice(G)
single=Counter(abs(v[0]) for v in G)
assert single=={2:2,0:6,1:16}
for _ in range(12):
    bp,ae=rand(),rand()
    proposed=Counter(abs(prod(h,bp,inv(k),inv(ae))[0]) for h,k in product(G,repeat=2))
    assert proposed=={t:len(G)*n for t,n in single.items()}
assert F(single[0],len(G))==F(1,4)
for m in range(1,31):
    assert sum(comb(m,i)*6**i*18**(m-i) for i in range(m+1))==24**m
    assert F(18**m,24**m)==F(3,4)**m

def shift(x,j):return tuple(v+int(i==j) for i,v in enumerate(x))
def axial(x):return [j for j,n in enumerate(x) for _ in range(n)]
def walk(word):
    p=(0,0,0);edges=[]
    for j in word: edges.append((p,j));p=shift(p,j)
    return edges
L=5;vertices=list(product(range(L),repeat=3))
edges=[(x,j) for x in vertices for j in range(3) if x[j]+1<L]
A={e:rand() for e in edges}; B={e:rand() for e in edges}
root=rand()
path=lambda f,x:prod(*(f[e] for e in walk(axial(x))))
Ha={x:prod(inv(path(A,x)),root,path(B,x)) for x in vertices}
counts=Counter()
for x,j in edges:
    y=shift(x,j);ae=A[x,j];be=B[x,j]
    mapped=prod(Ha[x],be,inv(Ha[y]))
    H1=prod(path(A,x),ae,inv(path(A,y)));H2=prod(path(B,x),be,inv(path(B,y)))
    assert centerclass(prod(path(A,x),mapped,inv(path(A,y))))==centerclass(prod(root,H2,inv(root)))
    assert (mapped==ae)==(prod(root,H2,inv(root))==H1)
    # Bubble the appended j past >j coordinates. Each move differs by precisely
    # a true elementary plaquette based at the common prefix, conjugated to root.
    word=axial(x)+[j];k=len(word)-1;delta=one
    while k and word[k-1]>j:
        base=walk(word[:k-1]);start=tuple(word[:k-1].count(i) for i in range(3));i=word[k-1]
        rect=prod(A[start,i],A[shift(start,i),j],inv(A[shift(start,j),i]),inv(A[start,j]))
        prefix=prod(*(A[e] for e in base));delta=prod(delta,prefix,rect,inv(prefix))
        word[k-1],word[k]=word[k],word[k-1];k-=1
    assert word==axial(y) and delta==H1
    s=sum(x[j+1:]);assert s<=2*(L-1);counts[s]+=1
    if s==0:
        assert mapped==ae
        u=rand();assert prod(Ha[x],u,inv(Ha[y]),inv(ae))==prod(Ha[x],u,inv(be),inv(Ha[x]))
assert sum(counts.values())==len(edges) and counts[0]==len(vertices)-1

# Cubical stored edge convention: S has >=one strictly interior endpoint.
# Every transversal flat mixed face has exactly 3 exchanged edges; all
# remaining crossing faces live within the codimension-two ridges.
def inside(x,q):return all(abs(v)<q for v in x)
for q in (2,3,4):
    counts2=Counter()
    reps=[];step=3
    for i in range(4):
        for j in range(i+1,4):
            ki=[k for k in range(4) if k not in (i,j)]
            for a,b in product(range(-q,q),repeat=2):
                for c,d in product(range(-q+1,q),repeat=2):
                    x=[0]*4;x[i],x[j]=a,b;x[ki[0]],x[ki[1]]=c,d;x=tuple(x)
                    y,z=shift(x,i),shift(x,j);yz=shift(y,j)
                    seq=(x,y,yz,z)
                    n=sum(inside(v,q) or inside(seq[(k+1)%4],q) for k,v in enumerate(seq))
                    if n not in (0,4):
                        counts2[n]+=1
                        if i==0 and j==1 and a==q-1 and (b+q-1)%step==0 and (c+q-1)%step==0 and (d+q-1)%step==0 and b<q-1 and b>=-q+1:
                            assert n==3
                            reps.append(set(seq))
    assert counts2[2]==24*(2*q-1)**2
    assert counts2[3]==24*(2*q-2)*(2*q-1)**2
    assert len(set.union(*reps))==4*len(reps)

# Normalized overlap vs binary event bound for raw involution with zeros.
for _ in range(30):
    n=16;perm=[i^1 for i in range(n)]
    d=[rng.randrange(11) for i in range(n)];z=sum(d)
    Aset={i for i in range(n) if rng.randrange(3)!=0}
    ov=F(sum(min(d[i],d[perm[i]]) for i in range(n)),z)
    assert ov<=F(2*sum(d[i] for i in range(n) if i not in Aset)+
                 sum(d[i] for i in Aset if perm[i] in Aset),z)
print("OK: 6 pins; binary tetrahedral frame holonomy laws, 30 binomial supports; 300 nonabelian tree/strip identities and 124 exact tree matches on 125 vertices; cubic flat/ridge/packing counts at 3 sizes; 30 overlap bounds.")
