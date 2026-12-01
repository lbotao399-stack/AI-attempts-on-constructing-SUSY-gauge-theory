"""Exact finite geometry and probability controls; not the actual continuum ensemble."""
from fractions import Fraction as F
from itertools import product, combinations
from math import prod
def qmul(a,b):
    w,x,y,z=a; W,X,Y,Z=b
    return (w*W-x*X-y*Y-z*Z,w*X+x*W+y*Z-z*Y,w*Y-x*Z+y*W+z*X,w*Z+x*Y-y*X+z*W)
def qi(a):return (a[0],-a[1],-a[2],-a[3])
def qscale(a,s):return tuple(s*x for x in a)
I=(F(1),F(0),F(0),F(0))
Q=[I,(-1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(F(3,5),F(4,5),0,0),(F(1,2),F(1,2),F(1,2),F(1,2))]
geom=0
for v,p,g,h in product(Q,Q,(-1,1),(-1,1)):
    pp=qmul(qscale(I,g),qmul(p,qscale(I,h)))
    q=1-qmul(v,qi(p))[0]; qq=1-qmul(v,qi(pp))[0]
    assert qq==(2-q if g!=h else q)
    geom+=1
# cycle graph, all subset cuts, all boundary disjoint cut pairs
edges=[(0,1),(1,2),(2,3),(3,0)]
def bd(a):return {i for i,(x,y) in enumerate(edges) if bool(a>>x&1)!=bool(a>>y&1)}
parity=0
for a,b in product(range(16),repeat=2):
    assert bd(a^b)==bd(a)^bd(b)
    parity+=1
joint=0
states=list(product((-1,1),repeat=4))
for J in product((-1,0,1),repeat=4):
    q={s:tuple(1-j*s[x]*s[y] for j,(x,y) in zip(J,edges)) for s in states}
    # Boltzmann at exp(beta p)=2, using true score integer
    weights={s:F(2)**sum(j*s[x]*s[y] for j,(x,y) in zip(J,edges)) for s in states}
    Z=sum(weights.values())
    # cuts single 0 and 2: pairwise disjoint boundaries
    for cuts in ((1,),(2,),(1,4),(2,8)):
        boundaries=[bd(a) for a in cuts]
        assert sum(map(len,boundaries))==len(set.union(*boundaries))
        E=[s for s in states if all(sum(q[s][i] for i in b)>=len(b)+1 for b in boundaries)]
        flip=0
        for a in cuts:flip^=a
        for s in E:
            sp=tuple(-v if flip>>i&1 else v for i,v in enumerate(s))
            assert weights[s]<=F(2)**(-2*len(cuts))*weights[sp]
        assert sum(weights[s] for s in E)/Z<=F(2)**(-2*len(cuts))
        joint+=1
# Half-trace endpoint change bound from exact quaternion linear dot.
lips=0
for v,p,g,h,g2 in product(Q,repeat=5):
    a=qmul(v,qmul(h,qmul(qi(p),qi(g))))[0]
    b=qmul(v,qmul(h,qmul(qi(p),qi(g2))))[0]
    d2=sum((x-y)**2 for x,y in zip(g,g2))
    assert (a-b)**2<=d2
    lips+=1
print(f"PASS {geom} center predictor price + {parity} boundary parity + {joint} normalized joint event + {lips} exact quaternion Lipschitz controls")
# All-degree exterior coefficient distortion at two canonical triplets.
def mul(a,b):
    out={}
    for I,v in a.items():
        for J,w in b.items():
            if I&J:continue
            sign=(-1)**sum((J&((1<<i)-1)).bit_count() for i in range(I.bit_length()) if I>>i&1)
            out[I|J]=out.get(I|J,0)+sign*v*w
    return {k:v for k,v in out.items() if v}
def transform(a,g):
    basis=[(0,1,0,0),(0,0,1,0),(0,0,0,1)]
    R=[[qmul(g,qmul(e,qi(g)))[i+1] for e in basis] for i in range(3)]
    assert all(sum(abs(v) for v in row)**2<=3 for row in R)
    vals=[{1<<(i//3*3+j):R[i%3][j] for j in range(3) if R[i%3][j]} for i in range(6)]
    out={}
    for I,v in a.items():
        t={0:v}
        for i in range(6):
            if I>>i&1:t=mul(t,vals[i])
        for k,w in t.items():out[k]=out.get(k,0)+w
    return {k:v for k,v in out.items() if v}
dist=0
for g in Q:
    for k in range(64):
        a={k:F(2),k^63:F(-3,2)}
        b=transform(a,g)
        assert transform(b,qi(g))==a
        na=sum(abs(v) for v in a.values()); nb=sum(abs(v) for v in b.values())
        assert nb**2<=3**6*na**2 and na**2<=3**6*nb**2
        dist+=1
print(f"PASS {dist} exact canonical triplet all-degree relative distortion controls")
