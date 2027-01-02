"""Exact quaternion group/periodic footprint tests of the regional algebra.
The toy clip changes only off the designated plateau; this is not a
numerical test of original frame/predictor good-stencil estimates.
"""
from itertools import product
from random import Random
r=Random(20270102)
Q=[tuple(s if i==j else 0 for i in range(4)) for j in range(4) for s in (-1,1)]
one=(1,0,0,0)
def mul(a,b):
    w,x,y,z=a; t,p,q,v=b
    return (w*t-x*p-y*q-z*v,w*p+x*t+y*v-z*q,w*q-x*v+y*t+z*p,w*v+x*q-y*p+z*t)
def inv(a):return (a[0],-a[1],-a[2],-a[3])
def frame(g,U,e):
    x,j=e; return mul(mul(g[x],U[e]),inv(g[step(x,j,1)]))
N=6; L=3
vs=list(product(range(N),repeat=2)); links=[(x,j) for x in vs for j in range(2)]
def step(x,j,sgn):
    y=list(x); y[j]=(y[j]+sgn)%N; return tuple(y)
def route(x):
    # actual fixed within-cell center tree, including backward stored edges.
    root=tuple((v//L)*L+1 for v in x); p=[]; z=root
    for j in range(2):
        while z[j]!=x[j]:
            s=1 if z[j]<x[j] else -1
            zz=step(z,j,s); p.append(((z if s==1 else zz,j),s));z=zz
    return p
routes={x:route(x) for x in vs}
def undo(U,x):
    a=one
    for e,s in routes[x]:a=mul(a,U[e] if s==1 else inv(U[e]))
    return inv(a)
def plaquette(x):
    return [(x,0,1),(step(x,0,1),1,1),(step(x,1,1),0,-1),(x,1,-1)]
def val(U,p):
    a=one
    for x,j,s in p:
        b=U[x,j];a=mul(a,b if s==1 else inv(b))
    return a
cases=0; hybr=0
for _ in range(180):
    U={e:r.choice(Q) for e in links}
    S=set(r.sample(links,r.randrange(1,9)))
    V={e:r.choice(Q) if e in S else U[e] for e in links}
    gU={x:undo(U,x) for x in vs}; gV={x:undo(V,x) for x in vs}
    GU={x:inv(gU[x]) for x in vs}; GV={x:inv(gV[x]) for x in vs}
    bad=set(r.sample(links,r.randrange(0,8)))
    # Only algebra is tested. A weak/plateau link is left unchanged.
    def clip(e,z):return r.choice(Q) if e in bad else z
    F={e:mul(mul(gU[e[0]],clip(e,frame(GV,V,e))),inv(gU[step(*e,1)])) for e in links}
    A=set()
    for e in links:
        x,j=e;y=step(x,j,1); C={e}|{k for k,s in routes[x]}|{k for k,s in routes[y]}
        if C&S or e in bad:A.add(e)
        else:
            assert F[e]==V[e];cases+=1
    # Full actual plaquette adjacency joins all possible changed links.
    groups=[{e} for e in A]
    for x in vs:
        P={(y,j) for y,j,s in plaquette(x)}&A
        touching=[g for g in groups if g&P]
        if touching:
            groups=[g for g in groups if not g&P]+[set.union(*touching)]
    H=dict(F)
    for G in groups+[set()]:
        for e in G:H[e]=V[e]
        for x in vs:
            p=plaquette(x);assert val(H,p) in (val(F,p),val(V,p));hybr+=1
    assert H==V
print("PASS exact group unchanged links",cases,"actual periodic regional hybrid plaquettes",hybr)
