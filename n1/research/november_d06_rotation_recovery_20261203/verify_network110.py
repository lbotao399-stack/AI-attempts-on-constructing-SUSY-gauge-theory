"""R110 independent exact discrete checks. No sampling; S3 is not SU2."""
from itertools import permutations,product,combinations
from math import prod
from fractions import Fraction as F
from collections import deque,Counter

P=list(permutations(range(3))); GR=range(6)
M=[[P.index(tuple(x[y[i]] for i in range(3))) for y in P] for x in P]
I=[r.index(0) for r in M]
Q=1024
C=(-5,-3,-1,1,3,5)
def oriented(e,z,s):
    # asymmetric noncentral perturbations + different noncommuting translates
    return C[M[M[(2*e+1+s)%6][z]][(3*e+4*s)%6]]
def evalgraph(edges,T,h,terms=False,state=0):
    V=sorted({v for e in edges for v in e}); free=sorted(set(V)-T)
    m=len(edges); den=6**len(free); masks=range(1<<m)
    sums=[0]*(1<<m); Z=0
    for fr in product(GR,repeat=len(free)):
        g={v:0 for v in V};g.update(zip(free,fr))
        a=[oriented(i,M[M[g[u]][h[i]]][I[g[v]]],state) for i,(u,v) in enumerate(edges)]
        Z+=prod(Q+t for t in a)
        if terms:
            coeff=[1]
            for t in a: coeff.extend([t*y for y in coeff])
            for k,z in enumerate(coeff):sums[k]+=z
    if terms:
        assert Z==sum(sums[k]*Q**(m-k.bit_count()) for k in masks)
        upper=F(0)
        for k in masks:
            deg=Counter(v for i,e in enumerate(edges) if (k>>i)&1 for v in e)
            if any(deg[v]==1 for v in free): assert sums[k]==0
            elif k: upper+=F(5,Q)**k.bit_count()
        assert abs(F(Z,den*Q**m)-1)<=upper
    return F(Z,den*Q**m)

cases=[
    ([(0,1),(1,2),(1,3)],{0}), # one-pin degree-3 tree
    ([(0,1),(1,0)],set()),    # multicycle length 2
    ([(0,1),(1,2)],{0,2}),   # two pins
    ([(0,0)],set()),           # one free gauged loop
    (list(combinations(range(4),2)),{0}), # trivalent complete graph
]
n=0
for edges,T in cases:
    labels=product(GR,repeat=len(edges)) if len(edges)<4 else [(0,1,2,3,4,5),(5,4,3,2,1,0)]
    nontrivial=False
    for h in labels:
        Z=evalgraph(edges,T,h,True);nontrivial|=Z!=1;n+=1
    assert nontrivial==(edges!=cases[0][0])
# Mixture of orbit laws: signed vacuum + independent sign-indefinite numerator,
# with genuine signed normalization. 3 parallel pipes impose g=2, not 3.
E=[(0,1),(0,1),(1,0)]; eps=F(5,Q); delta=3*eps**2+eps**3
for h in product(GR,repeat=3):
    a,b=[evalgraph(E,{0},h,state=s) for s in (0,1)]
    assert abs(a-1)<=delta and abs(b-1)<=delta
    ps=(13*a-b)/14; ns=(13*2*a-4*b)/14
    assert ps>=F(1,2) and abs(ns/ps-F(22,12))<=6*4*delta
print('S3 branch-frame fixtures',n,'raw scores',6**3)
# Actual combinatorial 4-regular Cayley graph and 4D subdivision checking
def mat(x,y,q):
    a,b,c,d=x;e,f,g,h=y
    return ((a*e+b*g)%q,(a*f+b*h)%q,(c*e+d*g)%q,(c*f+d*h)%q)
def cayley(q):
    gens=[(1,3,0,1),(1,-3,0,1),(1,0,3,1),(1,0,-3,1)]
    e=(1,0,0,1); names={e:0}; vv=[e];edges=[]
    for x in vv:
        for j,y in enumerate(gens):
            z=mat(x,y,q)
            if z not in names:names[z]=len(vv);vv.append(z)
            if not j%2:edges.append((names[x],names[z],j,j+1))
    return vv,edges
ports=[(1,0),(-1,0),(0,1),(0,-1)]
rim=[(i,-2) for i in range(-2,2)]+[(2,i) for i in range(-2,2)]+[(i,2) for i in range(2,-2,-1)]+[(-2,i) for i in range(2,-2,-1)]
def route(a,b,j,k,w):
    x,X=10*a,10*b;u,v=ports[j];U,V=ports[k]
    p=[(x,0,0,0)]+[(x,u,v,i) for i in range(w+1)]
    i=rim.index((2*u,2*v))
    while True:
        p.append((x,*rim[i],w))
        if rim[i]==(2*U,2*V):break
        i=(i+1)%len(rim)
    step=1 if X>x else -1
    p.extend((y,2*U,2*V,w) for y in range(x+step,X+step,step))
    p.extend((X,U,V,i) for i in range(w,-1,-1))
    p.append((X,0,0,0))
    return p
for mod in [4,5]:
    vv,edges=cayley(mod);V=len(vv); n=len(edges)
    assert all(a!=b for a,b,_,_ in edges)
    assert len({tuple(sorted((a,b))) for a,b,_,_ in edges})==n
    assert Counter(x for a,b,_,_ in edges for x in (a,b))=={i:4 for i in range(V)}
    occupied={(10*i,0,0,0) for i in range(V)}
    for i,(a,b,j,k) in enumerate(edges):
        w=4+i; p=route(a,b,j,k,w)
        assert len(set(p))==len(p) and not occupied.intersection(p[1:-1])
        assert len(p)-1>=2*w and len(p)-1<=2*w+10*V+22
        assert all(sum(abs(s-t) for s,t in zip(u,v))==1 for u,v in zip(p,p[1:]))
        occupied.update(p[1:-1])
    print('modulus, vertices, edges, distinct embedded lattice sites:',mod,V,n,len(occupied))
