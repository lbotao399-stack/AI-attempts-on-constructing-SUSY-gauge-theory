"""Exact integer finite controls for the flat selector first-read obstruction."""
from itertools import product
from collections import defaultdict

def shift(x, mu, n):
    y=list(x); y[mu]=(y[mu]+1)%n; return tuple(y)

def path(r,x,n):
    """Positive lexicographic torus route from root r to x."""
    y=r
    for mu in range(len(r)):
        while y[mu]!=x[mu]:
            yield y,mu
            y=shift(y,mu,n)
    assert y==x

def dist(s,n): return min(s,n-s)

tent=kernel=moment=grad=curvature=0
for n in (4,6,8,12):
    a=[n-4*dist(k,n) for k in range(n)]  # four times real a(s)
    assert sum(a)==0
    phi=[0]
    for t in a: phi.append(phi[-1]-t)
    assert phi[0]==phi[-1]
    for s in range(n):
        assert phi[s]-phi[(s+1)%n]==a[s]; tent+=1
        for t in range(n):
            assert abs(a[s]-a[t])<=4*max(dist(s,n),dist(t,n)); tent+=1
    sites=list(product(range(n),repeat=4))
    # K is the numerator with denominator n^4 of the translation average
    # of the root path map dφ, restricted to input/output direction 1.
    K=defaultdict(int)
    origin=(0,0,0,0); target=(1,0,0,0)
    for r in sites:
        for x,mu in path(r,target,n):
            if mu==0: K[x]+=1
        for x,mu in path(r,origin,n):
            if mu==0: K[x]-=1
    for x in sites:
        assert K[x]==(n-1 if x[0]==0 else -1); kernel+=1
    A=sum(K[x]*a[x[0]] for x in sites)
    B=sum(K[x]*a[x[1]] for x in sites)
    D=sum(max(dist(t,n) for t in x)*abs(K[x]) for x in sites)
    assert A==n*n**4 and B==0 and 4*D>=A-B
    moment+=3

# Exact tangent of actual root path selector, arbitrary single-valued edge inputs.
n=4; sites=list(product(range(n),repeat=4)); root=(1,2,3,0)
for seed in range(6):
    phi={x:(sum((i+1)*q*q for i,q in enumerate(x))+seed*sum(x))%17 for x in sites}
    def A(x,mu): return phi[x]-phi[shift(x,mu,n)]
    p={x:-sum(A(y,mu) for y,mu in path(root,x,n)) for x in sites}
    for x in sites:
        for mu in range(4):
            assert p[x]-p[shift(x,mu,n)]==A(x,mu); grad+=1
    def X(x,mu): return (seed+5*mu+sum((i+1)*q for i,q in enumerate(x)))%13-6
    p={x:-sum(X(y,mu) for y,mu in path(root,x,n)) for x in sites}
    def T(x,mu): return p[x]-p[shift(x,mu,n)]
    for x in sites:
        for mu in range(4):
            for nu in range(mu+1,4):
                assert T(x,mu)+T(shift(x,mu,n),nu)-T(shift(x,nu,n),mu)-T(x,nu)==0
                curvature+=1
print(f"PASS {tent} tent + {kernel} exact averaged kernel + {moment} first-moment + {grad} gradient + {curvature} curl = {tent+kernel+moment+grad+curvature}")
