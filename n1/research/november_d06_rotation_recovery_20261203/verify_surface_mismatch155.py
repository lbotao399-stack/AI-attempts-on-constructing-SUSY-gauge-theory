"""Finite exact tests of use of relative SU(2) frames, 6-to-1 staple
replacement at a flat cut, and the radial affinity degeneracy. Analytic
probability bounds and continuum quantifiers are not a numerical fit."""
from fractions import Fraction as F
from itertools import product
import hashlib
from functools import lru_cache, reduce
one=(F(1),F(0),F(0),F(0))
def mul(q,r):
    a,b,c,d=q;e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):
    a,b,c,d=q
    return a,-b,-c,-d
def prod(qs):
    return reduce(mul,qs,one)
@lru_cache(None)
def unit(tag):
    k=hashlib.blake2s(repr(tag).encode()).digest()
    x=[F(k[i]%17-8,11) for i in range(3)]
    n=sum(z*z for z in x)
    q=tuple([(1-n)/(1+n)]+[2*z/(1+n) for z in x])
    assert mul(q,inv(q))==one
    return q
def shift(x,ax,sgn=1):
    return tuple(z+(sgn if i==ax else 0) for i,z in enumerate(x))
def fixed_edge(k,x,ax):return unit(('bond',k,x,ax))
def h(x):return unit(('relative',x))
def switched(x,y): return min(x[0],y[0])<0
def mixed_edge(k,x,ax):
    y=shift(x,ax)
    if not switched(x,y):return fixed_edge(k,x,ax)
    g,hg=h(x),h(y)
    if k==1:g,hg=inv(g),inv(hg)
    return prod([g,fixed_edge(1-k,x,ax),inv(hg)])
def edge(field,k,x,ax,sgn):
    return field(k,x,ax) if sgn==1 else inv(field(k,shift(x,ax,-1),ax))
def staple(field,k,x,ax,sgn):
    pl=shift(x,ax,sgn)
    y=shift(x,1)
    return prod([edge(field,k,x,ax,sgn),field(k,pl,1),edge(field,k,shift(y,ax,sgn),ax,-sgn)])
for shift2,shift3 in product(range(-1,2),repeat=2):
    x=(-1,0,shift2,shift3);y=shift(x,1)
    for k in (0,1):
        # pulled back copy 1-k's pivots to ORIGINAL copy k coordinates
        gx=(inv(h(x)) if 1-k else h(x));gy=(inv(h(y)) if 1-k else h(y))
        for ax in (0,2,3):
            for sgn in (-1,1):
                d=staple(fixed_edge,k,x,ax,sgn)
                dnew=prod([inv(gx),staple(mixed_edge,1-k,x,ax,sgn),gy])
                if (ax,sgn)!=(0,1):
                    assert dnew==d
                else:
                    X,Y=shift(x,0),shift(y,0)
                    G= h(X) if k==0 else inv(h(X))
                    H= h(Y) if k==0 else inv(h(Y))
                    alt=prod([G,fixed_edge(1-k,X,1),inv(H)])
                    e=fixed_edge(k,X,1)
                    assert prod([dnew,inv(d)])[0]==prod([alt,inv(e)])[0]
                    assert dnew==prod([fixed_edge(k,x,0),alt,inv(fixed_edge(k,y,0))])
                assert prod([inv(fixed_edge(k,x,1)),dnew])[0] == prod([
                    inv(mixed_edge(1-k,x,1)),staple(mixed_edge,1-k,x,ax,sgn)])[0]
# Numerical elementary integral testing the strong mode's purely radial gap
# antipodal: v=6e0, w=4e0 and t=5, angular Jensen loss identically zero.
from math import log,exp,sqrt,pi
def scaledZ(B):
    # exp(-B) B^(3/2) Z(B), harmless endpoints, 30 cutoff in Gaussian r
    M=2400;h= min(2*sqrt(B),30)/M
    def f(i):
        u=i*h
        return u*u*exp(-u*u/2)*sqrt(max(0,1-u*u/(4*B))) if i else 0
    return (2/pi)*h/3*(f(0)+f(M)+sum((4 if i%2 else 2)*f(i) for i in range(1,M)))
def logZ(a):
    return a-1.5*log(a)+log(scaledZ(a))
c=1.0
for beta in (32,64,128,256):
    logr=logZ(5*beta)-(logZ(6*beta)+logZ(4*beta))/2
    assert logr < -.02 and abs(logr-.75*log(24/25))<.001
    # small root angle beta^-1/2 at native S=5d, including unchanged limit and physical tilt scale
    d1=1-.5/beta
    r,s,t=6,sqrt(26+10*d1),sqrt((5.5+.5*d1)**2+.25*(1-d1*d1))
    small=logZ(t*beta)-(logZ(r*beta)+logZ(s*beta))/2
    assert small<-.01
print("PASS: exact quaternion stars 9 placements x 2 replicas x 6 plaquettes; 1 replaced staple, 5 invariant. Radial antipode and thermal chord affinity fixtures passed.")
